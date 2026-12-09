//! create and create2: `new Child(...)` and `new Child{salt: s}(...)`
//! (HD0163, HD0166).
//!
//! Each contract embeds the EVM creation code of the contracts it creates
//! (generated `children` module), so `type(Child).creationCode`, `datasize`
//! and init-code hashes are the EVM's. `datacopy` of a nested creation
//! object copies that code and records which contract it is (`prepare`);
//! after solc appends the constructor arguments, memory[p..p+n] is the EVM
//! init code. `create` deploys the child's class (looked up by name in the
//! alias registry, declared once per network) with the bytes after the
//! code as arguments, and returns the child's alias: the address the EVM
//! would give it. CREATE: keccak(rlp([creator, nonce]))[12..], contract
//! nonces from 1 (EIP-161). CREATE2: keccak(0xff ++ creator ++ salt ++
//! keccak(init code))[12..], pinned in the registry before deploying.
//! A reverting constructor or a taken address returns 0 (with the revert
//! data), and the creator's nonce still advances, as on the EVM. Value
//! (`new C{value: v}`) is escrowed in the registry and moved to the child
//! when it registers, before its constructor runs; a failed creation
//! refunds it.
//!
//! With `contract_aliases = "starknet"` (crate::addr_mode::STARKNET_ALIASES)
//! the result is instead the low 160 bits of the child's Starknet address
//! (HD0169). CREATE2 then deploys with the Starknet salt
//! `poseidon(salt.low, salt.high, h.low, h.high)` (h = keccak256 of the init
//! code), so the child's address is a function of (creator, salt, init
//! code) and a second CREATE2 with the same salt and init code fails, as on
//! the EVM. Nothing is pinned in the registry.
//!
//! Known raw init code (`known_init`, a shim outside the lowering): init
//! code that is not a child object (no `prepare` ran) is compared with a
//! fixed table of hand-written EVM init codes. A match deploys the shared
//! class registered for it, whose entry points behave as the runtime code
//! that init code returns; it is created, aliased and registered as any
//! child. Every other raw init code reverts with 'hd: create of unknown
//! object', as before. The table has one entry: Seaport 1.6's TLOAD probe
//! (HdTloadProbe in runtime/precompiles.cairo).

use starknet::syscalls::{call_contract_syscall, deploy_syscall};
use starknet::SyscallResultTrait;
use super::bytes::{self, Bytes};
use super::ctx::{self, Ctx};
use super::memory::{self, off32};

/// datacopy(t, f, s) of the nested creation object of contract `name`
/// (its selector), whose EVM creation code is `code`.
#[inline(never)]
pub fn prepare(ref ctx: Ctx, name: felt252, code: Bytes, t: u256, f: u256, s: u256) {
    let len = off32(s);
    if len != 0 {
        let src = if f >= code.len.into() { code.len } else { f.try_into().unwrap() };
        memory::copy_from_bytes(ref ctx.mem, off32(t), @code, src, len);
    }
    ctx::set_child(ref ctx, name, code.len);
}

/// Registry name of HdTloadProbe (runtime/precompiles.cairo), the class
/// `create` deploys for TLOAD_PROBE_INIT.
pub const TLOAD_PROBE: felt252 = 'hd.probe.tload';

/// Seaport 1.6's TLOAD probe (seaport-types ConsiderationConstants
/// `_TLOAD_TEST_PAYLOAD`, created by ReentrancyGuard `_prepareTloadTest`
/// with `mstore(0, payload)` then `create(0, 22, 10)`): the 10 bytes
/// 0x6002601e613d5c3d52f3, left-aligned in a word.
///   60 02     PUSH1 2
///   60 1e     PUSH1 30
///   61 3d5c   PUSH2 0x3d5c
///   3d        RETURNDATASIZE  (0 in a fresh creation frame)
///   52        MSTORE          memory[0..32] := 0x3d5c, so memory[30..32] = 3d 5c
///   f3        RETURN(30, 2)   runtime code 0x3d5c
/// Runtime 0x3d5c: RETURNDATASIZE TLOAD, then the end of the code (STOP):
/// every call succeeds with no return data where TLOAD exists (Cancun on)
/// and fails as an undefined instruction where it does not.
pub const TLOAD_PROBE_INIT: u256 = 0x6002601e613d5c3d52f300000000000000000000000000000000000000000000;
pub const TLOAD_PROBE_INIT_LEN: u256 = 10;

/// The registry name of the shared class standing in for raw init code
/// memory[p..p+n], or 0 if it is not in the table. Exact match: length and
/// every byte.
#[inline(never)]
pub fn known_init(ref ctx: Ctx, p: u256, n: u256) -> felt252 {
    if n != TLOAD_PROBE_INIT_LEN {
        return 0;
    }
    let code = ctx::read(ref ctx, p, n);
    // load_word pads with zeros past the 10 bytes.
    if bytes::load_word(@code, 0) == TLOAD_PROBE_INIT {
        TLOAD_PROBE
    } else {
        0
    }
}

/// create(v, p, n) -> address of the new contract, or 0 if it failed
#[inline(never)]
pub fn create(ref ctx: Ctx, v: u256, p: u256, n: u256) -> u256 {
    deploy(ref ctx, v, p, n, Option::None)
}

/// create2(v, p, n, salt) -> address of the new contract, or 0 if it failed
#[inline(never)]
pub fn create2(ref ctx: Ctx, v: u256, p: u256, n: u256, salt: u256) -> u256 {
    deploy(ref ctx, v, p, n, Option::Some(salt))
}

fn registry_call(sel: felt252, args: Span<felt252>) -> Span<felt252> {
    call_contract_syscall(super::alias::registry().try_into().unwrap(), sel, args).unwrap_syscall()
}

fn deploy(ref ctx: Ctx, v: u256, p: u256, n: u256, salt: Option<u256>) -> u256 {
    ctx::forget_caller(ref ctx);
    ctx::require_not_static(ref ctx);
    let child = ctx.f.child;
    let child_len: u256 = ctx.f.child_len.into();
    ctx::set_child(ref ctx, 0, 0);
    // A child object (`prepare` ran), or raw init code from the table
    // (`known_init`): the whole init code then is the code, no arguments.
    let (name, code_len, shim) = if child != 0 {
        (child, child_len, false)
    } else {
        let k = known_init(ref ctx, p, n);
        assert(k != 0, 'hd: create of unknown object');
        (k, n, true)
    };
    assert(n >= code_len, 'hd: init code too short');
    if v != 0 {
        // Too small a balance: fails before the nonce advances, as on the EVM.
        let me: felt252 = starknet::get_contract_address().into();
        if super::value::balance_of(me) < v {
            ctx::set_returndata(ref ctx, bytes::empty());
            return 0;
        }
        assert(super::value::approve(super::alias::registry(), v), 'hd: value approve failed');
        registry_call(selector!("fund_create"), array![v.low.into(), v.high.into()].span());
    }
    // The Starknet deployment salt: fresh for CREATE, derived from the
    // CREATE2 salt and init code hash with STARKNET_ALIASES.
    let mut sn_salt: felt252 = 0;
    if let Option::Some(s) = salt {
        let h = ctx::keccak256(ref ctx, p, n);
        if crate::addr_mode::STARKNET_ALIASES {
            sn_salt = core::poseidon::poseidon_hash_span(
                array![s.low.into(), s.high.into(), h.low.into(), h.high.into()].span(),
            );
        } else {
            registry_call(
                selector!("pin_create2"), array![s.low.into(), s.high.into(), h.low.into(), h.high.into()].span(),
            );
        }
    }
    if n != 0 {
        memory::expand(ref ctx.mem, off32(p), off32(n));
    }
    let args = ctx::read(ref ctx, p + code_len, n - code_len);
    let class = super::alias::class_of(name);
    assert(class != 0, 'hd: class not declared');
    // Two phases. deploy_syscall with `deferred` runs no Solidity code, so
    // it cannot fail on a constructor revert (which on Starknet aborts the
    // whole transaction). `__hd_init` then runs the constructor as an
    // ordinary call: on failure Starknet rolls back its effects (alias
    // registration, storage, claimed value) and returns the revert data.
    let enc = bytes::to_felts(@args);
    // `[-2, registry]`: a deferred deployment (rt::abi::ctor_data). A
    // shim class takes `[registry]`, and its `__hd_init` the address mode
    // to register in: this contract's.
    let calldata = if shim {
        array![super::alias::registry()]
    } else {
        array![-2, super::alias::registry()]
    };
    if sn_salt == 0 {
        sn_salt = super::alias::next_salt();
    }
    let deployed = match deploy_syscall(class.try_into().unwrap(), sn_salt, calldata.span(), false) {
        Ok((addr, _)) => {
            let mut init = array![];
            if shim {
                init.append(crate::addr_mode::MODE.into());
            } else {
                init.append(enc.len().into());
                init.append_span(enc.span());
            }
            match call_contract_syscall(addr, selector!("__hd_init"), init.span()) {
                Ok(_) => Ok(addr),
                Err(panic) => Err(panic),
            }
        },
        Err(panic) => Err(panic),
    };
    match deployed {
        Ok(addr) => {
            ctx::set_returndata(ref ctx, bytes::empty());
            super::alias::alias_of(addr.into())
        },
        Err(panic) => {
            registry_call(selector!("create_failed"), array![].span());
            let p = panic.span();
            let data = if p.len() > 1 && *p[0] == 'hd_revert' {
                bytes::from_felts_prefix(p.slice(1, p.len() - 1))
            } else {
                bytes::empty()
            };
            ctx::set_returndata(ref ctx, data);
            0
        },
    }
}
