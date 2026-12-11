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
//! object', as before. The table has Seaport 1.6's TLOAD probe
//! (HdTloadProbe in runtime/precompiles.cairo) and the EIP-1167 minimal
//! proxy clones (`clone_of`, HdClone in runtime/precompiles.cairo).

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

/// Registry name of HdClone (runtime/precompiles.cairo), the class `create`
/// deploys for EIP-1167 minimal proxy init code (`clone_of`).
pub const CLONE: felt252 = 'hd.clone';

/// The `len` bytes of `code` at `off`, big-endian (1 <= len <= 32; zero
/// past the end of `code`).
fn bytes_at(code: @Bytes, off: u32, len: u32) -> u256 {
    super::word::shr((8 * (32 - len)).into(), bytes::load_word(code, off))
}

/// `code[off..]` is `head ++ impl ++ tail` (head `h` bytes, tail `t`
/// bytes, impl 20 bytes, ending at the end of `code`): impl.
fn forwarder(code: @Bytes, off: u32, head: u256, h: u32, tail: u256, t: u32) -> Option<u256> {
    if code.len != off + h + 20 + t {
        return None;
    }
    if bytes_at(code, off, h) != head || bytes_at(code, off + h + 20, t) != tail {
        return None;
    }
    Some(bytes_at(code, off + h, 20))
}

pub const CANONICAL_HEAD: u256 = 0x363d3d373d3d3d363d73;
pub const CANONICAL_TAIL: u256 = 0x5af43d82803e903d91602b57fd5bf3;
pub const SOLADY_HEAD: u256 = 0x3d3d3d3d363d3d37363d73;
pub const SOLADY_TAIL: u256 = 0x5af43d3d93803e602a57fd5bf3;
pub const PUSH0_HEAD: u256 = 0x5f5f365f5f37365f73;
pub const PUSH0_TAIL: u256 = 0x5af43d5f5f3e6029573d5ffd5b3d5ff3;
/// RETURNDATASIZE PUSH1 45 DUP1 PUSH1 10 RETURNDATASIZE CODECOPY DUP2
/// RETURN: returns init[10..55] (EIP-1167, OpenZeppelin Clones).
pub const CANONICAL_INIT: u256 = 0x3d602d80600a3d3981f3;
/// PUSH1 44 RETURNDATASIZE DUP2 PUSH1 9 RETURNDATASIZE CODECOPY RETURN:
/// returns init[9..53] (Solady `clone`).
pub const SOLADY_INIT: u256 = 0x602c3d8160093d39f3;
/// PUSH1 45 PUSH0 DUP2 PUSH1 9 PUSH0 CODECOPY RETURN: returns init[9..54]
/// (Solady `clone_PUSH0`).
pub const PUSH0_INIT: u256 = 0x602d5f8160095f39f3;
/// After `61 L` (PUSH2 L): RETURNDATASIZE DUP2 PUSH1 10 RETURNDATASIZE
/// CODECOPY RETURN: returns init[10..10+L] (OpenZeppelin
/// `cloneWithImmutableArgs`, Solady `clone(implementation, args)`).
pub const ARGS_INIT_REST: u256 = 0x3d81600a3d39f3;

/// Raw init code memory[p..p+n] that is an EIP-1167 minimal proxy's: the
/// implementation's 160-bit address, and the runtime code the init code
/// returns (the 44 or 45 forwarding bytes, then any immutable args), or
/// None.
///
/// Spec. Exactly these init codes (n bytes, `impl` any 20 bytes, `args`
/// any bytes; checked against OpenZeppelin Clones 3.4 to 5.4 and Solady
/// LibClone v0.0.150 to main):
///   n = 55:     3d602d80600a3d3981f3 R(impl)          (OZ clone, cloneDeterministic)
///   n = 53:     602c3d8160093d39f3 S(impl)            (Solady clone, cloneDeterministic)
///   n = 54:     602d5f8160095f39f3 Z(impl)            (Solady clone_PUSH0)
///   n = 10 + L: 61 L 3d81600a3d39f3 R(impl) args, L = 45 + |args| (2 bytes)
///                                                    (OZ cloneWithImmutableArgs,
///                                                     Solady clone with args)
/// with R(impl) = 363d3d373d3d3d363d73 impl 5af43d82803e903d91602b57fd5bf3,
/// S(impl) = 3d3d3d3d363d3d37363d73 impl 5af43d3d93803e602a57fd5bf3 and
/// Z(impl) = 5f5f365f5f37365f73 impl 5af43d5f5f3e6029573d5ffd5b3d5ff3. Each init code returns the
/// bytes after its prefix (proofs/Hyperdrive/Clones.lean `init_returns`),
/// and each runtime delegatecalls `impl` with the whole calldata, then
/// returns or reverts with its return data (`runtime_forwards`). Any other
/// init code is not a clone (it still reverts as unknown).
#[inline(never)]
pub fn clone_of(ref ctx: Ctx, p: u256, n: u256) -> Option<(u256, Bytes)> {
    // The prefix-only forms are 53 to 55 bytes; args make the last form
    // longer, and its 2-byte L bounds it.
    if n < 53 || n > 10 + 0xffff {
        return None;
    }
    let code = ctx::read(ref ctx, p, n);
    let c = @code;
    let n32 = code.len;
    // (runtime offset, implementation)
    let found = if n32 == 55 && bytes_at(c, 0, 10) == CANONICAL_INIT {
        Some((10, forwarder(c, 10, CANONICAL_HEAD, 10, CANONICAL_TAIL, 15)))
    } else if n32 == 53 && bytes_at(c, 0, 9) == SOLADY_INIT {
        Some((9, forwarder(c, 9, SOLADY_HEAD, 11, SOLADY_TAIL, 13)))
    } else if n32 == 54 && bytes_at(c, 0, 9) == PUSH0_INIT {
        Some((9, forwarder(c, 9, PUSH0_HEAD, 9, PUSH0_TAIL, 16)))
    } else if bytes::byte_at(c, 0) == 0x61 && bytes_at(c, 3, 7) == ARGS_INIT_REST
        && bytes_at(c, 1, 2) + 10 == n {
        // The 45 forwarding bytes, then the args: check the forwarder on
        // the first 55 bytes (n >= 55 here, as L >= 45 is required below).
        if n < 55 {
            None
        } else {
            let fwd = ctx::read(ref ctx, p, 55);
            Some((10, forwarder(@fwd, 10, CANONICAL_HEAD, 10, CANONICAL_TAIL, 15)))
        }
    } else {
        None
    };
    match found {
        Some((off, Some(imp))) => Some((imp, ctx::read(ref ctx, p + off.into(), n - off.into()))),
        _ => None,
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
    // (`known_init`, `clone_of`): the whole init code then is the code, no
    // arguments.
    let mut clone: Option<(u256, Bytes)> = None;
    let (name, code_len, shim) = if child != 0 {
        (child, child_len, false)
    } else {
        let k = known_init(ref ctx, p, n);
        if k != 0 {
            (k, n, true)
        } else {
            clone = clone_of(ref ctx, p, n);
            assert(clone.is_some(), 'hd: create of unknown object');
            (CLONE, n, true)
        }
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
    // to register in: this contract's (HdClone also the implementation and
    // its EVM runtime code).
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
                // HdClone: the implementation and the runtime code.
                if let Some((imp, code)) = clone {
                    init.append(imp.low.into());
                    init.append(imp.high.into());
                    let c = bytes::to_felts(@code);
                    init.append(c.len().into());
                    init.append_span(c.span());
                }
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
