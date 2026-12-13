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
//!
//! Code-data contracts (`clone_of`, kind 2): Balancer's CodeDeployer init
//! code (32 bytes) followed by data deploys a contract whose runtime code
//! is that data. It is created as HdClone too, which keeps the bytes, so
//! EXTCODESIZE, EXTCODEHASH and EXTCODECOPY read them as on the EVM.
//!
//! Stored creation code (`stored_of`): init code assembled at run time
//! (BaseSplitCodeFactory: EXTCODECOPY of code-data contracts, then the
//! ABI-encoded constructor arguments) is matched against the EVM creation
//! codes this build knows (generated `crate::libs::stored_codes`: hyperdrive.toml
//! `[create] stored` and the contracts it embeds). A creation code C is a
//! match when it is a prefix of the init code: same length-L word at the
//! end and keccak256 of the first L bytes equal to keccak256(C). The class
//! declared for C's contract is deployed, as for `new`, with the bytes
//! after C as constructor arguments.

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

/// A proxy runtime `create` recognised (`clone_of`), as HdClone runs it.
#[derive(Drop)]
pub struct Clone {
    /// 0: delegatecall `implementation`; 1 (ERC-1967): delegatecall the
    /// address in storage slot ERC1967_SLOT, which the init code set to
    /// `implementation`; 2: code data (CodeDeployer), no proxy: `recv`
    /// says whether its first instruction is STOP (or it is empty).
    pub kind: u8,
    pub implementation: u256,
    /// The EVM runtime code the init code returns.
    pub code: Bytes,
    /// With empty calldata, emit LOG1(`topic`, callvalue) and stop instead
    /// of delegating (0xSplits v2 Clone).
    pub recv: bool,
    pub topic: u256,
    /// Appended to the calldata of the delegatecall (wighawag
    /// ClonesWithImmutableArgs, EIP-3448 meta proxies).
    pub suffix: Bytes,
}

pub const ERC1967_SLOT: u256 = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

// Runtime forms (heads and tails around the 20 implementation bytes).
pub const CANONICAL_HEAD: u256 = 0x363d3d373d3d3d363d73;
pub const CANONICAL_TAIL: u256 = 0x5af43d82803e903d91602b57fd5bf3;
pub const SOLADY_HEAD: u256 = 0x3d3d3d3d363d3d37363d73;
pub const SOLADY_TAIL: u256 = 0x5af43d3d93803e602a57fd5bf3;
pub const PUSH0_HEAD: u256 = 0x5f5f365f5f37365f73;
pub const PUSH0_TAIL: u256 = 0x5af43d5f5f3e6029573d5ffd5b3d5ff3;
pub const SPLITS_HEAD: u256 = 0x36602c57343d527f;
pub const SPLITS_MID: u256 = 0x593da1005b3d3d3d3d363d3d37363d73;
pub const SPLITS_TAIL: u256 = 0x5af43d3d93803e605757fd5bf3;
pub const CWIA_HEAD: u256 = 0x3d3d3d3d363d3d3761;
pub const CWIA_MID: u256 = 0x603736393661;
pub const CWIA_MID2: u256 = 0x013d73;
pub const CWIA_TAIL: u256 = 0x5af43d3d93803e603557fd5bf3;
pub const META_HEAD: u256 = 0x363d3d373d3d3d3d60368038038091363936013d73;
pub const META_TAIL: u256 = 0x5af43d3d93803e603457fd5bf3;
/// Solady ERC-1967 proxy runtime (61 bytes): the slot is its bytes 9..41.
pub const ERC1967_RT_A: u256 = 0x363d3d373d3d363d7f;
pub const ERC1967_RT_B: u256 = 0x545af43d6000803e6038573d6000fd5b3d6000f3;
// Init forms.
pub const OZ_INIT_A: u256 = 0x3d60;
pub const OZ_INIT_B: u256 = 0x80600a3d3981f3;
pub const SOLADY_INIT_B: u256 = 0x3d8160093d39f3;
pub const PUSH0_INIT_B: u256 = 0x5f8160095f39f3;
pub const ARGS_INIT_REST: u256 = 0x3d81600a3d39f3;
pub const META_INIT: u256 = 0x600b380380600b3d393df3;
pub const ERC1967_INIT_A: u256 = 0x603d3d8160223d3973;
pub const ERC1967_INIT_B: u256 = 0x60095155f3;

/// Balancer v2's CodeDeployer (BaseSplitCodeFactory, also Pendle v2):
/// PUSH1 0x20 CODESIZE SUB DUP1 PUSH1 0x20 PUSH1 0 CODECOPY PUSH1 0 RETURN,
/// padded with 19 INVALID bytes to 32: returns c[32..], the data after it.
pub const CODE_DEPLOYER_INIT: u256 = 0x602038038060206000396000f3fefefefefefefefefefefefefefefefefefefe;

/// EIP-3860 and EIP-170: longer init code or runtime code fails to deploy
/// on the EVM; `clone_of` does not recognise it.
const MAX_INIT: u32 = 49152;
const MAX_CODE: u32 = 24576;

/// The bytes of `code` from `off` to its end.
fn tail_of(code: @Bytes, off: u32) -> Bytes {
    code_slice(code, off, code.len - off)
}

/// `len` bytes of `code` at `off`, zero past its end (CODECOPY).
fn code_slice(code: @Bytes, off: u32, len: u32) -> Bytes {
    let mut b = bytes::builder();
    let mut k = 0;
    while k + 16 <= len {
        bytes::push_chunk(ref b, bytes::chunk_at(code, off + k));
        k += 16;
    }
    while k < len {
        bytes::push(ref b, if off + k < code.len { bytes::byte_at(code, off + k) } else { 0 });
        k += 1;
    }
    bytes::finish(b)
}

/// The runtime code `rt` as a forwarding proxy: (kind 0, implementation,
/// recv, topic, suffix), or None.
fn runtime_form(rt: @Bytes) -> Option<(u256, bool, u256, Bytes)> {
    let m = rt.len;
    if m >= 45 && bytes_at(rt, 0, 10) == CANONICAL_HEAD && bytes_at(rt, 30, 15) == CANONICAL_TAIL {
        return Some((bytes_at(rt, 10, 20), false, 0, bytes::empty()));
    }
    if m >= 44 && bytes_at(rt, 0, 11) == SOLADY_HEAD && bytes_at(rt, 31, 13) == SOLADY_TAIL {
        return Some((bytes_at(rt, 11, 20), false, 0, bytes::empty()));
    }
    if m >= 45 && bytes_at(rt, 0, 9) == PUSH0_HEAD && bytes_at(rt, 29, 16) == PUSH0_TAIL {
        return Some((bytes_at(rt, 9, 20), false, 0, bytes::empty()));
    }
    if m >= 89 && bytes_at(rt, 0, 8) == SPLITS_HEAD && bytes_at(rt, 40, 16) == SPLITS_MID
        && bytes_at(rt, 76, 13) == SPLITS_TAIL {
        return Some((bytes_at(rt, 56, 20), true, bytes_at(rt, 8, 32), bytes::empty()));
    }
    if m >= 55 && bytes_at(rt, 0, 9) == CWIA_HEAD && bytes_at(rt, 11, 6) == CWIA_MID
        && bytes_at(rt, 17, 2) == bytes_at(rt, 9, 2) && bytes_at(rt, 19, 3) == CWIA_MID2
        && bytes_at(rt, 42, 13) == CWIA_TAIL {
        let e: u32 = bytes_at(rt, 9, 2).try_into().unwrap();
        return Some((bytes_at(rt, 22, 20), false, 0, code_slice(rt, 55, e)));
    }
    if m >= 54 && bytes_at(rt, 0, 21) == META_HEAD && bytes_at(rt, 41, 13) == META_TAIL {
        return Some((bytes_at(rt, 21, 20), false, 0, tail_of(rt, 54)));
    }
    None
}

/// Raw init code memory[p..p+n] that deploys a proxy: what HdClone needs
/// to stand in for the runtime code it returns, or None.
///
/// Spec. The init code c (n bytes) starts with one of these forms, which
/// return the runtime code rt = c[off..off+L] (CODECOPY: zero past n; any
/// bytes after it are not returned, as 0xSplits' 15 trailing zero bytes):
///   3d 60 L 80600a3d3981f3      off 10   (OZ, ERC-6551)
///   60 L 3d8160093d39f3         off 9    (Solady, 0xSplits)
///   60 L 5f8160095f39f3         off 9    (Solady PUSH0)
///   61 L L 3d81600a3d39f3       off 10   (OZ/Solady args, CWIA)
///   600b380380600b3d393df3      off 11, L = n - 11 (EIP-3448)
/// and rt starts with one of these runtimes (impl 20 bytes, then any bytes):
///   363d3d373d3d3d363d73 impl 5af43d82803e903d91602b57fd5bf3   (EIP-1167)
///   3d3d3d3d363d3d37363d73 impl 5af43d3d93803e602a57fd5bf3     (Solady)
///   5f5f365f5f37365f73 impl 5af43d5f5f3e6029573d5ffd5b3d5ff3   (Solady PUSH0)
///   36602c57343d527f topic 593da1005b3d3d3d3d363d3d37363d73 impl
///     5af43d3d93803e605757fd5bf3                               (0xSplits v2)
///   3d3d3d3d363d3d37 61 E 6037363936 61 E 013d73 impl
///     5af43d3d93803e603557fd5bf3, suffix rt[55..55+E]          (wighawag CWIA)
///   363d3d373d3d3d3d60368038038091363936013d73 impl
///     5af43d3d93803e603457fd5bf3, suffix rt[54..]              (EIP-3448)
/// Each runtime delegatecalls impl with calldata ++ suffix and returns or
/// reverts with its return data; 0xSplits' first emits LOG1(topic,
/// callvalue) and stops when the calldata is empty. Or the init code is
/// Solady's ERC-1967 proxy: 603d3d8160223d3973 impl 60095155f3
/// then the 61-byte runtime 363d3d373d3d363d7f slot
/// 545af43d6000803e6038573d6000fd5b3d6000f3 (slot = ERC1967_SLOT): it
/// stores impl at slot and the runtime delegatecalls the address in slot.
/// Or the init code is CodeDeployer's 32 bytes (CODE_DEPLOYER_INIT), which
/// return the rest, c[32..n]: if that is one of the runtimes above, the
/// proxy; else code data (kind 2), whose calls stop at once when its first
/// byte is STOP (0x00) or it is empty (`recv`), and are not run otherwise.
/// (proofs/Hyperdrive/Clones.lean.) Not recognised: anything else, init
/// code over 49152 bytes or runtime code over 24576 (both fail on the EVM).
#[inline(never)]
pub fn clone_of(ref ctx: Ctx, p: u256, n: u256) -> Option<Clone> {
    if n < 32 || n > MAX_INIT.into() {
        return None;
    }
    let code = ctx::read(ref ctx, p, n);
    let c = @code;
    let n32 = code.len;
    if bytes::load_word(c, 0) == CODE_DEPLOYER_INIT {
        if n32 - 32 > MAX_CODE {
            return None;
        }
        let rt = tail_of(c, 32);
        return match runtime_form(@rt) {
            Some((imp, recv, topic, suffix)) => Some(Clone { kind: 0, implementation: imp, code: rt, recv, topic, suffix }),
            None => {
                let stop = rt.len == 0 || bytes::byte_at(@rt, 0) == 0;
                Some(Clone { kind: 2, implementation: 0, code: rt, recv: stop, topic: 0, suffix: bytes::empty() })
            },
        };
    }
    if n32 < 53 {
        return None;
    }
    if n32 >= 95 && bytes_at(c, 0, 9) == ERC1967_INIT_A && bytes_at(c, 29, 5) == ERC1967_INIT_B
        && bytes_at(c, 34, 9) == ERC1967_RT_A && bytes_at(c, 43, 32) == ERC1967_SLOT
        && bytes_at(c, 75, 20) == ERC1967_RT_B {
        return Some(Clone {
            kind: 1, implementation: bytes_at(c, 9, 20), code: code_slice(c, 34, 61), recv: false, topic: 0,
            suffix: bytes::empty(),
        });
    }
    let b0 = bytes::byte_at(c, 0);
    // (offset, length) of the runtime code the init code returns.
    let (off, len): (u32, u32) = if bytes_at(c, 0, 2) == OZ_INIT_A && bytes_at(c, 3, 7) == OZ_INIT_B {
        (10, bytes::byte_at(c, 2).into())
    } else if b0 == 0x60 && bytes_at(c, 2, 7) == SOLADY_INIT_B {
        (9, bytes::byte_at(c, 1).into())
    } else if b0 == 0x60 && bytes_at(c, 2, 7) == PUSH0_INIT_B {
        (9, bytes::byte_at(c, 1).into())
    } else if b0 == 0x61 && bytes_at(c, 3, 7) == ARGS_INIT_REST {
        (10, bytes_at(c, 1, 2).try_into().unwrap())
    } else if bytes_at(c, 0, 11) == META_INIT {
        (11, n32 - 11)
    } else {
        return None;
    };
    if len > MAX_CODE {
        return None;
    }
    let rt = code_slice(c, off, len);
    match runtime_form(@rt) {
        Some((imp, recv, topic, suffix)) => Some(Clone { kind: 0, implementation: imp, code: rt, recv, topic, suffix }),
        None => None,
    }
}

/// Raw init code memory[p..p+n] that starts with an EVM creation code this
/// build knows (`crate::libs::stored_codes()`: (contract name, length L, the
/// 32-byte word ending at L, keccak256 of the code)): the first such
/// contract's name and L, or None.
///
/// Spec. Returns (name, L) only if L <= n and keccak256(memory[p..p+L]) is
/// the recorded hash, so (keccak256 being collision free, as for CREATE2
/// addresses) memory[p..p+L] is that creation code and the rest are its
/// constructor arguments; the word check only skips hashing a prefix that
/// cannot match. Any match is sound: the init code is the code followed by
/// the rest, which is what the contract's class runs on (as `new` does).
/// (proofs/Hyperdrive/StoredCode.lean.)
#[inline(never)]
pub fn stored_of(ref ctx: Ctx, p: u256, n: u256) -> Option<(felt252, u32)> {
    let mut codes = crate::libs::stored_codes();
    loop {
        match codes.pop_front() {
            Some((name, len, tail, hash)) => {
                let l: u256 = (*len).into();
                if *len >= 32 && l <= n && memory::load(ref ctx.mem, off32(p + l - 32)) == *tail
                    && ctx::keccak256(ref ctx, p, l) == *hash {
                    break Some((*name, *len));
                }
            },
            None => { break None; },
        }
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
    // arguments; or a stored creation code (`stored_of`) and its arguments.
    let mut clone: Option<Clone> = None;
    // `prepare` ran for the last datacopy, but init code shorter than the
    // child's creation code, or starting with CodeDeployer's word (which no
    // solc creation code does), is not that code: BaseSplitCodeFactory
    // writes CodeDeployer's prefix over a copy of a child's code and creates
    // from it. Such init code is raw.
    let (name, code_len, shim) = if child != 0 && n >= child_len
        && memory::load(ref ctx.mem, off32(p)) != CODE_DEPLOYER_INIT {
        (child, child_len, false)
    } else {
        let k = known_init(ref ctx, p, n);
        if k != 0 {
            (k, n, true)
        } else {
            clone = clone_of(ref ctx, p, n);
            if clone.is_some() {
                (CLONE, n, true)
            } else {
                match stored_of(ref ctx, p, n) {
                    Some((s, l)) => (s, l.into(), false),
                    None => core::panic_with_felt252('hd: create of unknown object'),
                }
            }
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
                if let Some(k) = clone {
                    init.append(k.kind.into());
                    init.append(k.implementation.low.into());
                    init.append(k.implementation.high.into());
                    let c = bytes::to_felts(@k.code);
                    init.append(c.len().into());
                    init.append_span(c.span());
                    init.append(if k.recv { 1 } else { 0 });
                    init.append(k.topic.low.into());
                    init.append(k.topic.high.into());
                    let s = bytes::to_felts(@k.suffix);
                    init.append(s.len().into());
                    init.append_span(s.span());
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
