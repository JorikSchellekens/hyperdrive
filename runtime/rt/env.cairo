//! Builtins that read or change the Starknet environment.
//! Each maps one EVM concept onto Starknet; see `hyperdrive explain`.

use core::poseidon::{hades_permutation, poseidon_hash_span};
use starknet::storage_access::{
    StorageBaseAddress, storage_address_from_base, storage_address_from_base_and_offset,
    storage_base_address_from_felt252,
};
use starknet::syscalls::{emit_event_syscall, storage_read_syscall, storage_write_syscall};
use starknet::{SyscallResultTrait, get_execution_info};
use super::bytes;
use super::ctx::{self, Ctx};

// ---- storage (HD0120) -------------------------------------------------

/// Starknet storage base of a slot in a namespace: poseidon(ns?, s.high,
/// s.low) mod (2^251 - 256). Namespace 0 is contract storage; others are
/// hyperdrive's. The slot owns offsets 0 and 1 of the base.
fn slot_base(ns: felt252, slot: u256) -> StorageBaseAddress {
    let h = if ns == 0 {
        poseidon2(slot.high.into(), slot.low.into())
    } else {
        poseidon3(ns, slot.high.into(), slot.low.into())
    };
    storage_base_address_from_felt252(h)
}

// ---- fixed-length Poseidon ------------------------------------------------
//
// `poseidon_hash_span` of 2, 3 and 5 felts, unrolled: the same sponge
// (absorb pairs into s0, s1 with a Hades permutation; finalize by adding 1
// to s0 after an even count, to s1 after an odd one, then permute), without
// building an array or withdrawing gas per pair. Equal results for equal
// inputs by construction; checked against poseidon_hash_span in
// crates/hd-cairo/tests.

/// poseidon_hash_span([a, b])
#[inline]
pub fn poseidon2(a: felt252, b: felt252) -> felt252 {
    let (s0, s1, s2) = hades_permutation(a, b, 0);
    let (r, _, _) = hades_permutation(s0 + 1, s1, s2);
    r
}

/// poseidon_hash_span([a, b, c])
#[inline]
pub fn poseidon3(a: felt252, b: felt252, c: felt252) -> felt252 {
    let (s0, s1, s2) = hades_permutation(a, b, 0);
    let (r, _, _) = hades_permutation(s0 + c, s1 + 1, s2);
    r
}

/// poseidon_hash_span([a, b, c, d, e])
#[inline]
pub fn poseidon5(a: felt252, b: felt252, c: felt252, d: felt252, e: felt252) -> felt252 {
    let (s0, s1, s2) = hades_permutation(a, b, 0);
    let (s0, s1, s2) = hades_permutation(s0 + c, s1 + d, s2);
    let (r, _, _) = hades_permutation(s0 + e, s1 + 1, s2);
    r
}

/// 2^128 as a felt.
const TWO_128: felt252 = 0x100000000000000000000000000000000;
/// The tag base 2^251. Felts are below P = 2^251 + 17 * 2^192 + 1, so
/// [2^251, 2^251 + 2^128) is a range of felts no one-felt word reaches.
const TAG: felt252 = 0x800000000000000000000000000000000000000000000000000000000000000;
/// A word fits one felt (is below 2^251) iff its high half is below 2^123.
const SMALL_HIGH: u128 = 0x8000000000000000000000000000000;

/// read_slot(ns, s): the word in slot s of namespace ns.
/// Encoding (see write_slot): x := felt at offset 0, read as a u256. If
/// x.high < 2^123, x is the word (one storage read). Otherwise x is the tag
/// 2^251 + v.high, so x.low = v.high, and v.low is the felt at offset 1.
/// Unwritten storage reads 0, the encoding of 0. Proved: StorageProof.write_eq.
pub(crate) fn read_slot(ns: felt252, slot: u256) -> u256 {
    let base = slot_base(ns, slot);
    let x: u256 = storage_read_syscall(0, storage_address_from_base(base)).unwrap_syscall().into();
    if x.high < SMALL_HIGH {
        return x;
    }
    let lo = storage_read_syscall(0, storage_address_from_base_and_offset(base, 1)).unwrap_syscall();
    u256 { low: lo.try_into().unwrap(), high: x.low }
}

/// write_slot(ns, s, v): store v in slot s of namespace ns.
/// v < 2^251 (v.high < 2^123): the felt v at offset 0 (one storage write;
/// offset 1 is left as is and never read for this value).
/// Otherwise: the tag 2^251 + v.high at offset 0 and v.low at offset 1.
pub(crate) fn write_slot(ns: felt252, slot: u256, v: u256) {
    let base = slot_base(ns, slot);
    if v.high < SMALL_HIGH {
        let f: felt252 = v.high.into() * TWO_128 + v.low.into();
        storage_write_syscall(0, storage_address_from_base(base), f).unwrap_syscall();
    } else {
        storage_write_syscall(0, storage_address_from_base(base), TAG + v.high.into()).unwrap_syscall();
        storage_write_syscall(0, storage_address_from_base_and_offset(base, 1), v.low.into()).unwrap_syscall();
    }
}

/// sload(s): storage[s]
#[inline(never)]
pub fn sload(s: u256) -> u256 {
    read_slot(0, s)
}

/// sstore(s, v): storage[s] := v (exceptional halt in a static frame)
#[inline(never)]
pub fn sstore(ref ctx: Ctx, s: u256, v: u256) {
    ctx::require_not_static(ref ctx);
    write_slot(0, s, v)
}

// ---- slot-mode marker (HD0123) -----------------------------------------
//
// Code compiled with Poseidon slots (hd-lower's slot hashing pass) and code
// with solc's keccak256 slots must never share storage: the same mapping
// entry would live at two places. Code that hashes slots in either mode
// records its mode (1 keccak, 2 poseidon) in its storage when constructed,
// and checks it in every delegatecall frame (where it runs on another
// contract's storage). Code without hashed slots (a plain ERC-1967 proxy)
// neither records nor checks: it is compatible with both.

const NS_SLOT_MODE: felt252 = 'hd.slotmode';

/// Constructor: this storage is used by code of slot mode `mode`.
#[inline(never)]
pub fn slot_mode_init(mode: u8) {
    write_slot(NS_SLOT_MODE, 0, mode.into())
}

/// Delegatecall frame of code of slot mode `mode`: record the mode if the
/// storage has none yet, revert with Error("hyperdrive: storage slot mode
/// mismatch") if it has another.
#[inline(never)]
pub fn slot_mode_check(mode: u8) {
    let cur = read_slot(NS_SLOT_MODE, 0);
    if cur == mode.into() {
        return;
    }
    if cur == 0 {
        write_slot(NS_SLOT_MODE, 0, mode.into());
        return;
    }
    // ['hd_revert', len, chunks...] of the ABI encoding of the Error(string).
    core::panics::panic(
        array![
            'hd_revert', 132, 0x8c379a0000000000000000000000000, 0x0, 0x20000000000000000000000000, 0x0,
            0x26687970657264726976653a20, 0x73746f7261676520736c6f74206d6f64, 0x65206d69736d61746368000000000000,
            0x0, 0x0,
        ],
    )
}

// ---- transient storage (HD0121): keyed by transaction hash --------------

fn tx_ns() -> felt252 {
    let tx = get_execution_info().tx_info.transaction_hash;
    poseidon_hash_span(array!['hd.transient', tx].span())
}

#[inline(never)]
pub fn tload(s: u256) -> u256 {
    read_slot(tx_ns(), s)
}

#[inline(never)]
pub fn tstore(ref ctx: Ctx, s: u256, v: u256) {
    ctx::require_not_static(ref ctx);
    write_slot(tx_ns(), s, v)
}

// ---- immutables (HD0122) ----------------------------------------------

/// setimmutable(p, name, v): store v under `name` (the code offset p is
/// irrelevant: classes are shared, so immutables live in storage).
#[inline(never)]
pub fn setimmutable(name: felt252, v: u256) {
    write_slot('hd.immutable', name.into(), v)
}

/// Code owner of a frame running a linked library's class (rt::call,
/// crate::libs): LIBRARY_OWNER + the library's alias. Starknet addresses
/// are below 2^251, so no contract address has this form.
pub const LIBRARY_OWNER: felt252 = 0x800000000000000000000000000000000000000000000000000000000000000;

/// loadimmutable(name): this contract's immutable, or in a delegatecall
/// frame the immutable of the contract whose code runs. A linked library
/// has no instance: its only immutable, `library_deploy_address` (solc's
/// guard against direct calls; libraries cannot declare state, immutables
/// included), is its alias, the address its callers delegatecall.
#[inline(never)]
pub fn loadimmutable(ref ctx: super::Ctx, name: felt252) -> u256 {
    if ctx.f.code_owner == 0 {
        return read_slot('hd.immutable', name.into());
    }
    let owner: u256 = ctx.f.code_owner.into();
    let lib_owner: u256 = LIBRARY_OWNER.into();
    if owner >= lib_owner {
        return owner - lib_owner;
    }
    let ret = starknet::syscalls::call_contract_syscall(
        ctx.f.code_owner.try_into().unwrap(), selector!("__hd_immutable"), array![name].span(),
    )
        .unwrap_syscall();
    u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() }
}

/// Entry point `__hd_immutable`: this contract's own immutable `name`.
#[inline(never)]
pub fn own_immutable(name: felt252) -> u256 {
    read_slot('hd.immutable', name.into())
}

// ---- call context (HD0101, HD0102, HD0103, HD0110) ----------------------

/// caller(): the caller's 160-bit alias.
///
/// A frame's caller is fixed, and the registry's answer for it can only
/// change when other code runs: the frame remembers the alias it looked up
/// until its next call or create (ctx::forget_caller), so repeated
/// `msg.sender` costs one registry call, and every lookup returns what a
/// fresh one would. (Code the runtime itself calls in between, the registry,
/// the value token's balance_of and the precompile classes, never calls
/// back into a contract.)
#[inline(never)]
pub fn caller(ref ctx: Ctx) -> u256 {
    let c = ctx.f.caller;
    if c != ctx::NO_CALLER {
        return c;
    }
    let a = caller_lookup();
    ctx::set_caller(ref ctx, a);
    a
}

#[inline(never)]
fn caller_lookup() -> u256 {
    // One execution-info syscall for the addresses alias_of compares.
    let info = get_execution_info();
    // Through the Universal Deployer, the deploying account (rt::alias::deployer).
    let from = super::alias::deployer(info.caller_address.into());
    // The transaction's account needs no registry call when claims are
    // ignored (rt::alias::tx_account_alias).
    if from == info.tx_info.account_contract_address.into() {
        if let Some(a) = super::alias::tx_account_alias(from) {
            return a;
        }
    }
    super::alias::alias_of_at(from, info.contract_address.into())
}

/// address(): this contract's 160-bit alias (its EVM CREATE address).
#[inline(never)]
pub fn address() -> u256 {
    super::alias::self_alias()
}

/// origin(): the alias of the transaction's account contract.
#[inline(never)]
pub fn origin() -> u256 {
    let info = get_execution_info();
    let account = info.tx_info.account_contract_address.into();
    if let Some(a) = super::alias::tx_account_alias(account) {
        return a;
    }
    super::alias::alias_of_at(account, info.contract_address.into())
}

/// balance(a) / selfbalance(): 0. Native value is not routed yet (HD0111),
/// so no address holds a balance.
/// balance(a): value-token balance of the address with alias a (HD0111)
#[inline(never)]
pub fn balance(a: u256) -> u256 {
    let (addr, _) = super::alias::resolve(a);
    super::value::balance_of(addr)
}

/// selfdestruct(b) (HD0164), with Cancun semantics (EIP-6780): send this
/// contract's whole balance to `b` without running its code; the contract
/// and its storage stay. Halts the frame (the caller returns Halt::Stop).
/// A contract created in the same transaction would be deleted on the EVM,
/// which Starknet cannot do: that case fails instead of diverging.
#[inline(never)]
pub fn selfdestruct(ref ctx: super::Ctx, b: u256) {
    super::ctx::require_not_static(ref ctx);
    assert(!super::alias::created_this_tx(), 'hd: selfdestruct new contract');
    let me: felt252 = starknet::get_contract_address().into();
    let bal = super::value::balance_of(me);
    if bal == 0 {
        return;
    }
    let target = b & 0xffffffffffffffffffffffffffffffffffffffff;
    let (to, is_contract) = super::alias::resolve(target);
    if to == me {
        return;
    }
    // Only to a contract or known account (rt::alias::can_pay, HD0112).
    assert(is_contract || super::alias::can_pay(to, target), 'hd: unknown beneficiary');
    assert(super::value::transfer(to, bal), 'hd: selfdestruct transfer');
}

/// linkersymbol("path:Lib"): the alias of library Lib as registered in the
/// alias registry (0 if none). `name` is the selector of the library name.
#[inline(never)]
pub fn linkersymbol(name: felt252) -> u256 {
    super::alias::library(name)
}

/// selfbalance(): value-token balance of this contract
#[inline(never)]
pub fn selfbalance() -> u256 {
    super::value::balance_of(starknet::get_contract_address().into())
}

/// extcodesize(a): 1 if a is the alias of a registered hyperdrive contract,
/// else 0 (HD0140). Callers only ever compare it with 0.
/// A linked library's alias (crate::libs) counts as a contract: solc checks
/// a library's code size before calling it.
/// An EIP-1167 proxy (HdClone, rt::create::clone_of) has EVM code: its
/// length, as on the EVM (OpenZeppelin `fetchCloneArgs` and Solady
/// `argsOnClone` subtract 45 from it to find the immutable args).
#[inline(never)]
pub fn extcodesize(a: u256) -> u256 {
    if crate::libs::class_of(a) != 0 {
        return 1;
    }
    let (addr, is_contract) = super::alias::resolve(a);
    if !is_contract {
        return 0;
    }
    if is_clone(addr) {
        let ret = clone_entry(addr, selector!("__hd_code"));
        // [n, len, chunks...]
        return (*ret[1]).into();
    }
    1
}

/// Whether the contract at Starknet address `addr` is an EIP-1167 proxy:
/// its class is the registry's HdClone ('hd.clone').
#[inline(never)]
pub fn is_clone(addr: felt252) -> bool {
    let class: felt252 = starknet::syscalls::get_class_hash_at_syscall(addr.try_into().unwrap()).unwrap_syscall().into();
    class == super::alias::class_of(super::create::CLONE)
}

fn clone_entry(addr: felt252, sel: felt252) -> Span<felt252> {
    starknet::syscalls::call_contract_syscall(addr.try_into().unwrap(), sel, array![].span()).unwrap_syscall()
}

/// The EVM runtime code of `a` if it is an EIP-1167 proxy (HdClone), else
/// None (rt::ctx::extcodecopy).
#[inline(never)]
pub fn clone_code(a: u256) -> Option<super::bytes::Bytes> {
    let target = a & 0xffffffffffffffffffffffffffffffffffffffff;
    if crate::libs::class_of(target) != 0 {
        return None;
    }
    let (addr, is_contract) = super::alias::resolve(target);
    if !is_contract || !is_clone(addr) {
        return None;
    }
    let ret = clone_entry(addr, selector!("__hd_code"));
    Some(super::bytes::from_felts(ret.slice(1, ret.len() - 1)))
}

/// keccak256 of the empty byte string: the EVM's EXTCODEHASH of an
/// existing account without code.
pub const KECCAK_EMPTY: u256 = 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470;

/// extcodehash(a) (HD0141). Spec: an address that is not a hyperdrive
/// contract has no code (as extcodesize says, HD0140), and its hash is the
/// EVM's hash of an existing account without code, keccak256(""); the EVM
/// gives 0 instead for an account that never existed (no nonce, balance or
/// code), which Starknet cannot tell apart. A hyperdrive contract (or a
/// linked library's alias, crate::libs) has a Starknet class, not EVM
/// bytecode: its hash is its class hash, never equal to an EVM code hash.
/// An EIP-1167 proxy (HdClone) has EVM code: keccak256 of it, as on the EVM.
#[inline(never)]
pub fn extcodehash(a: u256) -> u256 {
    let target = a & 0xffffffffffffffffffffffffffffffffffffffff;
    let lib = crate::libs::class_of(target);
    if lib != 0 {
        return lib.into();
    }
    let (addr, is_contract) = super::alias::resolve(target);
    if !is_contract {
        return KECCAK_EMPTY;
    }
    let class = starknet::syscalls::get_class_hash_at_syscall(addr.try_into().unwrap()).unwrap_syscall();
    let h: felt252 = class.into();
    if h == super::alias::class_of(super::create::CLONE) {
        let r = clone_entry(addr, selector!("__hd_code_hash"));
        return u256 { low: (*r[0]).try_into().unwrap(), high: (*r[1]).try_into().unwrap() };
    }
    h.into()
}

// ---- block context (HD0151, HD0152, HD0154) -----------------------------

#[inline(never)]
pub fn timestamp() -> u256 {
    get_execution_info().block_info.block_timestamp.into()
}

#[inline(never)]
pub fn number() -> u256 {
    get_execution_info().block_info.block_number.into()
}

#[inline(never)]
pub fn chainid() -> u256 {
    get_execution_info().tx_info.chain_id.into()
}

#[inline(never)]
pub fn coinbase() -> u256 {
    let s: felt252 = get_execution_info().block_info.sequencer_address.into();
    s.into()
}

/// Blocks behind the current one before Starknet's get_block_hash_syscall
/// serves a block's hash.
pub const BLOCKHASH_LAG: u64 = 10;

/// blockhash(n) (HD0153). Spec, the EVM's BLOCKHASH: with c the current
/// block number, the hash of block n when c - 256 <= n < c, else 0.
/// Starknet: the block hash is a felt (returned as its word); blocks
/// c - 9 .. c - 1 are not served by get_block_hash_syscall yet and give 0
/// (the divergence HD0153 names); n outside the EVM's window gives 0 as on
/// the EVM, without a syscall.
#[inline(never)]
pub fn blockhash(n: u256) -> u256 {
    let c: u64 = get_execution_info().block_info.block_number;
    let c256: u256 = c.into();
    if n >= c256 {
        return 0;
    }
    let back = c256 - n;
    if back > 256 || back < BLOCKHASH_LAG.into() {
        return 0;
    }
    // n < c < 2^64.
    let n64: u64 = n.try_into().unwrap();
    match starknet::syscalls::get_block_hash_syscall(n64) {
        Ok(h) => h.into(),
        Err(_) => 0,
    }
}

/// prevrandao() / difficulty() (HD0155, divergent). Spec: the Starknet
/// block hash of block c - BLOCKHASH_LAG (c the current block number), the
/// newest block whose hash get_block_hash_syscall serves, as a word; 0
/// while c < BLOCKHASH_LAG. Like the EVM's PREVRANDAO it is fixed before
/// the block, public, changes every block and can be influenced by the
/// block producer (here the sequencer): it is not a source of randomness on
/// either chain. Its value never equals the EVM's.
#[inline(never)]
pub fn prevrandao() -> u256 {
    let c: u64 = get_execution_info().block_info.block_number;
    if c < BLOCKHASH_LAG {
        return 0;
    }
    match starknet::syscalls::get_block_hash_syscall(c - BLOCKHASH_LAG) {
        Ok(h) => h.into(),
        Err(_) => 0,
    }
}

/// gas(): a fixed large value; Starknet gas is not EVM gas (HD0150).
#[inline(never)]
pub fn gas() -> u256 {
    0xffffffffffffffff
}

#[inline(never)]
pub fn zero() -> u256 {
    0
}

// ---- logs (HD0130) -------------------------------------------------------

/// logN(p, s, t1..tN): event with keys = topics (each as high, low) and
/// data = memory[p..p+s] in hyperdrive's `[len, chunks...]` encoding.
#[inline(never)]
pub fn log(ref ctx: Ctx, p: u256, s: u256, topics: Span<u256>) {
    ctx::require_not_static(ref ctx);
    let data = ctx::read(ref ctx, p, s);
    let mut keys: Array<felt252> = array![];
    for t in topics {
        keys.append(t.high.into());
        keys.append(t.low.into());
    }
    emit_event_syscall(keys.span(), bytes::to_felts(@data).span()).unwrap_syscall();
}
