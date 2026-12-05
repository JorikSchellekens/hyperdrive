//! Builtins that read or change the Starknet environment.
//! Each maps one EVM concept onto Starknet; see `hyperdrive explain`.

use core::poseidon::poseidon_hash_span;
use starknet::storage_access::{
    StorageAddress, storage_address_from_base_and_offset, storage_base_address_from_felt252,
};
use starknet::syscalls::{emit_event_syscall, storage_read_syscall, storage_write_syscall};
use starknet::{SyscallResultTrait, get_execution_info};
use super::bytes;
use super::ctx::{self, Ctx};

// ---- storage (HD0120) -------------------------------------------------

/// Starknet storage address of half `part` (0 = low, 1 = high) of a slot in
/// a namespace. Namespace 0 is contract storage; others are hyperdrive's.
fn slot_address(ns: felt252, slot: u256, part: u8) -> StorageAddress {
    let h = if ns == 0 {
        poseidon_hash_span(array![slot.high.into(), slot.low.into()].span())
    } else {
        poseidon_hash_span(array![ns, slot.high.into(), slot.low.into()].span())
    };
    storage_address_from_base_and_offset(storage_base_address_from_felt252(h), part)
}

pub(crate) fn read_slot(ns: felt252, slot: u256) -> u256 {
    let lo = storage_read_syscall(0, slot_address(ns, slot, 0)).unwrap_syscall();
    let hi = storage_read_syscall(0, slot_address(ns, slot, 1)).unwrap_syscall();
    u256 { low: lo.try_into().unwrap(), high: hi.try_into().unwrap() }
}

pub(crate) fn write_slot(ns: felt252, slot: u256, v: u256) {
    storage_write_syscall(0, slot_address(ns, slot, 0), v.low.into()).unwrap_syscall();
    storage_write_syscall(0, slot_address(ns, slot, 1), v.high.into()).unwrap_syscall();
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

/// loadimmutable(name): this contract's immutable, or in a delegatecall
/// frame the immutable of the contract whose code runs.
#[inline(never)]
pub fn loadimmutable(ref ctx: super::Ctx, name: felt252) -> u256 {
    if ctx.f.code_owner == 0 {
        return read_slot('hd.immutable', name.into());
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
#[inline(never)]
pub fn caller() -> u256 {
    super::alias::alias_of(get_execution_info().caller_address.into())
}

/// address(): this contract's 160-bit alias (its EVM CREATE address).
#[inline(never)]
pub fn address() -> u256 {
    super::alias::self_alias()
}

/// origin(): the alias of the transaction's account contract.
#[inline(never)]
pub fn origin() -> u256 {
    super::alias::alias_of(get_execution_info().tx_info.account_contract_address.into())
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
    let (to, _) = super::alias::resolve(b & 0xffffffffffffffffffffffffffffffffffffffff);
    if to == me {
        return;
    }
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
#[inline(never)]
pub fn extcodesize(a: u256) -> u256 {
    let (_, is_contract) = super::alias::resolve(a);
    if is_contract { 1 } else { 0 }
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
