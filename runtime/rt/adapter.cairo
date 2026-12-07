//! Helpers for generated adapters (crates/hd-lower/src/adapter.rs): decode
//! EVM ABI arguments into Cairo calldata, call the native contract, encode
//! its results as ABI words. Runs inside the calling contract (library
//! call), so the native contract sees that contract as caller.

use starknet::syscalls::call_contract_syscall;
use super::bytes::{self, Bytes};
use super::ctx;

const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

/// The 4-byte selector of `cd`, or 0 if it is shorter.
pub fn selector(cd: @Bytes) -> u256 {
    if cd.len < 4 {
        return 0;
    }
    bytes::load(cd, 0) / 0x100000000000000000000000000000000000000000000000000000000
}

fn word(cd: @Bytes, k: u32) -> u256 {
    let off: u256 = 4 + 32 * k.into();
    let n: u256 = cd.len.into();
    if off + 32 > n {
        // Calldata too short: the ABI decoder reverts.
        core::panics::panic(empty_revert());
    }
    bytes::load(cd, off)
}

/// uint256 argument k -> u256 (low, high)
pub fn arg_u256(cd: @Bytes, k: u32, ref args: Array<felt252>) {
    let w = word(cd, k);
    args.append(w.low.into());
    args.append(w.high.into());
}

/// uintN / bool argument k -> one felt; out-of-range words revert, as solc's decoder does.
pub fn arg_small(cd: @Bytes, k: u32, bits: u32, ref args: Array<felt252>) {
    let w = word(cd, k);
    let mut limit: u256 = 1;
    let mut i = 0;
    while i < bits {
        limit = limit * 2;
        i += 1;
    }
    if w >= limit {
        core::panics::panic(empty_revert());
    }
    args.append(w.low.into());
}

/// address argument k -> the Starknet address of that alias
/// (rt::alias::resolve_account: a registered address, the transaction's
/// account, or a deployed contract at the alias's number). Fails closed
/// for a function that changes state (`view` false): an alias with no
/// known Starknet address reverts with 'hd: unknown account', since a
/// token sent to the alias's own number would be lost. A view reads the
/// number as is (a balance of an address with no account).
pub fn arg_address(cd: @Bytes, k: u32, view: bool, ref args: Array<felt252>) {
    let w = word(cd, k);
    if w > LOW160 {
        core::panics::panic(empty_revert());
    }
    match super::alias::resolve_account(w) {
        Some(addr) => args.append(addr),
        None => {
            if !view {
                unknown_account();
            }
            args.append(w.try_into().unwrap());
        },
    }
}

/// Revert with `Error("hd: unknown account")`, as Solidity's `revert(...)`.
fn unknown_account() -> core::never {
    let mut c = ctx::new(bytes::empty(), bytes::empty(), false);
    ctx::mstore(ref c, 0, 0x8c379a000000000000000000000000000000000000000000000000000000000);
    ctx::mstore(ref c, 4, 0x20);
    ctx::mstore(ref c, 36, 19);
    ctx::mstore(ref c, 68, 0x68643a20756e6b6e6f776e206163636f756e7400000000000000000000000000);
    ctx::revert(ref c, 0, 100)
}

/// Call the native contract; a failure reverts with no data.
pub fn call(target: felt252, sel: felt252, args: Array<felt252>) -> Span<felt252> {
    match call_contract_syscall(target.try_into().unwrap(), sel, args.span()) {
        Ok(ret) => ret,
        Err(_) => core::panics::panic(empty_revert()),
    }
}

pub fn ret_u256(ret: Span<felt252>, ref i: u32, ref out: Array<u256>) {
    out.append(u256 { low: (*ret[i]).try_into().unwrap(), high: (*ret[i + 1]).try_into().unwrap() });
    i += 2;
}

pub fn ret_small(ret: Span<felt252>, ref i: u32, ref out: Array<u256>) {
    out.append((*ret[i]).into());
    i += 1;
}

/// A returned Starknet address -> its alias.
pub fn ret_address(ret: Span<felt252>, ref i: u32, ref out: Array<u256>) {
    out.append(super::alias::alias_of(*ret[i]));
    i += 1;
}

/// ABI-encode the result words as return data.
pub fn finish(out: Array<u256>) -> Span<felt252> {
    let mut c = ctx::new(bytes::empty(), bytes::empty(), false);
    let n = out.len();
    let mut i = 0;
    while i < n {
        ctx::mstore(ref c, 32 * i.into(), *out[i]);
        i += 1;
    }
    super::entry::finish_call(Err(ctx::halt_return(ref c, 0, 32 * n.into())))
}

/// A function the interface does not have.
pub fn unknown() -> Span<felt252> {
    core::panics::panic(empty_revert())
}

/// Revert with no data: `['hd_revert', 0]` (rt::entry), what the EVM
/// gives for failed ABI decoding.
fn empty_revert() -> Array<felt252> {
    array!['hd_revert', 0]
}
