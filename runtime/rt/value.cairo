//! Native value as an ERC20 (HD0110, HD0111).
//!
//! The alias registry names the network's value token (ETH or STRK; the
//! local runner's HdValue). `msg.value` is the amount of it moved into the
//! contract for this call, `balance(a)` its token balance. Value moves by
//! pull: the sender approves the callee, whose `__evm_call_value` entry
//! point takes the amount with `transfer_from` before running. A failing
//! callee therefore undoes the transfer together with its other effects.
//! Without a value token no address holds value, which is the EVM in a
//! world without balances: callvalue and balances are 0 and any value
//! transfer fails.

use starknet::syscalls::call_contract_syscall;
use starknet::{get_caller_address, get_contract_address};

fn token() -> felt252 {
    super::alias::value_token()
}

fn u(ret: Span<felt252>) -> u256 {
    u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() }
}

/// Token balance of a Starknet address.
#[inline(never)]
pub fn balance_of(who: felt252) -> u256 {
    let t = token();
    if t == 0 {
        return 0;
    }
    match call_contract_syscall(t.try_into().unwrap(), selector!("balance_of"), array![who].span()) {
        Ok(ret) => u(ret),
        Err(_) => 0,
    }
}

fn token_call(sel: felt252, args: Array<felt252>) -> bool {
    let t = token();
    if t == 0 {
        return false;
    }
    match call_contract_syscall(t.try_into().unwrap(), sel, args.span()) {
        Ok(ret) => ret.len() > 0 && *ret[0] != 0,
        Err(_) => false,
    }
}

/// Send `amount` from this contract to `to`.
#[inline(never)]
pub fn transfer(to: felt252, amount: u256) -> bool {
    token_call(selector!("transfer"), array![to, amount.low.into(), amount.high.into()])
}

/// Let `spender` take `amount` from this contract.
#[inline(never)]
pub fn approve(spender: felt252, amount: u256) -> bool {
    token_call(selector!("approve"), array![spender, amount.low.into(), amount.high.into()])
}

/// Entry hook of `__evm_call_value`: take `value` from the caller.
#[inline(never)]
pub fn receive(value: u256) {
    if value == 0 {
        return;
    }
    let me: felt252 = get_contract_address().into();
    let from: felt252 = get_caller_address().into();
    let ok = token_call(selector!("transfer_from"), array![from, me, value.low.into(), value.high.into()]);
    assert(ok, 'hd: value not received');
}
