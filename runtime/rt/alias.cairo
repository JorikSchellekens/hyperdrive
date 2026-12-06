//! 160-bit EVM addresses on Starknet (HD0101, HD0102, HD0160).
//!
//! Every hyperdrive contract has an alias: the address the EVM would have
//! given it, `keccak256(rlp([deployer_alias, nonce]))[12..]`, assigned by the
//! shared `HdRegistry` contract when the constructor runs. The registry maps
//! both ways. Starknet addresses that are not registered (accounts) use their
//! low 160 bits as alias, so small test accounts keep their own number.
//! Registered addresses never share an alias and resolve back to themselves
//! (proofs/Hyperdrive/Registry.lean). Assumption A-ALIAS is what remains: an
//! unregistered account's low 160 bits are not a registered alias.

use starknet::syscalls::call_contract_syscall;
use starknet::{SyscallResultTrait, get_contract_address};
use super::env::{read_slot, write_slot};

const NS: felt252 = 'hd.alias';
const SLOT_REGISTRY: u256 = 0;
const SLOT_SELF: u256 = 1;
const SLOT_VALUE_TOKEN: u256 = 2;
const SLOT_SALT: u256 = 3;
/// Hash of the transaction that created this contract (for EIP-6780).
const SLOT_CREATED_IN: u256 = 4;
/// Deployer allowed to run the deferred constructor (`__hd_init`), or 0.
const SLOT_DEFERRED: u256 = 5;
const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

/// Starknet's Universal Deployer Contracts (current and legacy).
const UDC: felt252 = 0x02ceed65a4bd731034c01113685c831b01c15d7d432f71afb1cf1634b53a2125;
const UDC_LEGACY: felt252 = 0x041a78e741e5af2fec34b695679bc6891742439f7afb8484ecd7766661ad02bf;

/// The deployer behind `caller`. A contract deployed through the Universal
/// Deployer is created by the transaction's account, as an EVM creation
/// transaction is by its sender: its constructor sees that account as
/// msg.sender, and its alias counts that account's deployments (HD0101).
/// Any other caller is itself.
pub fn deployer(caller: felt252) -> felt252 {
    if caller == UDC || caller == UDC_LEGACY {
        return starknet::get_execution_info().tx_info.account_contract_address.into();
    }
    caller
}

/// Constructor hook: remember the registry and obtain this contract's alias.
/// Returns the value the creator sent along (`new C{value: v}`), already
/// moved to this contract: the constructor's `msg.value`.
#[inline(never)]
pub fn init(registry: felt252, deployer: felt252) -> u256 {
    write_slot(NS, SLOT_REGISTRY, registry.into());
    let tx: felt252 = starknet::get_execution_info().tx_info.transaction_hash;
    write_slot(NS, SLOT_CREATED_IN, tx.into());
    if registry == 0 {
        // No registry (standalone deployment): fall back to the low bits.
        let me: felt252 = get_contract_address().into();
        write_slot(NS, SLOT_SELF, low160(me));
        return 0;
    }
    let ret = call_contract_syscall(
        registry.try_into().unwrap(), selector!("register"), array![deployer].span(),
    )
        .unwrap_syscall();
    write_slot(NS, SLOT_SELF, u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() });
    let tok = call_contract_syscall(registry.try_into().unwrap(), selector!("value_token"), array![].span())
        .unwrap_syscall();
    write_slot(NS, SLOT_VALUE_TOKEN, (*tok[0]).into());
    u256 { low: (*ret[2]).try_into().unwrap(), high: (*ret[3]).try_into().unwrap() }
}

/// First phase of a deferred deployment: remember the registry and the
/// deployer, who alone may run the Solidity constructor (`take_deferred`).
#[inline(never)]
pub fn defer(registry: felt252, deployer: felt252) {
    write_slot(NS, SLOT_REGISTRY, registry.into());
    write_slot(NS, SLOT_DEFERRED, deployer.into());
}

/// Second phase: `caller` must be the recorded deployer; clears the record
/// (so the constructor runs once) and returns the registry.
#[inline(never)]
pub fn take_deferred(caller: felt252) -> felt252 {
    let d = read_slot(NS, SLOT_DEFERRED);
    assert(d != 0 && d == caller.into(), 'hd: not the deployer');
    write_slot(NS, SLOT_DEFERRED, 0);
    read_slot(NS, SLOT_REGISTRY).try_into().unwrap()
}

/// Was this contract created by the current transaction?
#[inline(never)]
pub fn created_this_tx() -> bool {
    let tx: felt252 = starknet::get_execution_info().tx_info.transaction_hash;
    read_slot(NS, SLOT_CREATED_IN) == tx.into()
}

/// Class hash declared in the registry for Solidity contract `name`
/// (its selector), or 0.
#[inline(never)]
pub fn class_of(name: felt252) -> felt252 {
    let reg = registry();
    if reg == 0 {
        return 0;
    }
    let ret = call_contract_syscall(reg.try_into().unwrap(), selector!("class_of"), array![name].span())
        .unwrap_syscall();
    *ret[0]
}

/// Alias of the library registered under `name` (its selector), or 0.
#[inline(never)]
pub fn library(name: felt252) -> u256 {
    let reg = registry();
    if reg == 0 {
        return 0;
    }
    let ret = call_contract_syscall(reg.try_into().unwrap(), selector!("library"), array![name].span())
        .unwrap_syscall();
    u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() }
}

/// A fresh deployment salt for each contract this contract creates.
#[inline(never)]
pub fn next_salt() -> felt252 {
    let s = read_slot(NS, SLOT_SALT) + 1;
    write_slot(NS, SLOT_SALT, s);
    s.try_into().unwrap()
}

/// The network's value token (rt::value), or 0 for none.
#[inline(never)]
pub fn value_token() -> felt252 {
    read_slot(NS, SLOT_VALUE_TOKEN).try_into().unwrap()
}

#[inline(never)]
pub fn registry() -> felt252 {
    read_slot(NS, SLOT_REGISTRY).try_into().unwrap()
}

fn low160(a: felt252) -> u256 {
    let w: u256 = a.into();
    w & LOW160
}

/// This contract's alias.
#[inline(never)]
pub fn self_alias() -> u256 {
    read_slot(NS, SLOT_SELF)
}

/// Alias of any Starknet address.
#[inline(never)]
pub fn alias_of(a: felt252) -> u256 {
    alias_of_at(a, get_contract_address().into())
}

/// `alias_of(a)` given this contract's Starknet address `me` (callers that
/// already hold the execution info save a syscall).
#[inline(never)]
pub fn alias_of_at(a: felt252, me: felt252) -> u256 {
    if a == me {
        return self_alias();
    }
    let reg = registry();
    if reg == 0 {
        return low160(a);
    }
    let ret = call_contract_syscall(reg.try_into().unwrap(), selector!("alias_of"), array![a].span()).unwrap_syscall();
    let r = u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() };
    if r == 0 { low160(a) } else { r }
}

/// Starknet address of an alias, and whether it is a contract. Accounts
/// that claimed an Ethereum address resolve to their Starknet address;
/// unregistered aliases are taken to be account addresses as-is.
#[inline(never)]
pub fn resolve(alias: u256) -> (felt252, bool) {
    let (a, c, _) = resolve_adapter(alias);
    (a, c)
}

/// `resolve`, plus the adapter class of a native link (0 if none).
#[inline(never)]
pub fn resolve_adapter(alias: u256) -> (felt252, bool, felt252) {
    let a = alias & LOW160;
    if a == self_alias() {
        return (get_contract_address().into(), true, 0);
    }
    let reg = registry();
    if reg != 0 {
        let ret = call_contract_syscall(
            reg.try_into().unwrap(), selector!("resolve"), array![a.low.into(), a.high.into()].span(),
        )
            .unwrap_syscall();
        let r = *ret[0];
        if r != 0 {
            return (r, *ret[1] != 0, *ret[2]);
        }
    }
    (a.try_into().unwrap(), false, 0)
}
