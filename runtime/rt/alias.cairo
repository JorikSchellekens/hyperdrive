//! 160-bit EVM addresses on Starknet (HD0101, HD0102, HD0160).
//!
//! Every hyperdrive contract has an alias: the address the EVM would have
//! given it, `keccak256(rlp([deployer_alias, nonce]))[12..]`, assigned by the
//! shared `HdRegistry` contract when the constructor runs. The registry maps
//! both ways. Starknet addresses that are not registered (accounts) use their
//! low 160 bits as alias, so small test accounts keep their own number.
//! Assumption A-ALIAS: no two registered addresses share an alias.

use starknet::syscalls::call_contract_syscall;
use starknet::{SyscallResultTrait, get_contract_address};
use super::env::{read_slot, write_slot};

const NS: felt252 = 'hd.alias';
const SLOT_REGISTRY: u256 = 0;
const SLOT_SELF: u256 = 1;
const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

/// Constructor hook: remember the registry and obtain this contract's alias.
pub fn init(registry: felt252, deployer: felt252) {
    write_slot(NS, SLOT_REGISTRY, registry.into());
    if registry == 0 {
        // No registry (standalone deployment): fall back to the low bits.
        let me: felt252 = get_contract_address().into();
        write_slot(NS, SLOT_SELF, low160(me));
        return;
    }
    let ret = call_contract_syscall(
        registry.try_into().unwrap(), selector!("register"), array![deployer].span(),
    )
        .unwrap_syscall();
    write_slot(NS, SLOT_SELF, u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() });
}

fn registry() -> felt252 {
    read_slot(NS, SLOT_REGISTRY).try_into().unwrap()
}

fn low160(a: felt252) -> u256 {
    let w: u256 = a.into();
    w & LOW160
}

/// This contract's alias.
pub fn self_alias() -> u256 {
    read_slot(NS, SLOT_SELF)
}

/// Alias of any Starknet address.
pub fn alias_of(a: felt252) -> u256 {
    if a == get_contract_address().into() {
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

/// Starknet address of an alias, and whether it is a registered contract.
/// Unregistered aliases are taken to be account addresses as-is.
pub fn resolve(alias: u256) -> (felt252, bool) {
    let a = alias & LOW160;
    if a == self_alias() {
        return (get_contract_address().into(), true);
    }
    let reg = registry();
    if reg != 0 {
        let ret = call_contract_syscall(
            reg.try_into().unwrap(), selector!("resolve"), array![a.low.into(), a.high.into()].span(),
        )
            .unwrap_syscall();
        let r = *ret[0];
        if r != 0 {
            return (r, true);
        }
    }
    (a.try_into().unwrap(), false)
}
