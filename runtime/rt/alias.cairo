//! 160-bit EVM addresses on Starknet (HD0101, HD0102, HD0160).
//!
//! Every hyperdrive contract has an alias: the address the EVM would have
//! given it, `keccak256(rlp([deployer_alias, nonce]))[12..]`, assigned by the
//! shared `HdRegistry` contract when the constructor runs (or, with
//! `contract_aliases = "starknet"`, the low 160 bits of its Starknet
//! address). The registry maps both ways. Accounts use the low 160 bits of
//! their Starknet address, so small test accounts keep their own number;
//! with `ethereum_accounts = true` an account that claimed an Ethereum
//! address is seen at that address instead. An account above 2^160 can
//! be resolved back from its low 160 bits only if it is the transaction's
//! account or registered them (registry `register_account`).
//! Registered addresses never share an alias and resolve back to themselves
//! (proofs/Hyperdrive/Registry.lean). Assumption A-ALIAS is what remains: an
//! unregistered account's low 160 bits are not a registered alias.
//!
//! The address mode is fixed per build (crate::addr_mode, from
//! hyperdrive.toml `[addresses]`); code in the shared class HdAbi gets it
//! from the contract's type descriptors (rt::abi). Mode bits:
//! ACCOUNTS_LOW160 (claims ignored: every account is its low 160 bits) and
//! STARKNET_ALIASES (a contract is the low 160 bits of its Starknet
//! address). The registry takes the same bits (`register_with`,
//! `resolve_with`).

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

/// Address mode bits (see the module comment).
pub const ACCOUNTS_LOW160: u8 = 1;
pub const STARKNET_ALIASES: u8 = 2;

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
    init_with(registry, deployer, crate::addr_mode::MODE)
}

/// `init` with address mode `mode` given: for a shared class (such as
/// HdTloadProbe in runtime/precompiles.cairo), which registers in the mode
/// of the contract that created it rather than in a mode of its own.
#[inline(never)]
pub fn init_with(registry: felt252, deployer: felt252, mode: u8) -> u256 {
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
        registry.try_into().unwrap(),
        selector!("register_with"),
        array![deployer, mode.into()].span(),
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

#[inline(never)]
pub fn low160(a: felt252) -> u256 {
    let w: u256 = a.into();
    w & LOW160
}

/// This contract's alias.
#[inline(never)]
pub fn self_alias() -> u256 {
    read_slot(NS, SLOT_SELF)
}

/// Alias of any Starknet address, as this contract sees it.
#[inline(never)]
pub fn alias_of(a: felt252) -> u256 {
    alias_of_at(a, get_contract_address().into())
}

/// `alias_of(a)` given this contract's Starknet address `me` (callers that
/// already hold the execution info save a syscall), in this build's mode.
///
/// Spec: the alias of Starknet address `a` for a contract at `me`:
/// - `me` itself: this contract's alias (`self_alias`);
/// - no registry (standalone deployment): the low 160 bits;
/// - STARKNET_ALIASES without claims (mode 3): the low 160 bits, for
///   contracts and accounts alike, with no registry call;
/// - claims ignored (ACCOUNTS_LOW160, mode 1): the registered alias of a
///   contract (registry `contract_alias_of`), else the low 160 bits;
/// - claims honoured (modes 0, 2): the registered alias of a contract or
///   claimed account (`alias_of`), else the low 160 bits.
/// The mode is a constant of the build, so only its branch is compiled.
#[inline(never)]
pub fn alias_of_at(a: felt252, me: felt252) -> u256 {
    if a == me {
        return self_alias();
    }
    if crate::addr_mode::STARKNET_ALIASES && !crate::addr_mode::ETHEREUM_ACCOUNTS {
        return low160(a);
    }
    if crate::addr_mode::ETHEREUM_ACCOUNTS {
        registry_alias(selector!("alias_of"), a)
    } else {
        registry_alias(selector!("contract_alias_of"), a)
    }
}

/// `alias_of_at(a, this contract)` for a contract with address mode `mode`
/// (same spec): for the shared class HdAbi, which serves contracts of every
/// mode (the contract's typed entry point passes its mode in the type
/// descriptor, rt::abi).
#[inline(never)]
pub fn alias_of_mode(a: felt252, mode: u32) -> u256 {
    if a == get_contract_address().into() {
        return self_alias();
    }
    if mode == (ACCOUNTS_LOW160 + STARKNET_ALIASES).into() {
        return low160(a);
    }
    if mode == ACCOUNTS_LOW160.into() {
        registry_alias(selector!("contract_alias_of"), a)
    } else {
        registry_alias(selector!("alias_of"), a)
    }
}

/// The registry's answer to `sel(a)` (`alias_of` or `contract_alias_of`),
/// else the low 160 bits of `a`.
fn registry_alias(sel: felt252, a: felt252) -> u256 {
    let reg = registry();
    if reg == 0 {
        return low160(a);
    }
    let ret = call_contract_syscall(reg.try_into().unwrap(), sel, array![a].span()).unwrap_syscall();
    let r = u256 { low: (*ret[0]).try_into().unwrap(), high: (*ret[1]).try_into().unwrap() };
    if r == 0 { low160(a) } else { r }
}

/// Alias of the transaction's account `account`, or None if it may be
/// registered. Spec: without claims (ACCOUNTS_LOW160) every account is its
/// low 160 bits, and the transaction's account is never a registered
/// contract: a Solidity contract compiled by hyperdrive has no
/// `__validate__`/`__execute__` entry points, so it cannot send a
/// transaction (assumption A-TX-ACCOUNT also excludes native links of
/// account contracts). So no registry call is needed for it.
#[inline(always)]
pub fn tx_account_alias(account: felt252) -> Option<u256> {
    if crate::addr_mode::ETHEREUM_ACCOUNTS {
        None
    } else {
        Some(low160(account))
    }
}

/// Starknet address of an alias, and whether it is a contract. Accounts
/// that claimed an Ethereum address resolve to their Starknet address
/// (with `ethereum_accounts = true`; otherwise a claimed alias counts as
/// unregistered); unregistered aliases are taken to be account addresses
/// as-is. With STARKNET_ALIASES an unregistered alias may be the low 160
/// bits of a registered contract (`resolve_with`).
#[inline(never)]
pub fn resolve(alias: u256) -> (felt252, bool) {
    let (a, c, _) = resolve_adapter(alias);
    (a, c)
}

/// `resolve`, plus the adapter class of a native link (0 if none).
///
/// Spec (Registry.lean `resolveTx`): this contract's own alias is itself;
/// else the registry's `resolve_with(alias, MODE)` (a registered contract,
/// a claimed alias, or an account that registered its low 160 bits); else,
/// if the alias is the low 160 bits of the transaction's account, that
/// account (an unregistered account above 2^160 cannot be recovered from its low bits by the registry, but
/// the one that sent the transaction is known: `msg.sender` of a top-level
/// call, the payer of `transferFrom(msg.sender, ...)`); else the alias's
/// own number. For accounts below 2^160 the last two cases agree
/// (`resolveTx_eq`), so the local runner and revm see no difference.
#[inline(never)]
pub fn resolve_adapter(alias: u256) -> (felt252, bool, felt252) {
    let a = alias & LOW160;
    if a == self_alias() {
        return (get_contract_address().into(), true, 0);
    }
    let reg = registry();
    if reg != 0 {
        // resolve_with(alias, 0) is resolve(alias).
        let ret = call_contract_syscall(
            reg.try_into().unwrap(),
            selector!("resolve_with"),
            array![a.low.into(), a.high.into(), crate::addr_mode::MODE.into()].span(),
        )
            .unwrap_syscall();
        let r = *ret[0];
        if r != 0 {
            return (r, *ret[1] != 0, *ret[2]);
        }
    }
    (tx_account_or(a), false, 0)
}

/// `resolve` for a contract of address mode `mode` (the same spec, with
/// `mode` in place of this build's): for the shared class HdClone, which
/// resolves its implementation in the mode of the contract that created it.
/// Only whether the alias is a contract matters there, so a non-contract's
/// address is the alias's own number.
#[inline(never)]
pub fn resolve_mode(alias: u256, mode: u8) -> (felt252, bool) {
    let a = alias & LOW160;
    if a == self_alias() {
        return (get_contract_address().into(), true);
    }
    let reg = registry();
    if reg != 0 {
        let ret = call_contract_syscall(
            reg.try_into().unwrap(), selector!("resolve_with"), array![a.low.into(), a.high.into(), mode.into()].span(),
        )
            .unwrap_syscall();
        let r = *ret[0];
        if r != 0 {
            return (r, *ret[1] != 0);
        }
    }
    (a.try_into().unwrap(), false)
}

/// The transaction's account if `a` is its low 160 bits, else `a` itself.
/// For an alias the registry does not know (Registry.lean `resolveTx`).
#[inline(never)]
pub fn tx_account_or(a: u256) -> felt252 {
    let tx: felt252 = starknet::get_execution_info().tx_info.account_contract_address.into();
    if tx != 0 && low160(tx) == a {
        return tx;
    }
    a.try_into().unwrap()
}

/// Whether value may be paid to `addr`, the Starknet address that
/// `resolve_adapter` gave alias `a` with no contract there (Registry.lean
/// `payeeOf`, `payee_sound`). Spec: yes if `addr` is not the alias's own
/// number (the registry's account, claimed or registered with
/// `register_account`, or the transaction's account: the only other
/// answers); else yes only if a contract (an account) is deployed at
/// that number (class hash nonzero, as for the local runner's accounts).
/// Otherwise no: a Starknet account above 2^160 is seen at its low 160
/// bits, and value sent to that number would be lost (A-ALIAS). The caller
/// fails the payment instead (`call` returns 0, selfdestruct reverts).
#[inline(never)]
pub fn can_pay(addr: felt252, a: u256) -> bool {
    let n: felt252 = (a & LOW160).try_into().unwrap();
    if addr != n {
        return true;
    }
    if n == 0 {
        return false;
    }
    let class: felt252 = starknet::syscalls::get_class_hash_at_syscall(n.try_into().unwrap()).unwrap_syscall().into();
    class != 0
}

/// The Starknet address an address argument of a native contract call
/// names (rt::adapter::arg_address; Registry.lean `adapterAddr`), the same
/// for every address mode so one adapter class serves every contract:
/// the registry's `resolve_with(alias, 2)` (a claimed Ethereum address is
/// its account; a registered contract's low 160 bits are that contract; an
/// account that registered its low 160 bits is that account);
/// else the transaction's account if the alias is its low 160 bits; else
/// the alias's own number if a contract is deployed there (the class hash
/// is nonzero); else None. The adapter fails closed on None for functions
/// that change state: a token sent to the alias's number would be lost.
#[inline(never)]
pub fn resolve_account(alias: u256) -> Option<felt252> {
    let a = alias & LOW160;
    if a == self_alias() {
        return Some(get_contract_address().into());
    }
    let reg = registry();
    if reg != 0 {
        let ret = call_contract_syscall(
            reg.try_into().unwrap(), selector!("resolve_with"), array![a.low.into(), a.high.into(), STARKNET_ALIASES.into()].span(),
        )
            .unwrap_syscall();
        if *ret[0] != 0 {
            return Some(*ret[0]);
        }
    }
    let tx: felt252 = starknet::get_execution_info().tx_info.account_contract_address.into();
    if tx != 0 && low160(tx) == a {
        return Some(tx);
    }
    let n: felt252 = a.try_into().unwrap();
    if n == 0 {
        return None;
    }
    let class: felt252 = starknet::syscalls::get_class_hash_at_syscall(n.try_into().unwrap()).unwrap_syscall().into();
    if class != 0 {
        Some(n)
    } else {
        None
    }
}
