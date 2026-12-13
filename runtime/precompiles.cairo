//! The EVM precompiles (rt::precompile) as shared classes, each declared
//! once per network and registered in the HdRegistry under its name
//! (rt::precompile::class_of). Contracts run them by library call
//! (rt::precompile::call), so their own classes carry no precompile code:
//! the bn254, bls12-381, blake2f and ripemd160 code would otherwise put
//! every contract that makes a call over Starknet's class size limit.
//! One class holding all of them is itself over that limit, so they are
//! split by address; each class reaches only its group's code.
//! None touches storage, so running them in the caller's context is safe.

use crate::rt;
use rt::bytes::Bytes;

/// `[1, len, chunks...]` with `out`, or `[0]` if the precompile failed.
fn encode(out: Option<Bytes>) -> Span<felt252> {
    match out {
        Some(out) => {
            let mut r = array![1];
            r.append_span(rt::bytes::to_felts(@out).span());
            r.span()
        },
        None => array![0].span(),
    }
}

/// 0x01..0x09 and 0x100 (rt::precompile::run_misc), registered as
/// `'hd.precompiles'`.
#[starknet::contract]
pub mod HdPrecompiles {
    use crate::rt;

    #[storage]
    struct Storage {}

    /// `[1, len, chunks...]` with precompile `addr`'s output on `input`
    /// (`[len, chunks...]`), or `[0]` if the precompile fails.
    #[external(v0)]
    fn run(self: @ContractState, addr: u256, input: Span<felt252>) -> Span<felt252> {
        super::encode(rt::precompile::run_misc(addr, @rt::bytes::from_felts(input)))
    }
}

/// 0x0a (KZG) and 0x0b..0x11 (bls12-381, rt::bls), registered as
/// `'hd.precompiles.bls'`.
#[starknet::contract]
pub mod HdPrecompilesBls {
    use crate::rt;

    #[storage]
    struct Storage {}

    /// As HdPrecompiles::run, for 0x0a..0x11.
    #[external(v0)]
    fn run(self: @ContractState, addr: u256, input: Span<felt252>) -> Span<felt252> {
        super::encode(rt::precompile::run_bls(addr, @rt::bytes::from_felts(input)))
    }
}

/// The typed-ABI codec (rt::abi), registered as `'hd.abi'`: every
/// contract's typed entry points run it by library call, so no contract
/// class carries it. It touches only the calling contract's hyperdrive
/// state through that contract's own `__evm_call`.
#[starknet::contract]
pub mod HdAbi {
    use crate::rt;

    #[storage]
    struct Storage {}

    /// The Serde felts of the result of typed entry point `sel` on the
    /// Serde arguments `args` (rt::abi::run_typed).
    #[external(v0)]
    fn typed(
        ref self: ContractState, sel: u32, is_static: bool, ins: Span<felt252>, outs: Span<felt252>, args: Span<felt252>,
    ) -> Span<felt252> {
        rt::abi::run_typed(sel, is_static, ins, outs, args)
    }

    /// The typed constructor's arguments as `[len, chunks...]`.
    #[external(v0)]
    fn ctor_args(ref self: ContractState, ins: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
        rt::abi::run_ctor_args(ins, args)
    }
}

/// Seaport 1.6's TLOAD probe, registered as `'hd.probe.tload'`
/// (rt::create::TLOAD_PROBE). A shim, outside the lowering and its proof:
/// no contract compiles this code, `create` deploys it for one fixed raw
/// init code (rt::create::known_init).
///
/// Spec. EVM init code 0x6002601e613d5c3d52f3 (rt::create::TLOAD_PROBE_INIT)
/// returns the runtime code 0x3d5c: RETURNDATASIZE, TLOAD, then the end of
/// the code, which is STOP. On an EVM with transient storage (Cancun and
/// later; hyperdrive has it, rt::env::tload, HD0121) every call of that
/// code, with any calldata, value, static flag or caller, succeeds with
/// empty return data and changes no state. Each entry point below does
/// exactly that: it reads transient slot 0 (and discards it, as TLOAD's
/// result is never used) and returns no data. Seaport's ReentrancyGuard
/// staticcalls the probe and so finds TSTORE supported
/// (`_tstoreInitialSupport = true`), as on Ethereum since Cancun.
///
/// Creation follows the two phases of every created contract (rt::create):
/// the constructor records the registry and the deployer; `__hd_init`, run
/// by the deployer once, registers the alias the EVM gives the child
/// (CREATE or CREATE2 address of the creator) in the creator's address
/// mode and takes value sent along, as `create` with value does.
#[starknet::contract]
pub mod HdTloadProbe {
    use crate::rt;

    #[storage]
    struct Storage {}

    #[constructor]
    fn constructor(ref self: ContractState, registry: felt252) {
        rt::alias::defer(registry, starknet::get_caller_address().into());
    }

    /// Second phase: registration in address mode `mode` (the creator's).
    /// Only the deployer may call it, once.
    #[external(v0)]
    fn __hd_init(ref self: ContractState, mode: u8) {
        let caller: felt252 = starknet::get_caller_address().into();
        let registry = rt::alias::take_deferred(caller);
        // The value, if any, is already this contract's balance.
        let _ = rt::alias::init_with(registry, rt::alias::deployer(caller), mode);
    }

    /// Its registry name (compiled contracts return the selector of their
    /// Solidity name; tools that adopt created contracts skip this one).
    #[external(v0)]
    fn __hd_name(self: @ContractState) -> felt252 {
        rt::create::TLOAD_PROBE
    }

    /// This contract's 160-bit EVM address.
    #[external(v0)]
    fn __hd_alias(self: @ContractState) -> u256 {
        rt::alias::self_alias()
    }

    /// RETURNDATASIZE TLOAD STOP: tload(0), no return data.
    fn run() -> Span<felt252> {
        let _ = rt::env::tload(0);
        rt::bytes::to_felts(@rt::bytes::empty()).span()
    }

    #[external(v0)]
    fn __evm_call(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        let _ = calldata;
        run()
    }

    #[external(v0)]
    fn __evm_staticcall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        let _ = calldata;
        run()
    }

    /// The code does not look at CALLVALUE: value is accepted.
    #[external(v0)]
    fn __evm_call_value(ref self: ContractState, calldata: Span<felt252>, value: u256) -> Span<felt252> {
        let _ = calldata;
        rt::value::receive(value);
        run()
    }

    /// delegatecall: the same code in the caller's context (its transient
    /// storage is read). Consumes the caller's one-shot flag as compiled
    /// contracts do (rt::call::delegate_entry).
    #[external(v0)]
    fn __evm_delegatecall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        let _ = calldata;
        let _ = rt::call::delegate_entry();
        run()
    }
}

/// An EIP-1167 minimal proxy (clone), registered as `'hd.clone'`
/// (rt::create::CLONE). A shim, outside the lowering and its proof: no
/// contract compiles this code, `create` deploys it for the minimal proxy
/// init codes of OpenZeppelin Clones and Solady LibClone
/// (rt::create::clone_of). Also the code-data contracts of Balancer's
/// CodeDeployer (kind 2): no proxy, only bytes that EXTCODE* read; a call
/// stops at once when the bytes start with STOP (or are empty) and fails
/// otherwise (their code is not run).
///
/// Spec. The proxy's runtime code (EIP-1167, and Solady's 44-byte and
/// PUSH0 variants, optionally followed by immutable args, which are never
/// executed) copies the calldata, DELEGATECALLs the implementation with
/// it and all gas, then RETURNs the return data on success and REVERTs with
/// it on failure (proofs/Hyperdrive/Clones.lean `runtime_forwards`). It
/// never reads CALLVALUE, so value is accepted. Each `__evm_*` entry point
/// does exactly that with rt::call::forward: the implementation's code runs
/// on this contract's storage, with its caller, value and static flag; its
/// return data or revert data is this call's. `__evm_delegatecall` (this
/// proxy's code run by another contract's delegatecall) does the same in
/// the delegating contract's storage, with that frame's value and static
/// flag, reading the implementation from this proxy (the code owner).
///
/// EXTCODESIZE, EXTCODEHASH and EXTCODECOPY of the proxy read its EVM
/// runtime code (`__hd_code`, `__hd_code_hash`; rt::env::extcodesize and
/// friends), so OpenZeppelin `fetchCloneArgs` and Solady `argsOnClone`
/// read the immutable args as on the EVM.
///
/// Creation follows the two phases of every created contract (rt::create):
/// the constructor records the registry and the deployer; `__hd_init`, run
/// by the deployer once, registers the alias the EVM gives the proxy
/// (CREATE or CREATE2 address of the creator) in the creator's address
/// mode, and records the implementation, that mode and the runtime code.
#[starknet::contract]
pub mod HdClone {
    use crate::rt;
    use rt::env::{read_slot, write_slot};

    const NS: felt252 = 'hd.clone';
    const SLOT_IMPL: u256 = 0;
    const SLOT_MODE: u256 = 1;
    const SLOT_HASH: u256 = 2;
    const SLOT_LEN: u256 = 3;
    /// Chunk k of the runtime code is slot CODE + k.
    const SLOT_CODE: u256 = 4;
    /// How the runtime forwards (rt::create::Clone): kind, recv, topic,
    /// then the suffix's length and chunks.
    const NS_P: felt252 = 'hd.clone.p';
    const P_KIND: u256 = 0;
    const P_RECV: u256 = 1;
    const P_TOPIC: u256 = 2;
    const P_SUFFIX_LEN: u256 = 3;
    const P_SUFFIX: u256 = 4;

    #[storage]
    struct Storage {}

    #[constructor]
    fn constructor(ref self: ContractState, registry: felt252) {
        rt::alias::defer(registry, starknet::get_caller_address().into());
    }

    fn store_bytes(ns: felt252, len_slot: u256, first: u256, b: @rt::bytes::Bytes) {
        write_slot(ns, len_slot, b.len.into());
        let mut k = first;
        for c in b.chunks {
            write_slot(ns, k, (*c).into());
            k += 1;
        }
    }

    fn load_bytes(ns: felt252, len_slot: u256, first: u256) -> Span<felt252> {
        let len: u32 = read_slot(ns, len_slot).try_into().unwrap();
        let mut out = array![len.into()];
        let mut k = first;
        let end = first + ((len + 15) / 16).into();
        while k < end {
            let c: felt252 = read_slot(ns, k).try_into().unwrap();
            out.append(c);
            k += 1;
        }
        out.span()
    }

    /// Second phase: registration in address mode `mode` (the creator's),
    /// with the proxy rt::create::clone_of recognised: its kind,
    /// implementation, EVM runtime code, receive event and calldata suffix
    /// (byte strings as `[len, chunks...]`). Only the deployer may call it,
    /// once. A kind 1 (ERC-1967) proxy's init code stores the
    /// implementation in ERC1967_SLOT, so this does too.
    #[external(v0)]
    fn __hd_init(
        ref self: ContractState, mode: u8, kind: u8, implementation: u256, code: Span<felt252>, recv: bool,
        topic: u256, suffix: Span<felt252>,
    ) {
        let caller: felt252 = starknet::get_caller_address().into();
        let registry = rt::alias::take_deferred(caller);
        // The value, if any, is already this contract's balance.
        let _ = rt::alias::init_with(registry, rt::alias::deployer(caller), mode);
        write_slot(NS, SLOT_IMPL, implementation);
        write_slot(NS, SLOT_MODE, mode.into());
        let b = rt::bytes::from_felts(code);
        write_slot(NS, SLOT_HASH, rt::ctx::keccak_bytes(@b));
        store_bytes(NS, SLOT_LEN, SLOT_CODE, @b);
        write_slot(NS_P, P_KIND, kind.into());
        write_slot(NS_P, P_RECV, if recv { 1 } else { 0 });
        write_slot(NS_P, P_TOPIC, topic);
        store_bytes(NS_P, P_SUFFIX_LEN, P_SUFFIX, @rt::bytes::from_felts(suffix));
        if kind == 1 {
            write_slot(0, rt::create::ERC1967_SLOT, implementation);
        }
    }

    /// Its registry name (compiled contracts return the selector of their
    /// Solidity name; tools that adopt created contracts skip this one).
    #[external(v0)]
    fn __hd_name(self: @ContractState) -> felt252 {
        rt::create::CLONE
    }

    /// This contract's 160-bit EVM address.
    #[external(v0)]
    fn __hd_alias(self: @ContractState) -> u256 {
        rt::alias::self_alias()
    }

    /// How this proxy forwards: the implementation's alias, the address
    /// mode it resolves in, kind, recv, topic and the calldata suffix
    /// (`[len, chunks...]`).
    #[external(v0)]
    fn __hd_clone(self: @ContractState) -> (u256, u8, u8, bool, u256, Span<felt252>) {
        (
            read_slot(NS, SLOT_IMPL), read_slot(NS, SLOT_MODE).try_into().unwrap(),
            read_slot(NS_P, P_KIND).try_into().unwrap(), read_slot(NS_P, P_RECV) == 1, read_slot(NS_P, P_TOPIC),
            load_bytes(NS_P, P_SUFFIX_LEN, P_SUFFIX),
        )
    }

    /// The EVM runtime code, `[len, chunks...]`.
    #[external(v0)]
    fn __hd_code(self: @ContractState) -> Span<felt252> {
        load_bytes(NS, SLOT_LEN, SLOT_CODE)
    }

    /// keccak256 of the EVM runtime code (EXTCODEHASH).
    #[external(v0)]
    fn __hd_code_hash(self: @ContractState) -> u256 {
        read_slot(NS, SLOT_HASH)
    }

    /// Reads an EVM storage slot (the implementation's storage layout, on
    /// this proxy's storage). Only in the local runner's build (it compares
    /// slots with revm).
    #[cfg(test)]
    #[external(v0)]
    fn __hd_sload(self: @ContractState, slot: u256) -> u256 {
        rt::env::sload(slot)
    }

    /// What the runtime code does with `calldata` (`[len, chunks...]`) in
    /// the executing storage, with `value` and `is_static` the frame's.
    /// Kind 2 (code data): stop with no data if `recv` (the code is empty
    /// or starts with STOP), else fail ('hd: call of code data'). Otherwise
    /// 0xSplits' receive branch (empty calldata: LOG1(topic, value), stop;
    /// a log in a static frame halts), else a delegatecall of the
    /// implementation (kind 1: the address in ERC1967_SLOT of the
    /// executing storage) with calldata ++ suffix.
    fn run(
        imp: u256, mode: u8, kind: u8, recv: bool, topic: u256, suffix: Span<felt252>, calldata: Span<felt252>,
        value: u256, is_static: bool,
    ) -> Span<felt252> {
        if kind == 2 {
            // Code data (CodeDeployer): not a proxy. Its code runs only if
            // it stops at once (`recv`: STOP first, or empty); any other
            // code is not run, and the call fails with no data.
            assert(recv, 'hd: call of code data');
            return rt::bytes::to_felts(@rt::bytes::empty()).span();
        }
        if recv && *calldata[0] == 0 {
            if is_static {
                core::panics::panic(array!['hd_static']);
            }
            let data = rt::bytes::to_felts(@rt::bytes::from_felts(array![32, value.high.into(), value.low.into()].span()));
            starknet::SyscallResultTrait::unwrap_syscall(
                starknet::syscalls::emit_event_syscall(array![topic.high.into(), topic.low.into()].span(), data.span()),
            );
            return rt::bytes::to_felts(@rt::bytes::empty()).span();
        }
        let target = if kind == 1 { read_slot(0, rt::create::ERC1967_SLOT) } else { imp };
        let input = if *suffix[0] == 0 {
            calldata
        } else {
            let cd = rt::bytes::from_felts(calldata);
            rt::bytes::to_felts(@rt::bytes::concat(@cd, @rt::bytes::from_felts(suffix))).span()
        };
        rt::call::forward(target, mode, input, value, is_static)
    }

    fn own(calldata: Span<felt252>, value: u256, is_static: bool) -> Span<felt252> {
        run(
            read_slot(NS, SLOT_IMPL), read_slot(NS, SLOT_MODE).try_into().unwrap(),
            read_slot(NS_P, P_KIND).try_into().unwrap(), read_slot(NS_P, P_RECV) == 1, read_slot(NS_P, P_TOPIC),
            load_bytes(NS_P, P_SUFFIX_LEN, P_SUFFIX), calldata, value, is_static,
        )
    }
    #[external(v0)]
    fn __evm_call(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        own(calldata, 0, false)
    }

    #[external(v0)]
    fn __evm_staticcall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        own(calldata, 0, true)
    }

    /// Value is accepted (none of the runtimes checks CALLVALUE), and the
    /// implementation's frame has it as msg.value.
    #[external(v0)]
    fn __evm_call_value(ref self: ContractState, calldata: Span<felt252>, value: u256) -> Span<felt252> {
        rt::value::receive(value);
        own(calldata, value, false)
    }

    /// delegatecall into the proxy: its code runs in the caller's storage,
    /// so it delegatecalls the implementation there, keeping that frame's
    /// value and static flag. The implementation is the code owner's (this
    /// proxy instance's). Consumes the caller's one-shot flag as compiled
    /// contracts do (rt::call::delegate_entry).
    #[external(v0)]
    fn __evm_delegatecall(ref self: ContractState, calldata: Span<felt252>) -> Span<felt252> {
        let (value, is_static, owner) = rt::call::delegate_entry();
        let ret = starknet::syscalls::call_contract_syscall(
            owner.try_into().unwrap(), selector!("__hd_clone"), array![].span(),
        );
        let r = starknet::SyscallResultTrait::unwrap_syscall(ret);
        let imp = u256 { low: (*r[0]).try_into().unwrap(), high: (*r[1]).try_into().unwrap() };
        let mode: u8 = (*r[2]).try_into().unwrap();
        let kind: u8 = (*r[3]).try_into().unwrap();
        let recv = *r[4] == 1;
        let topic = u256 { low: (*r[5]).try_into().unwrap(), high: (*r[6]).try_into().unwrap() };
        // The suffix: r[7] is its span length, then [len, chunks...].
        run(imp, mode, kind, recv, topic, r.slice(8, r.len() - 8), calldata, value, is_static)
    }
}
