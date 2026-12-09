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
