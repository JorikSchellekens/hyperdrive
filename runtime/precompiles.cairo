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
