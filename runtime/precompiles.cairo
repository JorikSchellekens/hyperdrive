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
