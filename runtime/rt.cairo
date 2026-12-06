//! hyperdrive runtime: the EVM dialect of Yul, implemented in Cairo.
//!
//! Every public function here implements exactly one Yul builtin. Each has a
//! spec comment stating its EVM meaning. The Lean proof (proofs/) takes
//! builtins as parameters of both semantics; their agreement with the EVM is
//! tested against revm. Compiled contracts call these and nothing else from
//! the environment.

pub mod word;
pub mod bytes;
pub mod memory;
pub mod ctx;
pub mod env;
pub mod alias;
pub mod call;
pub mod value;
pub mod create;
pub mod adapter;
pub mod precompile;
pub mod ripemd;
pub mod bn254;
pub mod pairing;
pub mod bls;
pub mod blake2f;
pub mod entry;
pub mod abi;
pub mod outline;

pub use bytes::Bytes;
pub use ctx::{Ctx, Halt};
