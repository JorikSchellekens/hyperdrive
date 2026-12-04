//! hyperdrive runtime: the EVM dialect of Yul, implemented in Cairo.
//!
//! Every public function here implements exactly one Yul builtin. Each has a
//! spec comment stating its EVM meaning; the Lean development (proofs/)
//! states the same specs formally. Compiled contracts call these and nothing
//! else from the environment.

pub mod word;
pub mod bytes;
pub mod memory;
pub mod ctx;
pub mod env;
pub mod alias;
pub mod call;
pub mod entry;

pub use bytes::Bytes;
pub use ctx::{Ctx, Halt};
