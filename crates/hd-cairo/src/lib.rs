//! In-process Cairo: compile generated Cairo projects with the embedded
//! compiler and execute Starknet contracts on the Cairo VM.

pub mod class_hash;
pub mod compile;
pub mod run;
pub mod toolchain;

pub use compile::{Compiled, ContractArtifacts, Project, compile, contract_class};
pub use run::{CallResult, Chain, Event, Outcome, Usage, selector};
