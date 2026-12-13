//! Yul -> Cairo lowering and Cairo project assembly.

pub mod adapter;
pub mod contract;
pub mod dataprop;
pub mod fold;
pub mod halts;
pub mod link;
pub mod lower;
pub mod memfwd;
pub mod outline;
pub mod passes;
pub mod runtime;
pub mod scratch;
pub mod slots;
pub mod split;
pub mod typed;
pub mod wf;

pub use contract::{LinkedLib, Lowered, StoredCode, lower_contract, lower_contract_split, lower_contract_typed, project_files, project_files_linked, project_files_stored};
