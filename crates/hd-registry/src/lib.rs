//! hyperdrive's contract registry.
//!
//! - [`sourcify`]: verified Ethereum sources, laid out as a hyperdrive project
//!   (the core of `hyperdrive verify`).
//! - [`attest`]: the on-chain attestation registry (registry/cairo) and its
//!   record layout.
//! - [`inputs`]: the hash of everything a build depends on besides hyperdrive.
//! - `hdreg` (src/main.rs and the modules below): the owner's tool over
//!   registry/catalog.toml, registry/out, registry/state and the site data.

pub mod attest;
pub mod catalog;
pub mod inputs;
pub mod site;
pub mod sourcify;
pub mod state;
