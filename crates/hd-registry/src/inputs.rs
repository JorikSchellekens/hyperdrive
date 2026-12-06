//! The build input hash ("config hash" in an attestation): everything a
//! hyperdrive build of a verified contract depends on besides hyperdrive
//! itself (whose version and commit are recorded separately).
//!
//! sha256 over a canonical JSON document of: hyperdrive.toml's text, the
//! solc version, the solc settings hyperdrive compiles with, the
//! remappings, the compilation target and the sha256 of every source. Two
//! builds with equal input hashes and equal hyperdrive commits must produce
//! equal class hashes; `hyperdrive verify` checks that claim.

use std::collections::BTreeMap;

use serde::Serialize;
use sha2::{Digest, Sha256};
use starknet_types_core::felt::Felt;

/// The settings hd-solc passes to solc for every hyperdrive build
/// (crates/hd-solc `Solc::run`), plus the contract's own `evmVersion`
/// (which decides which opcodes solc may use). The original optimizer
/// runs and viaIR are recorded but not used: they change the EVM code solc
/// emits, not the Yul semantics hyperdrive lowers.
pub const HYPERDRIVE_SOLC_SETTINGS: &str = r#"{"viaIR":true,"optimizer":{"enabled":true,"runs":200}}"#;

#[derive(Debug, Clone, Serialize)]
pub struct Inputs {
    pub hyperdrive_toml: String,
    pub solc: String,
    pub solc_settings: serde_json::Value,
    pub remappings: Vec<String>,
    pub target: String,
    /// sha256 hex of each source by source unit name.
    pub sources: BTreeMap<String, String>,
}

impl Inputs {
    pub fn new(hyperdrive_toml: &str, solc: &str, evm_version: Option<&str>, remappings: &[String], target: &str, sources: BTreeMap<String, String>) -> Inputs {
        let mut solc_settings: serde_json::Value = serde_json::from_str(HYPERDRIVE_SOLC_SETTINGS).expect("valid settings JSON");
        if let Some(e) = evm_version {
            solc_settings["evmVersion"] = e.into();
        }
        Inputs {
            hyperdrive_toml: hyperdrive_toml.to_string(),
            solc: solc.to_string(),
            solc_settings,
            remappings: remappings.to_vec(),
            target: target.to_string(),
            sources,
        }
    }

    /// sha256 of the canonical JSON (keys sorted by serde_json's map, fields in declaration order).
    pub fn sha256(&self) -> [u8; 32] {
        let doc = serde_json::to_string(self).expect("serializable");
        Sha256::digest(doc.as_bytes()).into()
    }

    /// The hash as `0x`-hex (64 digits).
    pub fn hex(&self) -> String {
        format!("0x{}", hex::encode(self.sha256()))
    }

    /// The hash as a felt: its low 250 bits.
    pub fn felt(&self) -> Felt {
        felt_of(&self.sha256())
    }
}

/// A 32-byte hash as a felt: the low 250 bits.
pub fn felt_of(h: &[u8; 32]) -> Felt {
    let mut b = *h;
    b[0] &= 0x03;
    Felt::from_bytes_be(&b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_depends_on_every_input() {
        let src = |c: &str| BTreeMap::from([("a.sol".to_string(), c.to_string())]);
        let base = Inputs::new("", "0.8.26", None, &[], "a.sol:A", src("1"));
        let h = base.hex();
        assert_eq!(h, Inputs::new("", "0.8.26", None, &[], "a.sol:A", src("1")).hex(), "deterministic");
        assert_ne!(h, Inputs::new("[acknowledge]\n", "0.8.26", None, &[], "a.sol:A", src("1")).hex());
        assert_ne!(h, Inputs::new("", "0.8.27", None, &[], "a.sol:A", src("1")).hex());
        assert_ne!(h, Inputs::new("", "0.8.26", None, &["x/=y/".into()], "a.sol:A", src("1")).hex());
        assert_ne!(h, Inputs::new("", "0.8.26", None, &[], "a.sol:B", src("1")).hex());
        assert_ne!(h, Inputs::new("", "0.8.26", None, &[], "a.sol:A", src("2")).hex());
        assert_ne!(h, Inputs::new("", "0.8.26", Some("paris"), &[], "a.sol:A", src("1")).hex());
        assert!(base.felt().to_bytes_be()[0] < 4, "fits 250 bits");
    }
}
