//! `hyperdrive.toml`: the recorded decisions that become the hypotheses of
//! the correctness theorem.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

pub const FILE: &str = "hyperdrive.toml";

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    /// Divergent findings the developer accepted, with their reason.
    #[serde(default)]
    pub acknowledge: BTreeMap<String, String>,
    /// Deployment profiles by name.
    #[serde(default)]
    pub profile: BTreeMap<String, Profile>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    /// Token that stands in for msg.value (symbol or address).
    pub native_value: Option<String>,
    /// Address of the hyperdrive alias registry on this network.
    pub alias_registry: Option<String>,
    /// Link symbols: name -> resolution.
    #[serde(default)]
    pub links: BTreeMap<String, Link>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Link {
    /// The Ethereum address being replaced (as written in the source).
    pub evm: Option<String>,
    /// Starknet address of an existing native contract.
    pub native: Option<String>,
    /// Adapter used when calling a native contract.
    pub adapter: Option<String>,
    /// Solidity file to compile with hyperdrive and deploy instead.
    pub translate: Option<String>,
}

impl Config {
    /// Find `hyperdrive.toml` in `start` or any parent directory.
    pub fn discover(start: &Path) -> Result<(Config, Option<PathBuf>)> {
        let mut dir = if start.is_dir() { Some(start) } else { start.parent() };
        while let Some(d) = dir {
            let candidate = d.join(FILE);
            if candidate.exists() {
                let text = std::fs::read_to_string(&candidate)?;
                let cfg = toml::from_str(&text).with_context(|| format!("parsing {}", candidate.display()))?;
                return Ok((cfg, Some(candidate)));
            }
            dir = d.parent();
        }
        Ok((Config::default(), None))
    }
}
