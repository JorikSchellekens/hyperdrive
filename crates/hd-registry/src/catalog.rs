//! registry/catalog.toml: the contracts the registry tracks (git-tracked,
//! edited by hand or appended to by `hdreg add`).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Catalog {
    #[serde(default, rename = "contract")]
    pub contracts: Vec<Entry>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    /// URL-safe id: `uniswap-v4-pool-manager`.
    pub slug: String,
    /// Contract name as shown (`PoolManager`).
    pub name: String,
    /// Protocol (`Uniswap v4`).
    #[serde(default)]
    pub protocol: String,
    /// dex, lending, stablecoin, restaking, infra, token, nft, ...
    #[serde(default)]
    pub kind: String,
    /// One sentence: what it does.
    #[serde(default)]
    pub description: String,
    /// EIP-155 chain id of the Ethereum contract.
    #[serde(default = "mainnet")]
    pub chain: u64,
    /// Ethereum address (of the implementation, when `proxy` is set).
    pub address: String,
    /// The proxy address users call, when `address` is an implementation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proxy: Option<String>,
    /// Shown first by the explorer; featured on-chain by `hdreg feature`.
    #[serde(default)]
    pub featured: bool,
    #[serde(default)]
    pub notes: String,
    /// Constructor arguments for `hdreg deploy`, in Solidity syntax.
    #[serde(default)]
    pub args: String,
    /// Build with this solc instead of the deployed one (solc's IR pipeline
    /// is incomplete before 0.8.13). Such a build never verifies.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub solc: Option<String>,
    /// Call shown as the gas headline (a scenario call label).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub headline: Option<String>,
    /// hyperdrive.toml acknowledgements: code -> reason.
    #[serde(default)]
    pub acknowledge: BTreeMap<String, String>,
    /// More hyperdrive.toml (links, split, storage), appended verbatim.
    #[serde(default)]
    pub config: String,
}

fn mainnet() -> u64 {
    1
}

impl Entry {
    /// The hyperdrive.toml this contract builds with: deterministic text
    /// (its hash is part of the build input hash).
    pub fn hyperdrive_toml(&self) -> String {
        let mut s = String::new();
        if !self.acknowledge.is_empty() {
            s.push_str("[acknowledge]\n");
            for (code, why) in &self.acknowledge {
                let _ = writeln!(s, "{code} = {}", toml_str(why));
            }
        }
        if !self.config.trim().is_empty() {
            if !s.is_empty() {
                s.push('\n');
            }
            s.push_str(self.config.trim());
            s.push('\n');
        }
        s
    }
}

fn toml_str(s: &str) -> String {
    toml::Value::String(s.to_string()).to_string()
}

impl Catalog {
    pub fn load(path: &Path) -> Result<Catalog> {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let c: Catalog = toml::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
        c.validate()?;
        Ok(c)
    }

    pub fn validate(&self) -> Result<()> {
        let mut seen = std::collections::BTreeSet::new();
        for e in &self.contracts {
            if e.slug.is_empty() || !e.slug.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-') {
                bail!("slug `{}`: use lowercase letters, digits and `-`", e.slug);
            }
            if !seen.insert(e.slug.as_str()) {
                bail!("slug `{}` appears twice", e.slug);
            }
            crate::sourcify::checksum(&e.address).with_context(|| format!("{}: address", e.slug))?;
            if let Some(p) = &e.proxy {
                crate::sourcify::checksum(p).with_context(|| format!("{}: proxy", e.slug))?;
            }
            if !e.config.is_empty() {
                toml::from_str::<toml::Table>(&e.config).with_context(|| format!("{}: `config` is not TOML", e.slug))?;
            }
        }
        Ok(())
    }

    pub fn get(&self, slug: &str) -> Result<&Entry> {
        self.contracts.iter().find(|e| e.slug == slug).with_context(|| format!("no contract `{slug}` in the catalog"))
    }

    /// `slug` alone, or every contract with `all`.
    pub fn select(&self, slug: Option<&str>, all: bool) -> Result<Vec<&Entry>> {
        match (slug, all) {
            (Some(s), false) => Ok(vec![self.get(s)?]),
            (None, true) => Ok(self.contracts.iter().collect()),
            _ => bail!("name one contract (a slug) or pass --all"),
        }
    }

    /// Is this (chain, address) already listed?
    pub fn find_address(&self, chain: u64, address: &str) -> Option<&Entry> {
        self.contracts.iter().find(|e| e.chain == chain && e.address.eq_ignore_ascii_case(address))
    }
}

/// An entry as a `[[contract]]` block, appended to the catalog file (so
/// comments in the file survive).
pub fn block(e: &Entry) -> String {
    let mut s = String::from("\n[[contract]]\n");
    let mut kv = |k: &str, v: &str| {
        let _ = writeln!(s, "{k} = {}", toml_str(v));
    };
    kv("slug", &e.slug);
    kv("name", &e.name);
    kv("protocol", &e.protocol);
    kv("kind", &e.kind);
    kv("description", &e.description);
    let _ = writeln!(s, "chain = {}", e.chain);
    let mut kv = |k: &str, v: &str| {
        let _ = writeln!(s, "{k} = {}", toml_str(v));
    };
    kv("address", &e.address);
    if let Some(p) = &e.proxy {
        kv("proxy", p);
    }
    let _ = writeln!(s, "featured = {}", e.featured);
    let _ = writeln!(s, "notes = {}", toml_str(&e.notes));
    if !e.args.is_empty() {
        let _ = writeln!(s, "args = {}", toml_str(&e.args));
    }
    if !e.acknowledge.is_empty() {
        s.push_str("[contract.acknowledge]\n");
        for (k, v) in &e.acknowledge {
            let _ = writeln!(s, "{k} = {}", toml_str(v));
        }
    }
    s
}

/// `PoolManager` -> `pool-manager`; `ERC20Votes` -> `erc20-votes`.
pub fn slugify(name: &str) -> String {
    let mut out = String::new();
    let chars: Vec<char> = name.chars().collect();
    for (i, c) in chars.iter().enumerate() {
        if c.is_ascii_alphanumeric() {
            let boundary = i > 0
                && c.is_ascii_uppercase()
                && (chars[i - 1].is_ascii_lowercase() || chars[i - 1].is_ascii_digit() || chars.get(i + 1).is_some_and(|n| n.is_ascii_lowercase()) && chars[i - 1].is_ascii_uppercase());
            if boundary && !out.ends_with('-') {
                out.push('-');
            }
            out.push(c.to_ascii_lowercase());
        } else if !out.is_empty() && !out.ends_with('-') {
            out.push('-');
        }
    }
    out.trim_end_matches('-').to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry() -> Entry {
        Entry {
            slug: "permit2".into(),
            name: "Permit2".into(),
            protocol: "Uniswap".into(),
            kind: "infra".into(),
            description: "Signature-based token approvals.".into(),
            chain: 1,
            address: "0x000000000022D473030F116dDEE9F6B43aC78BA3".into(),
            proxy: None,
            featured: true,
            notes: String::new(),
            args: String::new(),
            solc: None,
            headline: None,
            acknowledge: BTreeMap::from([("HD0151".into(), "deadlines in \"seconds\"".into())]),
            config: String::new(),
        }
    }

    #[test]
    fn block_roundtrips() {
        let text = block(&entry());
        let c: Catalog = toml::from_str(&text).unwrap();
        assert_eq!(c.contracts, vec![entry()]);
        c.validate().unwrap();
    }

    #[test]
    fn hyperdrive_toml_is_valid_and_stable() {
        let mut e = entry();
        e.config = "[split]\nmain = [\"permit(address)\"]".into();
        let t = e.hyperdrive_toml();
        assert_eq!(t, e.hyperdrive_toml());
        let v: toml::Table = toml::from_str(&t).unwrap();
        assert_eq!(v["acknowledge"]["HD0151"].as_str(), Some("deadlines in \"seconds\""));
        assert!(v.contains_key("split"));
        assert_eq!(Entry { acknowledge: BTreeMap::new(), ..entry() }.hyperdrive_toml(), "");
    }

    #[test]
    fn validates() {
        let mut c = Catalog { contracts: vec![entry(), entry()] };
        assert!(c.validate().is_err(), "duplicate slug");
        c.contracts[1].slug = "Bad Slug".into();
        assert!(c.validate().is_err());
        c.contracts[1].slug = "ok".into();
        c.contracts[1].address = "0x12".into();
        assert!(c.validate().is_err());
    }

    #[test]
    fn slugs() {
        assert_eq!(slugify("PoolManager"), "pool-manager");
        assert_eq!(slugify("Permit2"), "permit2");
        assert_eq!(slugify("WETH9"), "weth9");
        assert_eq!(slugify("ERC20Votes"), "erc20-votes");
        assert_eq!(slugify("Uniswap v4 PoolManager"), "uniswap-v4-pool-manager");
    }
}
