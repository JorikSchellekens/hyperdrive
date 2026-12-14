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
    /// `[[local]]`: hyperdrive's own contracts (sources in the repository,
    /// no Ethereum deployment), deployed and recorded like catalog
    /// contracts so `$<slug>` resolves to them (tUSD, its faucet, oracles).
    #[serde(default, rename = "local", skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<Local>,
    /// `[[protocol]]`: what each protocol is on Ethereum, for the site's
    /// protocol directory (one line per protocol name an entry uses).
    #[serde(default, rename = "protocol", skip_serializing_if = "Vec::is_empty")]
    pub protocols: Vec<Protocol>,
}

/// A `[[protocol]]` table.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Protocol {
    /// As the entries' `protocol` (`Uniswap v4`).
    pub name: String,
    /// One or two sentences: what it is on Ethereum.
    pub about: String,
}

/// `[contract.license]`: license facts the SPDX tags in the sources cannot
/// give, read from the project's LICENSE file (`text`). The SPDX counts
/// themselves are measured from the verified sources (site.rs `license`).
/// Nothing here is enforced on-chain; the site shows it.
#[derive(Debug, Default, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct License {
    /// URL of the license text that applies to the deployed version.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    /// Business licenses: who grants production use.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub licensor: Option<String>,
    /// The Change Date as the license states it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub change_date: Option<String>,
    /// The latest date (YYYY-MM-DD) the license converts by.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub converts_by: Option<String>,
    /// The license it converts to.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub change_license: Option<String>,
    /// How the licensor grants production use before the change date.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub grant: Option<String>,
    /// The repository's license, when the deployed file carries no SPDX tag.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repository: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

/// A `[[local]]` table: a contract whose source is in the repository.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Local {
    pub slug: String,
    /// Shown name (`hyperdrive Test USD`).
    pub name: String,
    #[serde(default)]
    pub description: String,
    /// The Solidity file, relative to the registry directory
    /// (`oracles/src/TestToken.sol`). Its project (the nearest directory
    /// with a hyperdrive.toml) gives remappings, links and acknowledgements.
    pub source: String,
    /// The contract in `source`.
    pub contract: String,
    /// solc release (default: hyperdrive's).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub solc: Option<String>,
    /// As an entry's `args`, `init` and `after`.
    #[serde(default)]
    pub args: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub init: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub after: Vec<String>,
    #[serde(default)]
    pub notes: String,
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
    /// `$deployer` stands for the deploying account (resolved by
    /// `hyperdrive deploy`).
    #[serde(default)]
    pub args: String,
    /// A call made right after the constructor, in the same transaction
    /// (`initialize(...)` for an implementation behind a proxy), in
    /// Solidity syntax; `$deployer` as in `args`.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub init: String,
    /// Transactions sent before the deployment, each `$<slug>: call(...)`
    /// to another catalog contract, by the deploying account (handing a
    /// node of the ENS registry to the ReverseRegistrar that this
    /// contract's constructor calls, for example). `$deployer` and
    /// `$<slug>` as in `args`; the slugs are deployed first. Each call
    /// must be idempotent: a later `hdreg deploy` sends it again.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub setup: Vec<String>,
    /// Transactions sent after the deployment, each `$<slug>: call(...)`
    /// (the slug may be this contract's own), by the deploying account:
    /// wiring such as handing a node to a registrar or adding a
    /// controller. Each must be idempotent; `hdreg deploy` records the
    /// ones that succeeded in the network state and sends the rest on the
    /// next run.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub after: Vec<String>,
    /// For a contract that works on-chain once an off-chain network is
    /// connected (a bridge, an oracle network): what is missing and what an
    /// operator configures. The site shows it as "Ready for integration".
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub integration: String,
    /// Why the build cannot be deployed usefully on its own (a constructor
    /// that calls contracts the registry lacks); `hdreg deploy` skips it.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub undeployable: String,
    /// Why hyperdrive does not deploy this contract although it could (a
    /// token another project issues: launching it is that project's
    /// decision); `hdreg deploy` skips it, the build and tests still run.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub not_launched: String,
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
    /// The compile survey's view of this contract (scripts/survey/survey.py
    /// reads the catalog); absent for contracts outside the survey.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub survey: Option<Survey>,
    /// `[contract.license]`: license details beyond the SPDX tags.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub license: Option<License>,
}

/// `[contract.survey]`: what scripts/survey/survey.py needs beyond the
/// catalog's own fields. Its smoke calls are the contract's scenario
/// (registry/scenarios/<slug>.scenario).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Survey {
    /// The survey's name for the contract (scripts/survey/results/<name>.json).
    pub name: String,
    /// The main contract's name in its sources.
    pub contract: String,
    /// The solc version Sourcify reports for the deployment.
    pub solc: String,
    /// Why the survey includes it.
    #[serde(default)]
    pub why: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub notes: String,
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
        let slugs = self.contracts.iter().map(|e| e.slug.as_str()).chain(self.locals.iter().map(|l| l.slug.as_str()));
        for slug in slugs {
            if slug.is_empty() || !slug.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-') {
                bail!("slug `{slug}`: use lowercase letters, digits and `-`");
            }
            if !seen.insert(slug) {
                bail!("slug `{slug}` appears twice");
            }
        }
        for e in &self.contracts {
            crate::sourcify::checksum(&e.address).with_context(|| format!("{}: address", e.slug))?;
            if let Some(p) = &e.proxy {
                crate::sourcify::checksum(p).with_context(|| format!("{}: proxy", e.slug))?;
            }
            if !e.config.is_empty() {
                toml::from_str::<toml::Table>(&e.config).with_context(|| format!("{}: `config` is not TOML", e.slug))?;
            }
            if let Some(d) = e.license.as_ref().and_then(|l| l.converts_by.as_deref()) {
                let ok = d.len() == 10 && d.bytes().enumerate().all(|(i, b)| if i == 4 || i == 7 { b == b'-' } else { b.is_ascii_digit() });
                if !ok {
                    bail!("{}: license `converts_by` `{d}`: use YYYY-MM-DD", e.slug);
                }
            }
        }
        let mut names = std::collections::BTreeSet::new();
        for p in &self.protocols {
            if !names.insert(p.name.as_str()) {
                bail!("protocol `{}` appears twice", p.name);
            }
            if !self.contracts.iter().any(|e| e.protocol == p.name) {
                bail!("protocol `{}`: no contract has this `protocol`", p.name);
            }
        }
        for l in &self.locals {
            if !l.source.ends_with(".sol") || l.source.starts_with('/') || l.source.contains("..") {
                bail!("{}: `source` is a .sol path inside the registry directory", l.slug);
            }
            if l.contract.is_empty() {
                bail!("{}: `contract` is empty", l.slug);
            }
        }
        let known = |r: &str| seen.contains(r);
        let check = |slug: &str, args: &str, init: &str, setup: &[String], after: &[String]| -> Result<()> {
            for r in references(args).into_iter().chain(references(init)) {
                if r == slug {
                    bail!("{slug}: `${r}` refers to the contract itself");
                }
                if !known(&r) {
                    bail!("{slug}: `${r}` is not a contract in the catalog (use `$deployer` or a slug)");
                }
            }
            for line in setup.iter().chain(after) {
                let (target, _) = split_call(line).with_context(|| format!("{slug}: `{line}`: expected `$<slug>: call(...)`"))?;
                for r in std::iter::once(target.to_string()).chain(references(line)) {
                    if !known(&r) {
                        bail!("{slug}: `{line}`: `${r}` is not a contract in the catalog");
                    }
                }
            }
            for line in setup {
                if references(line).iter().any(|r| r == slug) {
                    bail!("{slug}: setup `{line}` runs before the contract exists");
                }
            }
            Ok(())
        };
        for e in &self.contracts {
            check(&e.slug, &e.args, &e.init, &e.setup, &e.after)?;
        }
        for l in &self.locals {
            check(&l.slug, &l.args, &l.init, &[], &l.after)?;
        }
        Ok(())
    }

    pub fn local(&self, slug: &str) -> Option<&Local> {
        self.locals.iter().find(|l| l.slug == slug)
    }

    /// Every slug, catalog contracts then locals.
    pub fn slugs(&self) -> Vec<&str> {
        self.contracts.iter().map(|e| e.slug.as_str()).chain(self.locals.iter().map(|l| l.slug.as_str())).collect()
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
    if !e.init.is_empty() {
        let _ = writeln!(s, "init = {}", toml_str(&e.init));
    }
    if !e.undeployable.is_empty() {
        let _ = writeln!(s, "undeployable = {}", toml_str(&e.undeployable));
    }
    if !e.not_launched.is_empty() {
        let _ = writeln!(s, "not_launched = {}", toml_str(&e.not_launched));
    }
    if !e.acknowledge.is_empty() {
        s.push_str("[contract.acknowledge]\n");
        for (k, v) in &e.acknowledge {
            let _ = writeln!(s, "{k} = {}", toml_str(v));
        }
    }
    s
}

/// A `setup` or `after` line, `$<slug>: call(...)`: (slug, call).
pub fn split_call(line: &str) -> Option<(&str, &str)> {
    let (target, call) = line.split_once(':')?;
    let target = target.split_once(" as ").map_or(target, |(t, _)| t);
    let slug = target.trim().strip_prefix('$')?;
    (!slug.is_empty() && !call.trim().is_empty()).then_some((slug, call.trim()))
}

/// `$<slug> as $<other>: call(...)`: the call goes to `slug`'s deployment
/// encoded with `other`'s ABI (a router or proxy that forwards to
/// `other`'s code). None for a plain `$<slug>: call(...)`.
pub fn call_abi(line: &str) -> Option<&str> {
    let (target, _) = line.split_once(':')?;
    let (_, abi) = target.split_once(" as ")?;
    abi.trim().strip_prefix('$').filter(|s| !s.is_empty())
}

/// `$deployer` in `args` and `init`: resolved by `hyperdrive deploy`.
pub const DEPLOYER: &str = "deployer";

/// The `$<slug>` references in `args` or `init` (other catalog contracts,
/// by their deployment on the network), in order, without `$deployer`.
pub fn references(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find('$') {
        let tail = &rest[i + 1..];
        let n = tail.find(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')).unwrap_or(tail.len());
        let name = &tail[..n];
        if !name.is_empty() && name != DEPLOYER && !out.iter().any(|x| x == name) {
            out.push(name.to_string());
        }
        rest = &tail[n..];
    }
    out
}

/// `text` with each `$<slug>` in `map` replaced by its value.
pub fn substitute(text: &str, map: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find('$') {
        out.push_str(&rest[..i]);
        let tail = &rest[i + 1..];
        let n = tail.find(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')).unwrap_or(tail.len());
        match map.get(&tail[..n]) {
            Some(v) => out.push_str(v),
            None => {
                out.push('$');
                out.push_str(&tail[..n]);
            }
        }
        rest = &tail[n..];
    }
    out.push_str(rest);
    out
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
            init: String::new(),
            setup: Vec::new(),
            after: Vec::new(),
            integration: String::new(),
            undeployable: String::new(),
            not_launched: String::new(),
            solc: None,
            headline: None,
            acknowledge: BTreeMap::from([("HD0151".into(), "deadlines in \"seconds\"".into())]),
            config: String::new(),
            survey: None,
            license: None,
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
        let mut c = Catalog { contracts: vec![entry(), entry()], locals: Vec::new(), protocols: Vec::new() };
        assert!(c.validate().is_err(), "duplicate slug");
        c.contracts[1].slug = "Bad Slug".into();
        assert!(c.validate().is_err());
        c.contracts[1].slug = "ok".into();
        c.contracts[1].address = "0x12".into();
        assert!(c.validate().is_err());
    }

    #[test]
    fn license_and_protocol_tables() {
        let text = "[[contract]]\nslug = \"p\"\nname = \"P\"\nprotocol = \"Proto\"\naddress = \"0x000000000022D473030F116dDEE9F6B43aC78BA3\"\n\
                    [contract.license]\nlicensor = \"L Inc.\"\nconverts_by = \"2027-06-15\"\n\n[[protocol]]\nname = \"Proto\"\nabout = \"A thing.\"\n";
        let mut c: Catalog = toml::from_str(text).unwrap();
        c.validate().unwrap();
        assert_eq!(c.contracts[0].license.as_ref().unwrap().licensor.as_deref(), Some("L Inc."));
        assert_eq!(c.protocols[0].about, "A thing.");
        c.contracts[0].license.as_mut().unwrap().converts_by = Some("June 2027".into());
        assert!(c.validate().is_err(), "converts_by is a date");
        c.contracts[0].license = None;
        c.protocols[0].name = "Other".into();
        assert!(c.validate().is_err(), "a protocol no contract uses");
        assert!(toml::from_str::<Catalog>(&text.replace("licensor", "lisensor")).is_err(), "unknown license field");
    }

    #[test]
    fn references_and_substitution() {
        let args = "\"USDC LP\", $deployer, [$layerzero-endpoint-v2, $1inch-router], $layerzero-endpoint-v2";
        assert_eq!(references(args), vec!["layerzero-endpoint-v2", "1inch-router"]);
        let map = BTreeMap::from([("layerzero-endpoint-v2".to_string(), "0x0abc".to_string())]);
        assert_eq!(substitute(args, &map), "\"USDC LP\", $deployer, [0x0abc, $1inch-router], 0x0abc");
        assert!(references("1000, $deployer").is_empty());
    }

    #[test]
    fn calls_through_another_abi() {
        let line = "$pendle-router-v4 as $pendle-action-storage-v4: transferOwnership($gov-timelock, true, false)";
        assert_eq!(split_call(line), Some(("pendle-router-v4", "transferOwnership($gov-timelock, true, false)")));
        assert_eq!(call_abi(line), Some("pendle-action-storage-v4"));
        assert_eq!(references(line), vec!["pendle-router-v4", "pendle-action-storage-v4", "gov-timelock"]);
        assert_eq!(call_abi("$morpho-blue: setOwner($gov-timelock)"), None);
    }

    #[test]
    fn validates_references() {
        let mut c = Catalog { contracts: vec![entry()], locals: Vec::new(), protocols: Vec::new() };
        c.contracts[0].args = "$nope".into();
        assert!(c.validate().is_err(), "unknown slug");
        c.contracts[0].args = "$permit2".into();
        assert!(c.validate().is_err(), "itself");
        c.contracts[0].args = "$deployer".into();
        c.validate().unwrap();
        c.contracts[0].after = vec!["$permit2: lockdown([])".into()];
        c.validate().unwrap();
        c.contracts[0].setup = vec!["$permit2: lockdown([])".into()];
        assert!(c.validate().is_err(), "setup before the contract exists");
        c.contracts[0].setup.clear();
        c.contracts[0].after = vec!["no target".into()];
        assert!(c.validate().is_err());
        c.contracts[0].after = vec!["$tusd: mint($deployer, 1)".into()];
        assert!(c.validate().is_err(), "unknown slug");
        c.locals.push(Local {
            slug: "tusd".into(),
            name: "Test USD".into(),
            description: String::new(),
            source: "oracles/src/TestToken.sol".into(),
            contract: "TestToken".into(),
            solc: None,
            args: "\"Test USD\", \"tUSD\", 18, $deployer".into(),
            init: String::new(),
            after: Vec::new(),
            notes: String::new(),
        });
        c.validate().unwrap();
        c.contracts[0].args = "$tusd".into();
        c.validate().unwrap();
        c.locals[0].slug = "permit2".into();
        assert!(c.validate().is_err(), "a local's slug is taken");
        c.locals[0].slug = "tusd".into();
        c.locals[0].source = "../x.sol".into();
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
