//! Verified Ethereum sources from Sourcify (API v2), laid out as a
//! hyperdrive project.
//!
//! `fetch` asks `GET /v2/contract/<chain>/<address>` for the compiler input
//! and match status; `layout` writes the sources at their source unit names
//! with the original remappings, so solc sees exactly the input Sourcify
//! matched against the chain.

use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

pub const API: &str = "https://sourcify.dev/server";
/// Fields `fetch` asks for (the whole response with `fields=all` also
/// carries the compiler output, megabytes for large contracts).
const FIELDS: &str = "stdJsonInput,compilation,runtimeBytecode,deployment,proxyResolution,abi";

/// How Sourcify matched the sources to the chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Match {
    /// Bytecode and metadata hash match: the sources are byte-for-byte the deployed ones.
    Full,
    /// Bytecode matches, metadata differs (comments, file names may differ).
    Partial,
}

/// What hyperdrive needs from a verified contract.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Verified {
    pub chain_id: u64,
    /// Checksummed.
    pub address: String,
    #[serde(rename = "match")]
    pub matched: Match,
    pub creation_match: Option<String>,
    pub runtime_match: Option<String>,
    pub verified_at: Option<String>,
    /// `0.8.17` (without the commit).
    pub solc: String,
    pub solc_long: String,
    /// The original compiler settings (viaIR, optimizer, evmVersion, ...).
    pub settings: Value,
    pub remappings: Vec<String>,
    /// `src/Permit2.sol`
    pub target_path: String,
    /// `Permit2`
    pub target_name: String,
    /// keccak256 of the on-chain runtime code, `0x`-hex.
    pub code_hash: String,
    pub deployer: Option<String>,
    pub creation_tx: Option<String>,
    pub block: Option<String>,
    pub is_proxy: bool,
    pub implementations: Vec<String>,
    pub abi: Value,
    /// Source unit name -> content.
    pub sources: BTreeMap<String, String>,
}

impl Verified {
    pub fn optimizer_runs(&self) -> Option<u64> {
        self.settings.pointer("/optimizer/enabled").and_then(Value::as_bool).filter(|e| *e)?;
        self.settings.pointer("/optimizer/runs").and_then(Value::as_u64)
    }
    pub fn via_ir(&self) -> bool {
        self.settings.get("viaIR").and_then(Value::as_bool).unwrap_or(false)
    }
    pub fn evm_version(&self) -> Option<&str> {
        self.settings.get("evmVersion").and_then(Value::as_str)
    }
    /// Linked external libraries (`settings.libraries`), as `file:Name`.
    pub fn libraries(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(files) = self.settings.get("libraries").and_then(Value::as_object) {
            for (f, libs) in files {
                for name in libs.as_object().into_iter().flatten().map(|(n, _)| n) {
                    out.push(format!("{f}:{name}"));
                }
            }
        }
        out
    }
    /// `src/Permit2.sol:Permit2`
    pub fn compilation_target(&self) -> String {
        format!("{}:{}", self.target_path, self.target_name)
    }
    /// sha256 of each source, by source unit name (for the build input hash).
    pub fn source_hashes(&self) -> BTreeMap<String, String> {
        self.sources.iter().map(|(k, v)| (k.clone(), hex::encode(Sha256::digest(v.as_bytes())))).collect()
    }
}

/// The Sourcify page of a contract.
pub fn source_url(chain_id: u64, address: &str) -> String {
    format!("https://repo.sourcify.dev/{chain_id}/{address}")
}

/// `0x`-prefixed, 40 hex digits; returns the EIP-55 checksummed form.
pub fn checksum(address: &str) -> Result<String> {
    let a: alloy_primitives::Address = address.trim().parse().with_context(|| format!("`{address}` is not an Ethereum address"))?;
    Ok(a.to_checksum(None))
}

/// GET the contract from Sourcify. Fails when it is not verified.
pub fn fetch(chain_id: u64, address: &str) -> Result<Verified> {
    let address = checksum(address)?;
    let base = std::env::var("HD_SOURCIFY_API").unwrap_or_else(|_| API.to_string());
    let url = format!("{base}/v2/contract/{chain_id}/{address}?fields={FIELDS}");
    // A request once stalled for minutes and ended in an I/O error: bound
    // each attempt and retry transport failures.
    let get = || -> Result<(u16, Vec<u8>)> {
        let resp = ureq::get(&url)
            .header("User-Agent", "hyperdrive")
            .config()
            .http_status_as_error(false)
            .timeout_global(Some(std::time::Duration::from_secs(60)))
            .build()
            .call()
            .with_context(|| format!("GET {url}"))?;
        let status = resp.status().as_u16();
        let body = resp.into_body().with_config().limit(256 * 1024 * 1024).read_to_vec().with_context(|| format!("reading {url}"))?;
        Ok((status, body))
    };
    let (status, body) = match get() {
        Ok(r) => r,
        Err(_) => get().or_else(|_| get())?,
    };
    if status == 404 {
        bail!("{address} on chain {chain_id} is not verified on Sourcify ({})", source_url(chain_id, &address));
    }
    if status != 200 {
        bail!("Sourcify answered {status} for {url}: {}", String::from_utf8_lossy(&body).chars().take(300).collect::<String>());
    }
    let v: Value = serde_json::from_slice(&body).context("parsing Sourcify's answer")?;
    parse(&v)
}

/// Parse a v2 `contract` response.
pub fn parse(v: &Value) -> Result<Verified> {
    let s = |p: &str| v.pointer(p).and_then(Value::as_str).map(String::from);
    let matched = match s("/match").as_deref() {
        Some("exact_match") => Match::Full,
        Some("match") => Match::Partial,
        other => bail!("Sourcify has no match for this contract (match = {other:?})"),
    };
    let chain_id = match &v["chainId"] {
        Value::String(c) => c.parse()?,
        Value::Number(n) => n.as_u64().context("chainId")?,
        _ => bail!("Sourcify answer has no chainId"),
    };
    let address = checksum(&s("/address").context("Sourcify answer has no address")?)?;
    let input = v.get("stdJsonInput").context("Sourcify answer has no stdJsonInput")?;
    if input.get("language").and_then(Value::as_str) != Some("Solidity") {
        bail!("only Solidity sources are supported (language: {:?})", input.get("language"));
    }
    let mut sources = BTreeMap::new();
    for (name, src) in input["sources"].as_object().context("stdJsonInput has no sources")? {
        let content = src["content"].as_str().with_context(|| format!("source {name} has no content"))?;
        sources.insert(name.clone(), content.to_string());
    }
    let comp = &v["compilation"];
    let solc_long = comp["compilerVersion"].as_str().context("no compilerVersion")?.trim_start_matches('v').to_string();
    let solc = solc_long.split('+').next().unwrap_or(&solc_long).to_string();
    let fqn = comp["fullyQualifiedName"].as_str().context("no fullyQualifiedName")?;
    let (target_path, target_name) = fqn.rsplit_once(':').context("fullyQualifiedName is not `file:Name`")?;
    let settings = input.get("settings").cloned().unwrap_or(Value::Null);
    let remappings = settings
        .get("remappings")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).map(normalize_remapping).collect())
        .unwrap_or_default();
    let code = s("/runtimeBytecode/onchainBytecode").context("no runtimeBytecode.onchainBytecode")?;
    let code = hex::decode(code.trim_start_matches("0x")).context("runtime bytecode is not hex")?;
    let code_hash = format!("{:#x}", alloy_primitives::keccak256(&code));
    let implementations = v
        .pointer("/proxyResolution/implementations")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(|i| i.get("address").and_then(Value::as_str).map(String::from)).collect())
        .unwrap_or_default();
    Ok(Verified {
        chain_id,
        address,
        matched,
        creation_match: s("/creationMatch"),
        runtime_match: s("/runtimeMatch"),
        verified_at: s("/verifiedAt"),
        solc,
        solc_long,
        settings,
        remappings,
        target_path: target_path.to_string(),
        target_name: target_name.to_string(),
        code_hash,
        deployer: s("/deployment/deployer"),
        creation_tx: s("/deployment/transactionHash"),
        block: s("/deployment/blockNumber"),
        is_proxy: v.pointer("/proxyResolution/isProxy").and_then(Value::as_bool).unwrap_or(false),
        implementations,
        abi: v.get("abi").cloned().unwrap_or(Value::Null),
        sources,
    })
}

/// `:ds-test/=lib/ds-test/src/` -> `ds-test/=lib/ds-test/src/` (an empty context).
fn normalize_remapping(r: &str) -> String {
    r.strip_prefix(':').unwrap_or(r).to_string()
}

/// A source unit name as a path under the project root. Leading `/` is
/// dropped (solc would read such a name from the file system root); `..`
/// is refused.
pub fn source_path(name: &str) -> Result<PathBuf> {
    let rel = name.trim_start_matches('/');
    let p = Path::new(rel);
    if rel.is_empty() || p.components().any(|c| !matches!(c, Component::Normal(_) | Component::CurDir)) {
        bail!("source name `{name}` cannot be laid out under the project root");
    }
    Ok(p.to_path_buf())
}

/// What `layout` wrote.
#[derive(Debug, Clone)]
pub struct Layout {
    pub root: PathBuf,
    /// The compilation target, relative to `root`.
    pub file: PathBuf,
    pub contract: String,
}

/// File name of the Sourcify answer kept in a laid-out project.
pub const META_FILE: &str = "sourcify.json";

/// Write the sources as a project in `dir` (created; files hyperdrive
/// writes there, out/ included, are kept): `foundry.toml` with the
/// remappings and no library directories (every source is at its source
/// unit name), `hyperdrive.toml` with `config`, and `sourcify.json`.
pub fn layout(v: &Verified, dir: &Path, config: &str) -> Result<Layout> {
    std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    for (name, content) in &v.sources {
        let p = dir.join(source_path(name)?);
        if let Some(d) = p.parent() {
            std::fs::create_dir_all(d)?;
        }
        std::fs::write(&p, content).with_context(|| format!("writing {}", p.display()))?;
    }
    let remaps: Vec<String> = v.remappings.iter().map(|r| format!("{r:?}")).collect();
    let evm = v.evm_version().map(|e| format!("evm_version = {e:?}\n")).unwrap_or_default();
    let foundry = format!(
        "# Written by hyperdrive verify from Sourcify's compiler input for {} (chain {}).\n[profile.default]\nsrc = \".\"\nlibs = []\nremappings = [{}]\n{evm}",
        v.address,
        v.chain_id,
        remaps.join(", ")
    );
    std::fs::write(dir.join("foundry.toml"), foundry)?;
    std::fs::write(dir.join("hyperdrive.toml"), config)?;
    std::fs::write(dir.join(META_FILE), serde_json::to_string_pretty(v)?)?;
    Ok(Layout { root: dir.to_path_buf(), file: source_path(&v.target_path)?, contract: v.target_name.clone() })
}

/// The Sourcify data a laid-out project was made from.
pub fn read_layout(dir: &Path) -> Result<Verified> {
    let p = dir.join(META_FILE);
    let t = std::fs::read_to_string(&p).with_context(|| format!("reading {}", p.display()))?;
    serde_json::from_str(&t).with_context(|| format!("parsing {}", p.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Value {
        serde_json::json!({
            "match": "exact_match", "creationMatch": "exact_match", "runtimeMatch": "exact_match",
            "chainId": "1", "address": "0x000000000022d473030f116ddee9f6b43ac78ba3",
            "verifiedAt": "2024-08-08T11:26:06Z",
            "compilation": { "compilerVersion": "0.8.17+commit.8df45f5f", "fullyQualifiedName": "src/A.sol:A" },
            "stdJsonInput": { "language": "Solidity",
                "sources": { "src/A.sol": { "content": "import \"lib/B.sol\"; contract A {}" }, "lib/B.sol": { "content": "contract B {}" } },
                "settings": { "viaIR": true, "optimizer": { "enabled": true, "runs": 1000000 }, "evmVersion": "london",
                              "remappings": [":solmate/=lib/solmate/", "ctx:x/=y/"], "libraries": {} } },
            "runtimeBytecode": { "onchainBytecode": "0x6000" },
            "deployment": { "deployer": "0xD32Ff78579352cA78f416120A9f68b65c410871b", "transactionHash": "0xf2", "blockNumber": "15986406" },
            "proxyResolution": { "isProxy": false, "implementations": [] },
            "abi": []
        })
    }

    #[test]
    fn parses_v2_answer() {
        let v = parse(&sample()).unwrap();
        assert_eq!(v.matched, Match::Full);
        assert_eq!(v.address, "0x000000000022D473030F116dDEE9F6B43aC78BA3");
        assert_eq!(v.solc, "0.8.17");
        assert_eq!(v.target_path, "src/A.sol");
        assert_eq!(v.target_name, "A");
        assert_eq!(v.remappings, vec!["solmate/=lib/solmate/", "ctx:x/=y/"]);
        assert_eq!(v.optimizer_runs(), Some(1_000_000));
        assert!(v.via_ir());
        assert_eq!(v.evm_version(), Some("london"));
        assert_eq!(v.code_hash, format!("{:#x}", alloy_primitives::keccak256([0x60, 0x00])));
        assert!(v.libraries().is_empty());
    }

    #[test]
    fn refuses_unmatched_and_escaping_paths() {
        let mut s = sample();
        s["match"] = Value::Null;
        assert!(parse(&s).is_err());
        assert!(source_path("../x.sol").is_err());
        assert_eq!(source_path("/abs/x.sol").unwrap(), PathBuf::from("abs/x.sol"));
        assert_eq!(source_path("@oz/a.sol").unwrap(), PathBuf::from("@oz/a.sol"));
    }

    #[test]
    fn lays_out_a_project() {
        let v = parse(&sample()).unwrap();
        let dir = std::env::temp_dir().join(format!("hd-sourcify-layout-{}", std::process::id()));
        let l = layout(&v, &dir, "").unwrap();
        assert_eq!(l.file, PathBuf::from("src/A.sol"));
        assert!(dir.join("lib/B.sol").exists());
        let f = std::fs::read_to_string(dir.join("foundry.toml")).unwrap();
        assert!(f.contains("libs = []") && f.contains("\"solmate/=lib/solmate/\"") && f.contains("evm_version = \"london\""), "{f}");
        assert_eq!(read_layout(&dir).unwrap().code_hash, v.code_hash);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod live {
    /// Needs the network: `cargo test -p hd-registry -- --ignored live`.
    #[test]
    #[ignore]
    fn live_fetch_pepe() {
        let v = super::fetch(1, "0x6982508145454Ce325dDbE47a25d4ec3d2311933").unwrap();
        assert_eq!(v.target_name, "PepeToken");
        assert_eq!(v.solc, "0.8.0");
    }
}
