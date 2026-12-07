//! Pinned `solc` management and a small standard-JSON driver.
//!
//! hyperdrive never depends on a system `solc`: it downloads an exact release
//! from binaries.soliditylang.org, verifies its sha256 against the official
//! release list and caches it under `~/.hyperdrive/solc/`. Set
//! `HYPERDRIVE_SOLC=/path/to/solc` to override.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, anyhow, bail};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

/// The solc release hyperdrive is tested against.
pub const DEFAULT_VERSION: &str = "0.8.38";

const BINARIES: &str = "https://binaries.soliditylang.org";

/// Root of hyperdrive's per-user cache (`~/.hyperdrive`).
pub fn home() -> Result<PathBuf> {
    if let Ok(dir) = std::env::var("HYPERDRIVE_HOME") {
        return Ok(PathBuf::from(dir));
    }
    Ok(dirs::home_dir()
        .ok_or_else(|| anyhow!("cannot determine home directory"))?
        .join(".hyperdrive"))
}

fn platform() -> Result<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        // macOS release binaries are universal since 0.8.24.
        ("macos", _) => Ok("macosx-amd64"),
        ("linux", "x86_64") => Ok("linux-amd64"),
        ("windows", "x86_64") => Ok("windows-amd64"),
        (os, arch) => bail!(
            "no official solc binary for {os}/{arch}; build solc yourself and set HYPERDRIVE_SOLC"
        ),
    }
}

/// Where a given version lives once installed.
pub fn install_path(version: &str) -> Result<PathBuf> {
    Ok(home()?.join("solc").join(format!("solc-{version}")))
}

/// A solc binary we can run.
#[derive(Debug, Clone)]
pub struct Solc {
    pub path: PathBuf,
    pub version: String,
}

/// Locate solc without touching the network.
pub fn find(version: &str) -> Result<Option<Solc>> {
    if let Ok(path) = std::env::var("HYPERDRIVE_SOLC") {
        let path = PathBuf::from(path);
        let version = probe_version(&path)?;
        return Ok(Some(Solc { path, version }));
    }
    let path = install_path(version)?;
    Ok(path.exists().then(|| Solc { path, version: version.to_string() }))
}

/// Download progress: `(bytes so far, total bytes if known)`.
pub type Progress<'a> = &'a mut dyn FnMut(u64, Option<u64>);

/// Locate solc, downloading and verifying it if needed.
pub fn ensure(version: &str, progress: Progress) -> Result<Solc> {
    if let Some(solc) = find(version)? {
        return Ok(solc);
    }
    install(version, progress)
}

#[derive(Deserialize)]
struct ReleaseList {
    builds: Vec<Build>,
}

#[derive(Deserialize)]
struct Build {
    path: String,
    version: String,
    sha256: String,
}

fn get(url: &str, progress: Progress) -> Result<Vec<u8>> {
    let resp = ureq::get(url).header("User-Agent", "hyperdrive").call().with_context(|| format!("GET {url}"))?;
    let total = resp.headers().get("content-length").and_then(|v| v.to_str().ok()?.parse().ok());
    let mut reader = resp.into_body().into_reader();
    let mut body = Vec::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = reader.read(&mut buf).with_context(|| format!("downloading {url}"))?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&buf[..n]);
        progress(body.len() as u64, total);
    }
    Ok(body)
}

fn install(version: &str, progress: Progress) -> Result<Solc> {
    let platform = platform()?;
    let list: ReleaseList = serde_json::from_slice(&get(&format!("{BINARIES}/{platform}/list.json"), &mut |_, _| {})?)
        .context("parsing solc release list")?;
    let build = list
        .builds
        .iter()
        .find(|b| b.version == version)
        .ok_or_else(|| anyhow!("solc {version} is not an official release for {platform}"))?;

    let bytes = get(&format!("{BINARIES}/{platform}/{}", build.path), progress)?;
    let actual = hex::encode(Sha256::digest(&bytes));
    let expected = build.sha256.trim_start_matches("0x");
    if actual != expected {
        bail!("solc {version} checksum mismatch: expected {expected}, got {actual}");
    }

    let path = install_path(version)?;
    fs::create_dir_all(path.parent().unwrap())?;
    let tmp = path.with_extension("partial");
    {
        let mut f = fs::File::create(&tmp)?;
        f.write_all(&bytes)?;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755))?;
    }
    fs::rename(&tmp, &path)?;
    Ok(Solc { path, version: version.to_string() })
}

fn probe_version(path: &Path) -> Result<String> {
    let out = Command::new(path).arg("--version").output().with_context(|| format!("running {}", path.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    text.lines()
        .find_map(|l| l.strip_prefix("Version: "))
        .map(|v| v.split('+').next().unwrap_or(v).to_string())
        .ok_or_else(|| anyhow!("unexpected `solc --version` output"))
}

/// One compiled contract, as hyperdrive needs it.
#[derive(Debug, Clone)]
pub struct Contract {
    pub file: String,
    pub name: String,
    pub abi: Value,
    /// Yul IR as produced by the code generator (with `@src` comments).
    pub ir: String,
    /// Yul IR after the Yul optimizer.
    pub ir_optimized: String,
    /// Creation bytecode compiled via the same IR pipeline (for revm).
    pub bytecode: Vec<u8>,
    pub deployed_bytecode: Vec<u8>,
    /// Unlinked external libraries in `bytecode`: (`file:Library`, byte
    /// offsets of its 20-byte address). The placeholders read as zeros
    /// until [`Contract::link`] writes the addresses.
    pub link_refs: Vec<(String, Vec<usize>)>,
    /// The same for `deployed_bytecode`.
    pub deployed_link_refs: Vec<(String, Vec<usize>)>,
    /// `"transfer(address,uint256)" -> "a9059cbb"`.
    pub method_identifiers: BTreeMap<String, String>,
}

/// A solc diagnostic.
#[derive(Debug, Clone)]
pub struct SolcError {
    pub severity: String,
    pub message: String,
    pub formatted: String,
}

#[derive(Debug, Clone)]
pub struct Output {
    pub contracts: Vec<Contract>,
    pub errors: Vec<SolcError>,
    /// Source unit ids as used in `@src <id>:start:end` comments.
    pub source_ids: BTreeMap<u32, String>,
    /// solc could not generate EVM code ("stack too deep"; the message):
    /// the output has the Yul IR but no bytecode.
    pub evm_code_skipped: Option<String>,
}

impl Output {
    pub fn has_errors(&self) -> bool {
        self.errors.iter().any(|e| e.severity == "error")
    }
}

impl Solc {
    /// Compile in-memory sources (name, content) through the IR pipeline.
    pub fn compile(&self, sources: &[(String, String)]) -> Result<Output> {
        let srcs = sources.iter().map(|(n, c)| (n.clone(), json!({ "content": c }))).collect();
        self.run(srcs, None, None, &[])
    }

    /// `--include-path` exists from solc 0.8.8 on.
    fn has_include_path(&self) -> bool {
        let v: Vec<u32> = self.version.split('.').filter_map(|p| p.parse().ok()).collect();
        v.as_slice() >= [0, 8, 8].as_slice()
    }

    /// Compile files relative to `base` (imports resolve against `base` and
    /// `include` paths, plus remappings like `@oz/=lib/oz/`). `evm_version`
    /// is solc's `evmVersion` setting (None: solc's default).
    pub fn compile_files(
        &self,
        base: &Path,
        files: &[String],
        include: &[PathBuf],
        remappings: &[String],
        evm_version: Option<&str>,
    ) -> Result<Output> {
        let srcs = files.iter().map(|f| (f.clone(), json!({ "urls": [f] }))).collect();
        let mut args = vec!["--base-path".into(), base.display().to_string()];
        let mut remapped;
        let mut remappings = remappings;
        if self.has_include_path() {
            for inc in include {
                args.push("--include-path".into());
                args.push(inc.display().to_string());
            }
        } else {
            // solc before 0.8.8 has no --include-path: point remappings whose
            // target lives in an include directory there by absolute path.
            remapped = remappings.to_vec();
            for r in &mut remapped {
                let Some((prefix, target)) = r.split_once('=') else { continue };
                if Path::new(target).is_absolute() || base.join(target).exists() {
                    continue;
                }
                if let Some(dir) = include.iter().find(|d| d.join(target).exists()) {
                    *r = format!("{prefix}={}", dir.join(target).display());
                }
            }
            remappings = &remapped;
        }
        // Libraries are often symlinks (pnpm's node_modules, linked lib/
        // checkouts); solc checks the resolved path, so allow their targets.
        let mut allowed = vec![base.display().to_string()];
        for dir in std::iter::once(base.to_path_buf()).chain(include.iter().cloned()) {
            for sub in [dir.clone(), dir.join("lib"), dir.join("node_modules")] {
                let Ok(entries) = std::fs::read_dir(&sub) else { continue };
                for e in entries.flatten() {
                    let p = e.path();
                    if p.is_symlink() {
                        if let Ok(t) = p.canonicalize() {
                            allowed.push(t.display().to_string());
                        }
                    }
                }
            }
        }
        allowed.dedup();
        args.push("--allow-paths".into());
        args.push(allowed.join(","));
        self.run(srcs, Some(remappings), evm_version, &args)
    }

    fn run(&self, srcs: serde_json::Map<String, Value>, remappings: Option<&[String]>, evm_version: Option<&str>, args: &[String]) -> Result<Output> {
        let mut input = json!({
            "language": "Solidity",
            "sources": srcs,
            "settings": {
                "viaIR": true,
                "remappings": remappings.unwrap_or_default(),
                "optimizer": { "enabled": true, "runs": 200 },
                "outputSelection": { "*": { "*": [
                    "abi", "ir", "irOptimized",
                    "evm.bytecode.object", "evm.deployedBytecode.object",
                    "evm.bytecode.linkReferences", "evm.deployedBytecode.linkReferences",
                    "evm.methodIdentifiers"
                ] } }
            }
        });

        if let Some(v) = evm_version {
            input["settings"]["evmVersion"] = json!(v);
        }
        let out = self.standard_json(&input, args)?;
        let Some(deep) = out.errors.iter().find(|e| e.severity == "error" && is_stack_too_deep(e)).map(|e| e.message.clone()) else {
            return Ok(out);
        };
        // EVM code generation ran out of stack slots ("stack too deep"),
        // which the IR pipeline of older solc releases cannot always avoid.
        // hyperdrive compiles the Yul, not the EVM code: ask for the IR
        // without EVM code generation. Contracts then have no EVM bytecode
        // (no revm comparison, no `new` of them); `evm_code_skipped` says so.
        input["settings"]["outputSelection"] = json!({ "*": { "*": ["abi", "ir", "irOptimized", "evm.methodIdentifiers"] } });
        let mut ir = self.standard_json(&input, args)?;
        ir.evm_code_skipped = Some(deep);
        Ok(ir)
    }

    fn standard_json(&self, input: &Value, args: &[String]) -> Result<Output> {
        let mut child = Command::new(&self.path)
            .arg("--standard-json")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| format!("running {}", self.path.display()))?;
        child.stdin.take().unwrap().write_all(input.to_string().as_bytes())?;
        let out = child.wait_with_output()?;
        if !out.status.success() {
            bail!("solc failed: {}", String::from_utf8_lossy(&out.stderr));
        }
        parse_output(&serde_json::from_slice(&out.stdout).context("parsing solc output")?)
    }
}

/// solc's "stack too deep" in EVM code generation (a YulException or
/// StackTooDeepError), as opposed to an error in the source.
fn is_stack_too_deep(e: &SolcError) -> bool {
    e.message.contains("too deep") && (e.formatted.contains("YulException") || e.formatted.contains("StackTooDeep") || e.message.contains("stack"))
}

/// Bytecode hex with solc's library placeholders (`__$<34 hex>$__`, 40
/// characters standing for a 20-byte address) read as zero bytes.
fn unlinked_hex(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let mut t = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        if b[i..].starts_with(b"__") && i + 40 <= b.len() {
            t.push_str(&"0".repeat(40));
            i += 40;
        } else {
            t.push(b[i] as char);
            i += 1;
        }
    }
    hex::decode(t).unwrap_or_default()
}

/// solc's `linkReferences`: { file: { Library: [{ start, length }] } }.
fn link_refs(v: &Value) -> Vec<(String, Vec<usize>)> {
    let mut out = Vec::new();
    for (file, libs) in v.as_object().into_iter().flatten() {
        for (name, refs) in libs.as_object().into_iter().flatten() {
            let offs = refs.as_array().into_iter().flatten().filter_map(|r| r["start"].as_u64().map(|x| x as usize)).collect();
            out.push((format!("{file}:{name}"), offs));
        }
    }
    out
}

impl Contract {
    /// Unlinked libraries of the creation or the runtime code (`file:Library`).
    pub fn libraries(&self) -> Vec<String> {
        let mut v: Vec<String> = self.link_refs.iter().chain(&self.deployed_link_refs).map(|(n, _)| n.clone()).collect();
        v.sort();
        v.dedup();
        v
    }

    /// Write library addresses into the bytecode, as solc's linker does
    /// (`address` gives the address of a `file:Library`; unknown ones stay 0).
    pub fn link(&mut self, address: &dyn Fn(&str) -> Option<[u8; 20]>) {
        for (code, refs) in [(&mut self.bytecode, &self.link_refs), (&mut self.deployed_bytecode, &self.deployed_link_refs)] {
            for (lib, offs) in refs {
                let Some(a) = address(lib) else { continue };
                for &o in offs {
                    if o + 20 <= code.len() {
                        code[o..o + 20].copy_from_slice(&a);
                    }
                }
            }
        }
    }

    /// A library's code: its runtime guards state-changing functions
    /// against direct calls with the address it was deployed at.
    pub fn is_library(&self) -> bool {
        self.ir.contains("\"library_deploy_address\"")
    }
}

fn parse_output(v: &Value) -> Result<Output> {
    let errors = v["errors"]
        .as_array()
        .map(|errs| {
            errs.iter()
                .map(|e| SolcError {
                    severity: e["severity"].as_str().unwrap_or("error").to_string(),
                    message: e["message"].as_str().unwrap_or_default().to_string(),
                    formatted: e["formattedMessage"].as_str().unwrap_or_default().to_string(),
                })
                .collect()
        })
        .unwrap_or_default();

    let mut source_ids = BTreeMap::new();
    if let Some(sources) = v["sources"].as_object() {
        for (name, s) in sources {
            if let Some(id) = s["id"].as_u64() {
                source_ids.insert(id as u32, name.clone());
            }
        }
    }

    let mut contracts = Vec::new();
    if let Some(files) = v["contracts"].as_object() {
        for (file, cs) in files {
            for (name, c) in cs.as_object().into_iter().flatten() {
                let hexbytes = |p: &str| unlinked_hex(c.pointer(p).and_then(Value::as_str).unwrap_or(""));
                contracts.push(Contract {
                    file: file.clone(),
                    name: name.clone(),
                    abi: c["abi"].clone(),
                    ir: c["ir"].as_str().unwrap_or_default().to_string(),
                    ir_optimized: c["irOptimized"].as_str().unwrap_or_default().to_string(),
                    bytecode: hexbytes("/evm/bytecode/object"),
                    deployed_bytecode: hexbytes("/evm/deployedBytecode/object"),
                    link_refs: link_refs(&c["evm"]["bytecode"]["linkReferences"]),
                    deployed_link_refs: link_refs(&c["evm"]["deployedBytecode"]["linkReferences"]),
                    method_identifiers: c["evm"]["methodIdentifiers"]
                        .as_object()
                        .map(|m| m.iter().map(|(k, v)| (k.clone(), v.as_str().unwrap_or_default().to_string())).collect())
                        .unwrap_or_default(),
                });
            }
        }
    }
    Ok(Output { contracts, errors, source_ids, evm_code_skipped: None })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placeholders_read_as_zeros() {
        let code = unlinked_hex("6001__$0123456789abcdef0123456789abcdef01$__6002");
        assert_eq!(code.len(), 2 + 20 + 2);
        assert_eq!(&code[..2], &[0x60, 0x01]);
        assert!(code[2..22].iter().all(|b| *b == 0));
        assert_eq!(&code[22..], &[0x60, 0x02]);
    }

    #[test]
    fn include_path_from_0_8_8() {
        let s = |v: &str| Solc { path: PathBuf::new(), version: v.into() };
        assert!(!s("0.8.0").has_include_path());
        assert!(!s("0.8.7").has_include_path());
        assert!(s("0.8.8").has_include_path());
        assert!(s("0.8.38").has_include_path());
    }
}
