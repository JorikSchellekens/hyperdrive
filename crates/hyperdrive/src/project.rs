//! Shared front half of every command: find the project, find solc,
//! compile, pick a contract, parse its Yul.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use hd_check::Config;
use indicatif::{ProgressBar, ProgressStyle};

use crate::ui;

/// Ensure the pinned solc is available, with a progress bar on first use.
pub fn solc(version: &str) -> Result<hd_solc::Solc> {
    let mut bar: Option<ProgressBar> = None;
    let solc = hd_solc::ensure(version, &mut |done, total| {
        let b = bar.get_or_insert_with(|| {
            ui::step("Fetching", &format!("solc {version} (one-time, sha256-verified)"));
            let b = ProgressBar::new(total.unwrap_or(0));
            b.set_style(
                ProgressStyle::with_template("             [{bar:40.cyan/blue}] {bytes}/{total_bytes} ({eta})")
                    .unwrap()
                    .progress_chars("=> "),
            );
            b
        });
        b.set_position(done);
    })?;
    if let Some(b) = bar {
        b.finish_and_clear();
    }
    Ok(solc)
}

/// A Solidity contract compiled to Yul and parsed.
#[derive(Clone)]
pub struct Unit {
    /// Project root (holds hyperdrive.toml or foundry.toml, else the file's dir).
    pub root: PathBuf,
    pub config: Config,
    pub config_path: Option<PathBuf>,
    /// solc source id -> (file name, contents), for diagnostics.
    pub sources: BTreeMap<u32, (String, String)>,
    pub contract: hd_solc::Contract,
    pub yul: hd_yul::Object,
    /// Yul text the AST was parsed from.
    pub yul_text: String,
    /// Every deployable contract in the file (including `contract`), in source order.
    pub deployable: Vec<hd_solc::Contract>,
    /// ABI of every contract and interface solc saw, by name (for adapters).
    pub abis: BTreeMap<String, serde_json::Value>,
    pub unoptimized: bool,
    /// solc could not generate EVM code for this compile ("stack too
    /// deep"; hd_solc `Output::evm_code_skipped`): the Yul is complete, but
    /// there is no EVM bytecode to compare against on revm.
    pub evm_code_skipped: Option<String>,
}

/// A contract with code (not an interface or abstract contract). Without
/// EVM code generation (hd_solc `evm_code_skipped`) only its Yul says so.
fn has_code(c: &hd_solc::Contract) -> bool {
    !c.bytecode.is_empty() || !c.ir.trim().is_empty()
}

impl Unit {
    /// The same compilation unit focused on another contract of the file.
    pub fn focus(&self, c: &hd_solc::Contract) -> Result<Unit> {
        let yul_text = if self.unoptimized { c.ir.clone() } else { c.ir_optimized.clone() };
        let yul = parse_yul(&yul_text)?;
        Ok(Unit { contract: c.clone(), yul, yul_text, ..self.clone() })
    }
}

fn parse_yul(text: &str) -> Result<hd_yul::Object> {
    hd_yul::parse_object(text).map_err(|e| {
        let (l, c) = e.line_col(text);
        anyhow::anyhow!("internal: could not parse solc's Yul at {l}:{c}: {}", e.message)
    })
}

pub struct Options<'a> {
    pub solc: &'a str,
    pub contract: Option<&'a str>,
    pub unoptimized: bool,
}

fn find_root(file: &Path) -> PathBuf {
    let start = file.parent().unwrap_or(Path::new("."));
    let mut dir = Some(start);
    while let Some(d) = dir {
        if ["hyperdrive.toml", "foundry.toml"].iter().any(|f| d.join(f).exists()) {
            return d.to_path_buf();
        }
        dir = d.parent();
    }
    start.to_path_buf()
}

pub fn load(path: &Path, opts: &Options) -> Result<Unit> {
    let path = path.canonicalize().with_context(|| format!("cannot open {}", path.display()))?;
    let root = find_root(&path);
    let (config, config_path) = Config::discover(&path)?;
    let name = path.strip_prefix(&root).unwrap_or(&path).to_string_lossy().to_string();

    let foundry = Foundry::read(&root);
    let mut include: Vec<PathBuf> = foundry.libs.iter().map(|d| root.join(d)).filter(|p| p.is_dir()).collect();
    let mut remappings = foundry.remappings(&root);
    // No forge-std of its own: hyperdrive's minimal one (`hyperdrive test`).
    if !remappings.iter().any(|r| r.starts_with("forge-std/")) && !include.iter().any(|d| d.join("forge-std").is_dir()) {
        if let Ok(dir) = crate::cmd::forge::support_dir() {
            if dir != root {
                include.push(dir);
            }
            remappings.push("forge-std/=hd-forge-std/".into());
        }
    }

    let solc = solc(opts.solc)?;
    let out = compile_once(&solc, &root, &name, &include, &remappings, foundry.evm_version.as_deref())?;
    // Errors always; warnings only for the project's own sources, not for
    // libraries under lib/ or node_modules/.
    for e in &out.errors {
        let library = e.formatted.contains("--> lib/") || e.formatted.contains("--> node_modules/");
        if e.severity == "error" || (e.severity == "warning" && !library) {
            eprint!("{}", e.formatted);
        }
    }
    if out.has_errors() {
        // The first error's own words: what the registry and the site show.
        let first = out.errors.iter().find(|e| e.severity == "error").map(|e| e.message.lines().next().unwrap_or_default().trim().to_string()).unwrap_or_default();
        if first.is_empty() {
            bail!("solc reported errors");
        }
        bail!("solc {} reported errors: {first}", opts.solc);
    }

    let in_file: Vec<_> = out.contracts.iter().filter(|c| c.file == name).cloned().collect();
    let contract = match opts.contract {
        // In the file, else a deployable contract it imports whose name no
        // other imported contract has (a vendored library's PendleRouterV4).
        Some(want) => in_file
            .iter()
            .find(|c| c.name == want)
            .or_else(|| {
                let mut m = out.contracts.iter().filter(|c| c.file != name && c.name == want && has_code(c));
                let one = m.next();
                if m.next().is_some() { None } else { one }
            })
            .cloned()
            .with_context(|| format!("no contract `{want}` in {name} or imported once by it; found in {name}: {}", names(&in_file)))?,
        // Default: the contract named after the file, else the last deployable one.
        None => {
            let stem = path.file_stem().unwrap_or_default().to_string_lossy();
            in_file
                .iter()
                .find(|c| c.name == stem && has_code(c))
                .or_else(|| in_file.iter().rev().find(|c| has_code(c) && !c.is_library()))
                .cloned()
                .with_context(|| format!("no deployable contract in {name}"))?
        }
    };

    let mut sources = BTreeMap::new();
    for (id, file) in &out.source_ids {
        let text = std::iter::once(root.clone())
            .chain(include.iter().cloned())
            .find_map(|dir| std::fs::read_to_string(dir.join(file)).ok())
            .unwrap_or_default();
        sources.insert(*id, (file.clone(), text));
    }

    let yul_text = if opts.unoptimized { contract.ir.clone() } else { contract.ir_optimized.clone() };
    let yul = parse_yul(&yul_text)?;
    // Deployable contracts of the file first, then imported ones.
    let mut deployable: Vec<hd_solc::Contract> = in_file.into_iter().filter(has_code).collect();
    // A contract is known by its name (its Cairo module, and the registry
    // registers its class under selector(name)), so an imported contract
    // whose name another deployable contract also has (two vendored
    // repositories each with their own `PendleERC20`) is left out.
    let imported: Vec<&hd_solc::Contract> = out.contracts.iter().filter(|c| c.file != name && has_code(c)).collect();
    let unique: Vec<hd_solc::Contract> = imported
        .iter()
        .filter(|c| !deployable.iter().any(|d| d.name == c.name) && imported.iter().filter(|d| d.name == c.name).count() == 1)
        .map(|c| (*c).clone())
        .collect();
    deployable.extend(unique);

    let abis = out.contracts.iter().map(|c| (c.name.clone(), c.abi.clone())).collect();
    let evm_code_skipped = out.evm_code_skipped.clone();
    Ok(Unit { root, config, config_path, sources, contract, yul, yul_text, deployable, abis, unoptimized: opts.unoptimized, evm_code_skipped })
}

/// solc's output for a file, compiled once per process: `test` loads each
/// file for optimized and unoptimized Yul, and `build` lowers it again in
/// every split round; solc's output holds both Yul flavours. Sources are
/// read when first compiled, so one command sees one version of them.
fn compile_once(
    solc: &hd_solc::Solc,
    root: &Path,
    name: &str,
    include: &[PathBuf],
    remappings: &[String],
    evm_version: Option<&str>,
) -> Result<hd_solc::Output> {
    type Memo = std::sync::Mutex<Vec<(String, std::sync::Arc<std::sync::OnceLock<Result<hd_solc::Output, String>>>)>>;
    static MEMO: Memo = std::sync::Mutex::new(Vec::new());
    let key = format!("{}\0{}\0{}\0{include:?}\0{remappings:?}\0{evm_version:?}", solc.path.display(), root.display(), name);
    let cell = {
        let mut m = MEMO.lock().unwrap_or_else(|e| e.into_inner());
        match m.iter().find(|(k, _)| *k == key) {
            Some((_, c)) => c.clone(),
            None => {
                let c = std::sync::Arc::new(std::sync::OnceLock::new());
                m.push((key, c.clone()));
                c
            }
        }
    };
    // Concurrent loads of the same file wait for one solc run.
    let out = cell.get_or_init(|| {
        crate::timings::time("solc", || solc.compile_files(root, &[name.to_string()], include, remappings, evm_version)).map_err(|e| format!("{e:#}"))
    });
    out.clone().map_err(|e| anyhow::anyhow!(e))
}

fn names(cs: &[hd_solc::Contract]) -> String {
    cs.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ")
}

/// What hyperdrive reads from a Foundry project: `foundry.toml`'s
/// `[profile.default]` (src, test, libs, remappings), `remappings.txt`, and
/// the remappings forge derives for each library under a libs directory
/// (`forge-std/=lib/forge-std/src/`).
#[derive(Debug, Clone)]
pub struct Foundry {
    pub src: String,
    pub test: String,
    pub libs: Vec<String>,
    remappings: Vec<String>,
    /// solc's `evmVersion` (`evm_version` in foundry.toml); None: solc's default.
    pub evm_version: Option<String>,
}

impl Foundry {
    pub fn read(root: &Path) -> Foundry {
        let mut f = Foundry { src: "src".into(), test: "test".into(), libs: vec!["lib".into(), "node_modules".into()], remappings: Vec::new(), evm_version: None };
        if let Some(p) = std::fs::read_to_string(root.join("foundry.toml"))
            .ok()
            .and_then(|t| t.parse::<toml::Table>().ok())
            .and_then(|t| t.get("profile")?.get("default")?.as_table().cloned())
        {
            let strs = |v: &toml::Value| -> Vec<String> {
                v.as_array().map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default()
            };
            if let Some(s) = p.get("src").and_then(|v| v.as_str()) {
                f.src = s.trim_end_matches('/').to_string();
            }
            if let Some(s) = p.get("test").and_then(|v| v.as_str()) {
                f.test = s.trim_end_matches('/').to_string();
            }
            if let Some(v) = p.get("libs") {
                f.libs = strs(v);
            }
            if let Some(v) = p.get("remappings") {
                f.remappings = strs(v);
            }
            f.evm_version = p.get("evm_version").and_then(|v| v.as_str()).map(String::from);
        }
        f.remappings.extend(
            std::fs::read_to_string(root.join("remappings.txt"))
                .map(|t| t.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).map(String::from).collect::<Vec<_>>())
                .unwrap_or_default(),
        );
        f
    }

    /// Explicit remappings first, then one per library that has a `src/`
    /// directory and no explicit remapping.
    pub fn remappings(&self, root: &Path) -> Vec<String> {
        let mut out = self.remappings.clone();
        for lib in &self.libs {
            let Ok(entries) = std::fs::read_dir(root.join(lib)) else { continue };
            let mut names: Vec<String> = entries.flatten().map(|e| e.file_name().to_string_lossy().to_string()).collect();
            names.sort();
            for name in names {
                let prefix = format!("{name}/");
                let taken = out.iter().any(|r| r.split(':').next_back().unwrap_or(r).starts_with(&prefix));
                if root.join(lib).join(&name).join("src").is_dir() && !taken {
                    out.push(format!("{prefix}={lib}/{name}/src/"));
                }
            }
        }
        out
    }
}
