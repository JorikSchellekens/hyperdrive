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

    let include: Vec<PathBuf> = ["lib", "node_modules"].iter().map(|d| root.join(d)).filter(|p| p.is_dir()).collect();
    let remappings: Vec<String> = std::fs::read_to_string(root.join("remappings.txt"))
        .map(|t| t.lines().map(str::trim).filter(|l| !l.is_empty()).map(String::from).collect())
        .unwrap_or_default();

    let solc = solc(opts.solc)?;
    let out = compile_once(&solc, &root, &name, &include, &remappings)?;
    // Errors always; warnings only for the project's own sources, not for
    // libraries under lib/ or node_modules/.
    for e in &out.errors {
        let library = e.formatted.contains("--> lib/") || e.formatted.contains("--> node_modules/");
        if e.severity == "error" || (e.severity == "warning" && !library) {
            eprint!("{}", e.formatted);
        }
    }
    if out.has_errors() {
        bail!("solc reported errors");
    }

    let in_file: Vec<_> = out.contracts.iter().filter(|c| c.file == name).cloned().collect();
    let contract = match opts.contract {
        Some(want) => in_file
            .iter()
            .find(|c| c.name == want)
            .cloned()
            .with_context(|| format!("no contract `{want}` in {name}; found: {}", names(&in_file)))?,
        // Default: the contract named after the file, else the last deployable one.
        None => {
            let stem = path.file_stem().unwrap_or_default().to_string_lossy();
            in_file
                .iter()
                .find(|c| c.name == stem && !c.bytecode.is_empty())
                .or_else(|| in_file.iter().rev().find(|c| !c.bytecode.is_empty()))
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
    let mut deployable: Vec<hd_solc::Contract> = in_file.into_iter().filter(|c| !c.bytecode.is_empty()).collect();
    deployable.extend(out.contracts.iter().filter(|c| c.file != name && !c.bytecode.is_empty()).cloned());

    let abis = out.contracts.iter().map(|c| (c.name.clone(), c.abi.clone())).collect();
    Ok(Unit { root, config, config_path, sources, contract, yul, yul_text, deployable, abis, unoptimized: opts.unoptimized })
}

/// solc's output for a file, compiled once per process: `test` loads each
/// file for optimized and unoptimized Yul, and `build` lowers it again in
/// every split round; solc's output holds both Yul flavours. Sources are
/// read when first compiled, so one command sees one version of them.
fn compile_once(solc: &hd_solc::Solc, root: &Path, name: &str, include: &[PathBuf], remappings: &[String]) -> Result<hd_solc::Output> {
    type Memo = std::sync::Mutex<Vec<(String, std::sync::Arc<std::sync::OnceLock<Result<hd_solc::Output, String>>>)>>;
    static MEMO: Memo = std::sync::Mutex::new(Vec::new());
    let key = format!("{}\0{}\0{}\0{include:?}\0{remappings:?}", solc.path.display(), root.display(), name);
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
        crate::timings::time("solc", || solc.compile_files(root, &[name.to_string()], include, remappings)).map_err(|e| format!("{e:#}"))
    });
    out.clone().map_err(|e| anyhow::anyhow!(e))
}

fn names(cs: &[hd_solc::Contract]) -> String {
    cs.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ")
}
