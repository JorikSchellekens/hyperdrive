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
    let out = solc.compile_files(&root, &[name.clone()], &include, &remappings)?;
    for e in &out.errors {
        if e.severity != "info" {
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
        // Default: the last deployable contract, which is usually the main one.
        None => in_file
            .iter()
            .rev()
            .find(|c| !c.bytecode.is_empty())
            .cloned()
            .with_context(|| format!("no deployable contract in {name}"))?,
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
    let yul = hd_yul::parse_object(&yul_text).map_err(|e| {
        let (l, c) = e.line_col(&yul_text);
        anyhow::anyhow!("internal: could not parse solc's Yul at {l}:{c}: {}", e.message)
    })?;

    Ok(Unit { root, config, config_path, sources, contract, yul, yul_text })
}

fn names(cs: &[hd_solc::Contract]) -> String {
    cs.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ")
}
