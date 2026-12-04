//! Shared front half of every command: find solc, compile, pick a contract,
//! parse its Yul.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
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
    pub path: PathBuf,
    /// Solidity source text, for diagnostics.
    pub source: String,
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

pub fn load(path: &Path, opts: &Options) -> Result<Unit> {
    let source = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let name = path.file_name().unwrap().to_string_lossy().to_string();
    let solc = solc(opts.solc)?;

    let out = solc.compile(&[(name.clone(), source.clone())])?;
    for e in &out.errors {
        if e.severity != "info" {
            eprint!("{}", e.formatted);
        }
    }
    if out.has_errors() {
        bail!("solc reported errors");
    }

    let in_file: Vec<_> = out.contracts.into_iter().filter(|c| c.file == name).collect();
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

    let yul_text = if opts.unoptimized { contract.ir.clone() } else { contract.ir_optimized.clone() };
    let yul = hd_yul::parse_object(&yul_text).map_err(|e| {
        let (l, c) = e.line_col(&yul_text);
        anyhow::anyhow!("internal: could not parse solc's Yul at {l}:{c}: {}", e.message)
    })?;

    Ok(Unit { path: path.to_path_buf(), source, contract, yul, yul_text })
}

fn names(cs: &[hd_solc::Contract]) -> String {
    cs.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ")
}
