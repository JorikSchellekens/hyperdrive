//! Solidity -> Yul -> check -> Cairo -> compiled, with a progress line per stage.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Result, bail};
use hd_check::Report;
use indicatif::{ProgressBar, ProgressStyle};

use crate::project::{self, Options, Unit};
use crate::ui;

pub struct Built {
    pub unit: Unit,
    pub report: Report,
    pub lowered: hd_lower::Lowered,
    /// `out/<Contract>/`
    pub out_dir: PathBuf,
    pub corelib: PathBuf,
}

/// Ensure the Cairo corelib is available, with a progress bar on first use.
pub fn corelib() -> Result<PathBuf> {
    let mut bar: Option<ProgressBar> = None;
    let dir = hd_cairo::toolchain::ensure_corelib(&mut |done, total| {
        let b = bar.get_or_insert_with(|| {
            ui::step("Fetching", &format!("Cairo {} corelib (one-time, sha256-verified)", hd_cairo::toolchain::CAIRO_VERSION));
            let b = ProgressBar::new(total.unwrap_or(0));
            b.set_style(ProgressStyle::with_template("             [{bar:40.cyan/blue}] {bytes}/{total_bytes}").unwrap().progress_chars("=> "));
            b
        });
        b.set_position(done);
    })?;
    if let Some(b) = bar {
        b.finish_and_clear();
    }
    Ok(dir)
}

fn count_functions(o: &hd_yul::Object) -> usize {
    fn walk(b: &hd_yul::Block) -> usize {
        b.stmts
            .iter()
            .map(|s| match s {
                hd_yul::Stmt::Function(f) => 1 + walk(&f.body),
                hd_yul::Stmt::Block(b) => walk(b),
                _ => 0,
            })
            .sum()
    }
    walk(&o.code) + o.objects.iter().map(count_functions).sum::<usize>()
}

/// Run the front half: solc, environment check (refusing unclean reports),
/// lowering, and writing the Cairo project to `out/<Contract>/cairo`.
pub fn lower(file: &Path, opts: &Options, with_harness: bool) -> Result<Built> {
    let name = file.file_name().unwrap_or_default().to_string_lossy();
    ui::step("Compiling", &format!("{name} with solc {} (via Yul)", opts.solc));
    let unit = project::load(file, opts)?;

    let report = hd_check::check(&unit.yul, &unit.config);
    if !report.is_clean() {
        crate::cmd::check::render(&unit, &report, false);
        bail!("environment check failed; fix the source or acknowledge divergences, then build again");
    }
    ui::step(
        "Checked",
        &format!(
            "{} exact ops, {} mapped, {} acknowledged",
            report.exact_ops,
            report.count(hd_check::Tier::Mapped),
            report.findings.iter().filter(|f| f.acknowledged.is_some()).count()
        ),
    );

    let corelib = corelib()?;
    let lowered = hd_lower::lower_contract(&unit.contract.name, &unit.yul)?;
    let out_dir = unit.root.join("out").join(&unit.contract.name);
    let cairo_dir = out_dir.join("cairo");
    std::fs::create_dir_all(&cairo_dir)?;
    hd_cairo::Project { name: "hd_out".into(), files: hd_lower::project_files(std::slice::from_ref(&lowered), with_harness) }
        .write(&cairo_dir)?;
    ui::step(
        "Lowered",
        &format!(
            "{} Yul functions to {} lines of Cairo in {}",
            count_functions(&unit.yul),
            lowered.source.lines().count(),
            ui::tilde(&cairo_dir.join("src").join(format!("{}.cairo", lowered.module)))),
    );
    Ok(Built { unit, report, lowered, out_dir, corelib })
}

/// Compile the written project for local execution (with harness).
pub fn compile_for_run(b: &Built) -> Result<hd_cairo::Compiled> {
    let t = Instant::now();
    let c = hd_cairo::compile(&b.out_dir.join("cairo"), &b.corelib)?;
    ui::step("Compiled", &format!("Cairo {} in {:.1}s", hd_cairo::toolchain::CAIRO_VERSION, t.elapsed().as_secs_f64()));
    Ok(c)
}
