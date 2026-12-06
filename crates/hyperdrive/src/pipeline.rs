//! Solidity -> Yul -> check -> Cairo -> compiled, with a progress line per stage.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Result, bail};
use hd_check::Report;
use indicatif::{ProgressBar, ProgressStyle};

use crate::project::{self, Options, Unit};
use crate::ui;

pub struct Built {
    /// The main contract.
    pub unit: Unit,
    pub report: Report,
    pub lowered: hd_lower::Lowered,
    /// Every contract compiled into the Cairo project, in class order
    /// (only the main one for `build`; all deployable ones for `run`).
    pub contracts: Vec<Unit>,
    /// `out/<Contract>/`
    pub out_dir: PathBuf,
    pub corelib: PathBuf,
    /// Adapters of native links: (link name, class index after the contracts).
    pub adapters: Vec<(String, usize)>,
    /// The generated Cairo project (also written to `out/<Contract>/cairo`
    /// unless lowered for `test`).
    pub project: hd_cairo::Project,
    /// The storage slot hashing pass's verdict for the main contract.
    pub slots: hd_lower::slots::Analysis,
    /// Some compiled contract hashes storage slots with Poseidon (HD0123).
    pub any_poseidon: bool,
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

/// `out/<Contract>/split.json`: how `build` split the contract into classes.
pub fn split_path(u: &Unit) -> PathBuf {
    u.root.join("out").join(&u.contract.name).join("split.json")
}

fn split_plan(u: &Unit) -> hd_lower::split::Plan {
    std::fs::read_to_string(split_path(u)).ok().and_then(|s| hd_lower::split::Plan::from_json(&s)).unwrap_or_default()
}

/// Check one contract, printing the full report and failing if it is unclean.
fn check(unit: &Unit) -> Result<Report> {
    let report = crate::timings::time("check", || hd_check::check(&unit.yul, &unit.config));
    if !report.is_clean() {
        crate::cmd::check::render(unit, &report, false);
        bail!("environment check of {} failed; fix the source or acknowledge divergences, then build again", unit.contract.name);
    }
    Ok(report)
}

/// Run the front half: solc, environment check (refusing unclean reports),
/// lowering, and writing the Cairo project to `out/<Contract>/cairo`.
/// With `all`, every deployable contract of the file is included (for local
/// execution, where contracts call each other); otherwise only the main one.
pub fn lower(file: &Path, opts: &Options, with_harness: bool, all: bool) -> Result<Built> {
    lower_to(file, opts, with_harness, all, true, false)
}

/// [`lower`], writing `out/` only with `write` (parallel `hyperdrive test`
/// runs must not write the same files). With `trace` (diff/test on the
/// local runner), Poseidon storage slots report their preimages so EVM
/// slots can be compared (hd_lower::project_files).
pub fn lower_to(file: &Path, opts: &Options, with_harness: bool, all: bool, write: bool, trace: bool) -> Result<Built> {
    let name = file.file_name().unwrap_or_default().to_string_lossy();
    ui::step("Compiling", &format!("{name} with solc {} (via Yul)", opts.solc));
    let unit = project::load(file, opts)?;
    lower_unit(unit, with_harness, all, write, trace)
}

/// [`lower`] for a loaded unit. With `write`, the Cairo project is also
/// written to `out/<Contract>/cairo` for reading; compilation never reads
/// it back (see [`compile_for_run`]), so parallel runs do not share files.
pub fn lower_unit(unit: Unit, with_harness: bool, all: bool, write: bool, trace: bool) -> Result<Built> {

    let report = check(&unit)?;
    ui::step(
        "Checked",
        &format!(
            "{} exact ops, {} mapped, {} acknowledged",
            report.exact_ops,
            report.count(hd_check::Tier::Mapped),
            report.findings.iter().filter(|f| f.acknowledged.is_some()).count()
        ),
    );

    slot_note(&unit, &report);
    let mut contracts = vec![unit.clone()];
    let mut analyses = vec![report.slots.clone().expect("check runs the slot analysis")];
    if all {
        for c in unit.deployable.iter().filter(|c| c.name != unit.contract.name) {
            let u = unit.focus(c)?;
            let r = check(&u)?;
            analyses.push(r.slots.clone().expect("check runs the slot analysis"));
            contracts.push(u);
        }
    }

    let corelib = corelib()?;
    let abi_class = if contracts.iter().any(|u| u.config.abi.typed) { format!("{:#x}", abi_class_hash(&corelib)?) } else { "0".into() };
    let bytecode: std::collections::BTreeMap<String, Vec<u8>> =
        unit.deployable.iter().map(|c| (c.name.clone(), c.bytecode.clone())).collect();
    let lowered_all = crate::timings::time("lower", || {
        contracts
            .iter()
            .zip(&analyses)
            .map(|(u, a)| {
                let yul = hd_lower::slots::rewrite(&u.yul, a);
                let abi = u.config.abi.typed.then_some((&u.contract.abi, abi_class.as_str(), u.config.addresses.mode()));
                hd_lower::lower_contract_typed(&u.contract.name, &yul, &bytecode, &split_plan(u), a.mode, abi)
            })
            .collect::<Result<Vec<_>>>()
    })?;
    let lowered = lowered_all[0].clone();
    let mut lowered_all = lowered_all;
    let mut adapters = Vec::new();
    for (link, l) in &unit.config.links {
        let Some(iface) = &l.adapter else { continue };
        if l.native.is_none() {
            bail!("link {link}: `adapter` is for `native` links; add native = \"0x...\"");
        }
        // hyperdrive.toml is per project: only links this file uses need their interface.
        let used = report.findings.iter().any(|f| f.link.as_deref() == Some(link.as_str()));
        let Some(abi) = unit.abis.get(iface) else {
            if used {
                bail!("link {link}: no interface `{iface}` in the compiled sources");
            }
            continue;
        };
        let a = hd_lower::adapter::lower_adapter(link, iface, &adapter_functions(abi))?;
        adapters.push((link.clone(), lowered_all.len()));
        lowered_all.push(a);
    }
    let out_dir = unit.root.join("out").join(&unit.contract.name);
    let cairo_dir = out_dir.join("cairo");
    let project = hd_cairo::Project { name: "hd_out".into(), files: hd_lower::project_files(&lowered_all, with_harness, trace, unit.config.addresses.mode()) };
    if write {
        std::fs::create_dir_all(&cairo_dir)?;
        project.write(&cairo_dir)?;
    }
    let others = if contracts.len() > 1 { format!(" (+{} more contracts)", contracts.len() - 1) } else { String::new() };
    if write {
        ui::step(
            "Lowered",
            &format!(
                "{} Yul functions to {} lines of Cairo in {}{others}",
                count_functions(&unit.yul),
                lowered.source.lines().count(),
                ui::tilde(&cairo_dir.join("src").join(format!("{}.cairo", lowered.module)))
            ),
        );
    }
    let any_poseidon = analyses.iter().any(|a| a.mode == hd_lower::slots::Mode::Poseidon);
    let slots = analyses.swap_remove(0);
    Ok(Built { unit, report, lowered, contracts, out_dir, corelib, adapters, project, slots, any_poseidon })
}

/// One line on the storage slot mode, and the note (HD0124/HD0125) that
/// says which Solidity line keeps the slot hashing pass off.
fn slot_note(unit: &Unit, report: &Report) {
    let Some(a) = &report.slots else { return };
    let msg = match (a.mode, &a.blocker) {
        (hd_lower::slots::Mode::Poseidon, _) => format!("{} keccak256 slot computation(s) use Poseidon (HD0123)", a.sites.len()),
        (hd_lower::slots::Mode::Neutral, _) => return,
        (_, Some(_)) => format!("keccak256 for all {} slot computation(s)", a.slot_keccaks),
        (_, None) => format!("keccak256 for all {} slot computation(s) ([storage] slots = \"keccak\")", a.slot_keccaks),
    };
    ui::step("Storage", &msg);
    if ui::is_quiet() {
        return;
    }
    let notes: Vec<&hd_check::Finding> = report.findings.iter().filter(|f| f.code.tier == hd_check::Tier::Info).collect();
    if !notes.is_empty() {
        crate::cmd::check::diagnostic(unit, &notes);
    }
}

/// The functions of a JSON ABI, as adapter input.
fn adapter_functions(abi: &serde_json::Value) -> Vec<hd_lower::adapter::Function> {
    let tys = |v: &serde_json::Value| -> Vec<String> {
        v.as_array().map(|a| a.iter().filter_map(|p| p["type"].as_str().map(String::from)).collect()).unwrap_or_default()
    };
    abi.as_array()
        .map(|items| {
            items
                .iter()
                .filter(|i| i["type"] == "function")
                .map(|i| hd_lower::adapter::Function {
                    name: i["name"].as_str().unwrap_or_default().to_string(),
                    inputs: tys(&i["inputs"]),
                    outputs: tys(&i["outputs"]),
                })
                .collect()
        })
        .unwrap_or_default()
}

/// Compile the project for local execution (with harness), through the
/// build cache.
pub fn compile_for_run(b: &Built) -> Result<hd_cairo::Compiled> {
    let t = Instant::now();
    let spin = ui::spinner("Compiling", &format!("Cairo {} (contracts, runtime and local harness)", hd_cairo::toolchain::CAIRO_VERSION));
    let (c, src) = crate::timings::time("cairo compile (run program)", || hd_cairo::compile_project(&b.project, &b.corelib))?;
    drop(spin);
    match src {
        hd_cairo::Source::Cache => ui::step("Cached", &format!("Cairo {} program, unchanged since an earlier run", hd_cairo::toolchain::CAIRO_VERSION)),
        hd_cairo::Source::Compiled => {
            ui::step("Compiled", &format!("Cairo {} in {:.1}s", hd_cairo::toolchain::CAIRO_VERSION, t.elapsed().as_secs_f64()))
        }
    }
    Ok(c)
}

/// The runtime-only project the infrastructure classes (HdRegistry, the
/// precompile classes) are compiled from: they do not depend on the
/// contract, so their cache entries are shared by every contract.
pub fn infra_project() -> hd_cairo::Project {
    let mut files: Vec<(String, String)> = hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    // HdAbi reaches rt::ctx, which records slot preimages: a no-op here.
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(false)));
    // The shared classes do not depend on the address mode (HdAbi reads the
    // calling contract's mode from its storage: rt::alias::alias_of_stored).
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("lib.cairo".into(), "//! Generated by hyperdrive.\n\npub mod rt;\npub mod registry;\npub mod value_token;\npub mod precompiles;\npub mod slot_trace;\npub mod addr_mode;\n".into()));
    hd_cairo::Project { name: "hd_out".into(), files }
}

/// Path of the shared codec class in [`infra_project`].
pub const HD_ABI_PATH: &str = "hd_out::precompiles::HdAbi";

/// The class hash of HdAbi as this hyperdrive build compiles it (from the
/// build cache after the first time), declared with the ABI `[]` like the
/// split part classes, so the hash does not depend on the tool that
/// declares it. Embedded in every contract with typed entry points; `build`
/// writes this exact class and `deploy` declares it.
pub fn abi_class_hash(corelib: &Path) -> Result<starknet_types_core::felt::Felt> {
    // Computed once per process (parallel `test` jobs wait for the first).
    static HASH: std::sync::Mutex<Option<starknet_types_core::felt::Felt>> = std::sync::Mutex::new(None);
    let mut h = HASH.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(h) = *h {
        return Ok(h);
    }
    let art = crate::timings::time("class HdAbi (codec hash)", || hd_cairo::contract_classes(&infra_project(), corelib, &[HD_ABI_PATH.to_string()]))?;
    let hash = hd_cairo::class_hash::sierra_class_hash(&abi_class_declared(&art[0].0.sierra_json)?, "[]")?;
    *h = Some(hash);
    Ok(hash)
}

/// HdAbi's Sierra class as declared: with the ABI `[]`.
pub fn abi_class_declared(sierra_json: &str) -> Result<String> {
    let mut v: serde_json::Value = serde_json::from_str(sierra_json)?;
    v["abi"] = serde_json::json!([]);
    Ok(serde_json::to_string_pretty(&v)?)
}
