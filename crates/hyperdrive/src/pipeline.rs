//! Solidity -> Yul -> check -> Cairo -> compiled, with a progress line per stage.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result, bail};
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
    /// Linked external libraries, dependencies first.
    pub libraries: Vec<Library>,
}

/// A linked external library built as its own class (no instance:
/// callers reach it by library call, see hd_lower::link). Like a contract
/// it may be split into several classes to fit the class size limit.
#[derive(Clone)]
pub struct Library {
    /// `file:Lib`, as in solc's link references.
    pub fq: String,
    pub name: String,
    pub alias: [u8; 20],
    /// The hash of its main class (the one its callers run).
    pub class_hash: starknet_types_core::felt::Felt,
    /// Its classes, main first, then its split classes.
    pub classes: Vec<LibClass>,
    /// Its main module, for the local runner's crate.
    pub lowered: hd_lower::Lowered,
}

/// One class of a library: Sierra as declared (ABI `[]`, like split part
/// classes, so the hash does not depend on the declaring tool) and CASM.
#[derive(Clone)]
pub struct LibClass {
    pub name: String,
    pub class_hash: starknet_types_core::felt::Felt,
    pub sierra_json: String,
    pub casm_json: String,
    pub casm_len: usize,
}

impl Library {
    /// Cairo identifier of its contract module.
    pub fn ident(&self) -> String {
        self.name.replace('$', "_S")
    }
}

/// Libraries built in this process, by (file:Lib, Yul, keccak forced):
/// every split round of the calling contract lowers it again.
type LibKey = (String, String, bool);
static LIBRARIES: std::sync::Mutex<Vec<(LibKey, Library)>> = std::sync::Mutex::new(Vec::new());

/// Build every library `contracts` link (transitively), dependencies
/// first, each as its own class (split like a contract when it is over the
/// class size limit) in its own crate, whose `crate::libs` table holds the
/// classes of its own dependencies. Code that shares storage by
/// delegatecall must agree on the storage slot mode (A-SLOT-MODE): when the
/// contracts and libraries disagree (a library given storage pointers
/// keeps keccak slots, HD0125), all of them keep keccak slots.
fn link_libraries(unit: &Unit, contracts: &[Unit], analyses: &mut [hd_lower::slots::Analysis]) -> Result<Vec<Library>> {
    use hd_lower::slots::Mode;
    use std::collections::{BTreeMap, BTreeSet};
    let find = |fq: &str| -> Result<hd_solc::Contract> {
        let (file, name) = fq.rsplit_once(':').unwrap_or(("", fq));
        unit.deployable
            .iter()
            .find(|c| c.name == name && c.file == file)
            .cloned()
            .with_context(|| format!("library {fq} is linked, but solc produced no code for it"))
    };
    // Every library reachable from the contracts, with its unit and mode.
    let mut todo: Vec<String> = contracts.iter().flat_map(linked).collect();
    let mut libs: BTreeMap<String, (Unit, Mode, Vec<String>)> = BTreeMap::new();
    while let Some(fq) = todo.pop() {
        if libs.contains_key(&fq) {
            continue;
        }
        let mut u = unit.focus(&find(&fq)?)?;
        // Reached only by delegatecall: no typed Starknet entry points.
        u.config.abi.typed = false;
        // A stored creation code that links a library has that library's
        // class in it: a library class cannot record it (its own hash would
        // depend on itself), and creating from it reverts there.
        u.config.create.stored.retain(|n| unit.deployable.iter().any(|c| &c.name == n && c.libraries().is_empty()));
        let mode = if u.config.storage.slots == hd_check::config::SlotsSetting::Keccak {
            hd_lower::slots::analyze_off(&u.yul).mode
        } else {
            hd_lower::slots::analyze(&u.yul).mode
        };
        let deps = linked(&u);
        todo.extend(deps.iter().cloned());
        libs.insert(fq, (u, mode, deps));
    }
    if libs.is_empty() {
        return Ok(Vec::new());
    }
    let modes: BTreeSet<u8> = analyses.iter().map(|a| a.mode).chain(libs.values().map(|l| l.1)).filter(|m| *m != Mode::Neutral).map(Mode::marker).collect();
    if modes.len() > 1 {
        ui::step("Storage", "keccak256 slots for the contract and its libraries: they share storage by delegatecall and a library is given storage slots");
        // Built alone (`deploy`), a contract that links none of these
        // libraries picks its own mode: contracts this joint build runs
        // together can then refuse each other's storage on chain.
        let alone: Vec<&str> = analyses
            .iter()
            .zip(contracts)
            .filter(|(a, u)| a.mode == Mode::Poseidon && linked(u).is_empty())
            .map(|(_, u)| u.contract.name.as_str())
            .collect();
        if contracts.len() > 1 && !alone.is_empty() {
            ui::step(
                "Storage",
                &format!(
                    "{} would get Poseidon slots when deployed alone; if it shares storage by delegatecall with the others, set `slots = \"keccak\"` under [storage] in hyperdrive.toml before `deploy`",
                    alone.join(", ")
                ),
            );
        }
        for (a, u) in analyses.iter_mut().zip(contracts) {
            *a = hd_lower::slots::analyze_off(&u.yul);
        }
        for l in libs.values_mut() {
            l.0.config.storage.slots = hd_check::config::SlotsSetting::Keccak;
        }
    }
    // Dependencies first.
    type Libs = BTreeMap<String, (Unit, hd_lower::slots::Mode, Vec<String>)>;
    fn visit(fq: &str, libs: &Libs, order: &mut Vec<String>, stack: &mut Vec<String>) -> Result<()> {
        if order.iter().any(|o| o == fq) {
            return Ok(());
        }
        if stack.iter().any(|s| s == fq) {
            bail!("linked libraries call each other in a cycle: {} -> {fq}", stack.join(" -> "));
        }
        stack.push(fq.to_string());
        for d in &libs[fq].2 {
            visit(d, libs, order, stack)?;
        }
        stack.pop();
        order.push(fq.to_string());
        Ok(())
    }
    let mut order: Vec<String> = Vec::new();
    for fq in libs.keys() {
        visit(fq, &libs, &mut order, &mut Vec::new())?;
    }
    let mut built: Vec<Library> = Vec::new();
    for fq in &order {
        let u = &libs[fq].0;
        let key = (fq.clone(), u.yul_text.clone(), u.config.storage.slots == hd_check::config::SlotsSetting::Keccak);
        let memo = LIBRARIES.lock().unwrap_or_else(|e| e.into_inner()).iter().find(|(k, _)| *k == key).map(|(_, l)| l.clone());
        let lib = match memo {
            Some(l) => l,
            None => {
                let l = build_library(fq, u)?;
                LIBRARIES.lock().unwrap_or_else(|e| e.into_inner()).push((key, l.clone()));
                l
            }
        };
        built.push(lib);
    }
    Ok(built)
}

/// The libraries `u` calls: its Yul's `linkersymbol`s that solc's link
/// references list. Unoptimized Yul also evaluates `L` in `L.f(x)` for an
/// internal library function (dead code the optimizer removes), which no
/// EVM code links; without EVM code (hd_solc `evm_code_skipped`) every
/// symbol counts.
fn linked(u: &Unit) -> Vec<String> {
    let all = hd_lower::link::symbols(&u.yul);
    if u.contract.bytecode.is_empty() && u.contract.deployed_bytecode.is_empty() {
        return all;
    }
    let refs = u.contract.libraries();
    all.into_iter().filter(|s| refs.contains(s)).collect()
}

/// Build one library like a contract (its own linked libraries included,
/// through [`lower_unit`]), split when over the class size limit; every
/// class is declared with the ABI `[]`.
fn build_library(fq: &str, u: &Unit) -> Result<Library> {
    let was = ui::is_quiet();
    ui::set_quiet(true);
    let fitted = crate::cmd::build::fit_unit(u.clone());
    ui::set_quiet(was);
    let (b, art) = fitted.with_context(|| format!("building library {fq}"))?;
    let ident = u.contract.name.replace('$', "_S");
    let declared = |name: &str, sierra: &str, casm: String, casm_len: usize| -> Result<LibClass> {
        let sierra_json = abi_class_declared(sierra)?;
        let class_hash = hd_cairo::class_hash::sierra_class_hash(&sierra_json, "[]")?;
        Ok(LibClass { name: name.to_string(), class_hash, sierra_json, casm_json: casm, casm_len })
    };
    let mut classes = vec![declared(&ident, &art.sierra_json, art.casm_json.clone(), art.casm_len)?];
    if let Some(plan) = std::fs::read_to_string(split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t))
        && plan.is_split()
    {
        for n in plan.class_names(&ident) {
            let sierra = std::fs::read_to_string(b.out_dir.join(format!("{n}.contract_class.json")))?;
            let casm = std::fs::read_to_string(b.out_dir.join(format!("{n}.compiled_contract_class.json")))?;
            let len = serde_json::from_str::<serde_json::Value>(&casm)?["bytecode"].as_array().map(Vec::len).unwrap_or(0);
            classes.push(declared(&n, &sierra, casm, len)?);
        }
    }
    let class_hash = classes[0].class_hash;
    let alias = hd_lower::link::alias_of(&class_hash.to_bytes_be());
    let sizes: Vec<String> = classes.iter().map(|c| c.casm_len.to_string()).collect();
    ui::step("Linked", &format!("library {} as class {class_hash:#x} ({} CASM felts)", u.contract.name, sizes.join(" + ")));
    Ok(Library { fq: fq.to_string(), name: u.contract.name.clone(), alias, class_hash, classes, lowered: b.lowered })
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
    let plan = std::fs::read_to_string(split_path(u)).ok().and_then(|s| hd_lower::split::Plan::from_json(&s)).unwrap_or_default();
    // The plan of another build (optimized Yul, where `test` also runs the
    // unoptimized) can outline functions this Yul does not have.
    let fits = u.yul.runtime().is_some_and(|r| hd_lower::outline::defines(r, plan.outline.iter().flatten()));
    if fits { plan } else { Default::default() }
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
        for c in unit.deployable.iter().filter(|c| c.name != unit.contract.name && !c.is_library()) {
            let u = unit.focus(c)?;
            let r = check(&u)?;
            analyses.push(r.slots.clone().expect("check runs the slot analysis"));
            contracts.push(u);
        }
    }

    let corelib = corelib()?;
    // Linked external libraries: each its own class (crate::libs).
    let libraries = link_libraries(&unit, &contracts, &mut analyses)?;
    // The table crate::libs holds: distinct, nonzero, non-precompile
    // aliases (Lean `LinkProof.checkTable`).
    let entries: Vec<(String, [u8; 20], [u8; 32])> =
        libraries.iter().map(|l| (l.fq.clone(), l.alias, l.class_hash.to_bytes_be())).collect();
    hd_lower::link::check_table(&entries).map_err(anyhow::Error::msg)?;
    let addresses: std::collections::BTreeMap<String, [u8; 20]> = libraries.iter().map(|l| (l.fq.clone(), l.alias)).collect();
    // Libraries only a `[create] stored` contract links. The contract that
    // stores the creation code embeds it and links it above; a factory that
    // reads it back does not, and must record the same linked bytes.
    let mut evm_addresses = addresses.clone();
    for name in &unit.config.create.stored {
        let Some(c) = unit.deployable.iter().find(|c| &c.name == name) else { continue };
        if c.libraries().iter().all(|l| evm_addresses.contains_key(l)) {
            continue;
        }
        let u = unit.focus(c)?;
        let mut a = vec![check(&u)?.slots.expect("check runs the slot analysis")];
        for l in link_libraries(&unit, std::slice::from_ref(&u), &mut a)? {
            evm_addresses.entry(l.fq).or_insert(l.alias);
        }
    }
    // solc's linker writes the library addresses into the EVM code too
    // (revm runs it; `new` embeds a child's creation code).
    let mut unit = unit;
    let link_code = |c: &mut hd_solc::Contract| c.link(&|n: &str| evm_addresses.get(n).copied());
    link_code(&mut unit.contract);
    unit.deployable.iter_mut().for_each(link_code);
    for u in &mut contracts {
        link_code(&mut u.contract);
        u.deployable.iter_mut().for_each(link_code);
    }
    let abi_class = if contracts.iter().any(|u| u.config.abi.typed) { format!("{:#x}", abi_class_hash(&corelib)?) } else { "0".into() };
    let bytecode: std::collections::BTreeMap<String, Vec<u8>> =
        unit.deployable.iter().map(|c| (c.name.clone(), c.bytecode.clone())).collect();
    let lowered_all = crate::timings::time("lower", || {
        contracts
            .iter()
            .zip(&analyses)
            .map(|(u, a)| {
                let yul = hd_lower::link::apply(&hd_lower::slots::rewrite(&u.yul, a), &addresses);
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
    // The local runner holds the library classes in the same crate (its
    // class hashes are Cairo's test hashes); a deployed class embeds the
    // hashes of the library classes built on their own.
    let mut table = Vec::new();
    for l in &libraries {
        let test_path = with_harness.then(|| format!("crate::{}::{}", l.lowered.module, l.ident()));
        if with_harness {
            lowered_all.push(l.lowered.clone());
        }
        table.push(hd_lower::LinkedLib { alias: l.alias, class_hash: format!("{:#x}", l.class_hash), test_path });
    }
    let stored = stored_codes(&unit, &contracts, &bytecode)?;
    let project = hd_cairo::Project {
        name: "hd_out".into(),
        files: hd_lower::project_files_stored(
            &lowered_all,
            with_harness,
            trace,
            unit.config.addresses.mode(),
            unit.config.precompiles.proved_g2,
            &table,
            &stored,
        ),
    };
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
    Ok(Built { unit, report, lowered, contracts, out_dir, corelib, adapters, project, slots, any_poseidon, libraries })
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
                    view: matches!(i["stateMutability"].as_str(), Some("view" | "pure")),
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The EVM creation codes rt::create::stored_of matches: hyperdrive.toml
/// `[create] stored`, then the children the built contracts embed (a
/// BaseSplitCodeFactory constructor stores `type(C).creationCode` in
/// code-data contracts and later creates from the bytes it reads back).
pub fn stored_codes(
    unit: &crate::project::Unit,
    contracts: &[crate::project::Unit],
    bytecode: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Vec<hd_lower::StoredCode>> {
    // A name the sources lack is left out: hyperdrive.toml is per project,
    // and a contract built from its own file (a child, a stored contract)
    // sees only what that file imports.
    let mut names: Vec<String> = unit.config.create.stored.iter().filter(|n| bytecode.contains_key(*n)).cloned().collect();
    for u in contracts {
        for k in hd_lower::contract::children(&u.yul) {
            if !names.contains(&k) {
                names.push(k);
            }
        }
    }
    names
        .into_iter()
        .map(|name| {
            let code = bytecode
                .get(&name)
                .filter(|c| !c.is_empty())
                .with_context(|| format!("{name}: no EVM creation code to store (solc produced none)"))?
                .clone();
            Ok(hd_lower::StoredCode { name, code })
        })
        .collect()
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
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push(("lib.cairo".into(), "//! Generated by hyperdrive.\n\npub mod rt;\npub mod registry;\npub mod value_token;\npub mod precompiles;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\n".into()));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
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

#[cfg(test)]
mod tests {
    /// `deploy` builds each contract alone: the factory must record the
    /// stored creation code its storer holds, linked library included.
    /// (Pendle's market links OracleLib: createNewMarket reverted on chain
    /// while the joint build of `test` passed.)
    #[test]
    fn stored_creation_code_is_the_same_in_every_build() {
        let dir = std::env::temp_dir().join(format!("hd-stored-lib-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("hyperdrive.toml"), "[create]\nstored = [\"Pool\"]\n[storage]\nslots = \"keccak\"\n").unwrap();
        let file = dir.join("S.sol");
        std::fs::write(
            &file,
            "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.20;\n\
             library Lib { function bump(mapping(uint256 => uint256) storage m, uint256 k) external { m[k] += 1; } }\n\
             contract Pool { mapping(uint256 => uint256) public m; function go(uint256 k) external { Lib.bump(m, k); } }\n\
             contract Storer { bytes public code; constructor() { code = type(Pool).creationCode; } }\n\
             contract Factory { uint256 public n; function add() external { n += 1; } }\n",
        )
        .unwrap();
        let record = |contract: &str| {
            let o = crate::project::Options { solc: hd_solc::DEFAULT_VERSION, contract: Some(contract), unoptimized: false };
            let b = super::lower_to(&file, &o, false, false, false, false).unwrap();
            let libs = b.project.files.iter().find(|(p, _)| p == "libs.cairo").unwrap().1.clone();
            libs.lines().find(|l| l.contains("selector!(\"Pool\")")).expect("Pool is recorded").to_string()
        };
        let storer = record("Storer");
        assert_eq!(storer, record("Factory"));
        assert_eq!(storer, record("Pool"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
