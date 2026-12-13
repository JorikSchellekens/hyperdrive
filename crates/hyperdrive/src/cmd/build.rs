//! `hyperdrive build`: Solidity -> deployable Starknet contract class.

use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;

use anyhow::Result;
use hd_check::Tier;

use crate::pipeline;
use crate::project::Options;
use crate::ui;

pub fn run(file: &Path, opts: &Options) -> Result<()> {
    build(file, opts).map(|_| ())
}

/// `hyperdrive build`, returning the compiled contract (for `deploy`).
pub fn build(file: &Path, opts: &Options) -> Result<pipeline::Built> {
    let t = Instant::now();
    // The infrastructure classes do not depend on the contract: compile
    // (or fetch) them on another thread while the contract compiles.
    let corelib = pipeline::corelib()?;
    let infra_paths: Vec<String> = std::iter::once("hd_out::registry::HdRegistry".to_string())
        .chain(hd_lower::runtime::PRECOMPILE_CLASSES.iter().map(|(ident, _, _)| format!("hd_out::precompiles::{ident}")))
        .collect();
    let (fitted, infra) = std::thread::scope(|s| {
        let infra = std::thread::Builder::new()
            .name("infra".into())
            .stack_size(crate::STACK)
            .spawn_scoped(s, || classes(&pipeline::infra_project(), &corelib, &infra_paths));
        let fitted = build_fitting(file, opts);
        let infra = match infra {
            Ok(h) => h.join().unwrap_or_else(|_| Err(anyhow::anyhow!("compiling the infrastructure classes panicked"))),
            Err(e) => Err(e.into()),
        };
        (fitted, infra)
    });
    let (b, art) = fitted?;
    let infra = infra?;
    ui::step(
        "Compiled",
        &format!("Sierra ({} felts) and CASM ({} words) with Cairo {}", art.sierra_len, art.casm_len, hd_cairo::toolchain::CAIRO_VERSION),
    );

    let name = &b.unit.contract.name;
    let sierra = b.out_dir.join(format!("{name}.contract_class.json"));
    let casm = b.out_dir.join(format!("{name}.compiled_contract_class.json"));
    // The constructor reads its calldata itself (rt::abi::ctor_data): declare its typed form.
    std::fs::write(&sierra, hd_lower::typed::patch_abi(&art.sierra_json, &b.lowered.ctor_abi)?)?;
    std::fs::write(&casm, &art.casm_json)?;
    // The alias registry class, deployed once per network.
    let reg = &infra[0];
    let reg_path = b.out_dir.join("HdRegistry.contract_class.json");
    std::fs::write(&reg_path, &reg.sierra_json)?;
    std::fs::write(b.out_dir.join("HdRegistry.compiled_contract_class.json"), &reg.casm_json)?;
    // The precompile classes, declared once per network and registered with
    // the registry as `declare(name, class_hash)`.
    let mut pre_paths = Vec::new();
    for ((ident, _, _), pre) in hd_lower::runtime::PRECOMPILE_CLASSES.iter().zip(&infra[1..]) {
        let path = b.out_dir.join(format!("{ident}.contract_class.json"));
        if format!("hd_out::precompiles::{ident}") == pipeline::HD_ABI_PATH {
            // The contract embeds HdAbi's class hash: declare exactly that class.
            let sierra = pipeline::abi_class_declared(&pre.sierra_json)?;
            let h = hd_cairo::class_hash::sierra_class_hash(&sierra, "[]")?;
            anyhow::ensure!(h == pipeline::abi_class_hash(&corelib)?, "HdAbi compiled to a different class than the one embedded in {name}");
            std::fs::write(&path, sierra)?;
        } else {
            std::fs::write(&path, &pre.sierra_json)?;
        }
        std::fs::write(b.out_dir.join(format!("{ident}.compiled_contract_class.json")), &pre.casm_json)?;
        pre_paths.push(path);
    }
    // Adapter classes of native links (declared, never deployed).
    let adapter_paths: Vec<String> = b
        .adapters
        .iter()
        .map(|(link, _)| format!("hd_out::adapter_{}::{}", link.to_lowercase(), hd_lower::adapter::ident(link)))
        .collect();
    let adapter_arts = if adapter_paths.is_empty() { Vec::new() } else { classes(&b.project, &b.corelib, &adapter_paths)? };
    for ((link, _), art) in b.adapters.iter().zip(&adapter_arts) {
        let ident = hd_lower::adapter::ident(link);
        std::fs::write(b.out_dir.join(format!("{ident}.contract_class.json")), &art.sierra_json)?;
        std::fs::write(b.out_dir.join(format!("{ident}.compiled_contract_class.json")), &art.casm_json)?;
        ui::row("adapter", link, &ui::tilde(&b.out_dir.join(format!("{ident}.contract_class.json"))));
    }
    // Linked library classes (declared, never deployed): their class
    // hashes are embedded in the classes that call them.
    for l in &b.libraries {
        for c in &l.classes {
            // Built and split with the library's own [split] settings: check the limits themselves.
            let m = measure(&c.sierra_json, &c.casm_json, Some("[]"), &Default::default())?;
            anyhow::ensure!(m.size <= LIMIT, "library class {} is over Starknet's declare limits: {}", c.name, m.over);
            std::fs::write(b.out_dir.join(format!("{}.contract_class.json", c.name)), &c.sierra_json)?;
            std::fs::write(b.out_dir.join(format!("{}.compiled_contract_class.json", c.name)), &c.casm_json)?;
            ui::row("library", &c.name, &format!("{:#x} ({} CASM felts)", c.class_hash, c.casm_len));
        }
    }
    let assumptions = b.out_dir.join("ASSUMPTIONS.md");
    std::fs::write(&assumptions, assumptions_md(&b))?;

    ui::step("Finished", &format!("{name} in {:.1}s", t.elapsed().as_secs_f64()));
    ui::blank();
    ui::row("class", "sierra", &ui::tilde(&sierra));
    ui::row("", "casm", &ui::tilde(&casm));
    ui::row("", "registry", &ui::tilde(&reg_path));
    for p in &pre_paths {
        ui::row("", "precompiles", &ui::tilde(p));
    }
    if let Some(plan) = std::fs::read_to_string(pipeline::split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t))
        && plan.is_split()
    {
        let ident = name.replace('$', "_S");
        let parts = plan.class_names(&ident);
        for (p, h) in parts.iter().zip(&plan.hashes) {
            ui::row("", "part", &format!("{} ({h})", ui::tilde(&b.out_dir.join(format!("{p}.contract_class.json")))));
        }
        ui::hint(&format!("declare the {} part classes before deploying {name}; their class hashes above are embedded in it", parts.len()));
    }
    ui::row("cairo", "source", &ui::tilde(&b.out_dir.join("cairo")));
    ui::row("proof", "hypotheses", &ui::tilde(&assumptions));
    ui::blank();
    ui::hint(&format!(
        "once per network (`hyperdrive deploy` does this): deploy HdRegistry, then declare each precompile class and, as the registry admin, call declare(name, <class hash>) for it: {}",
        hd_lower::runtime::PRECOMPILE_CLASSES
            .iter()
            .map(|(ident, name, addrs)| format!("{ident} as '{name}' ({addrs})"))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    if b.unit.config.abi.typed {
        let shown: Vec<&str> = b.lowered.entries.iter().take(6).map(|(n, _)| n.as_str()).collect();
        let more = b.lowered.entries.len().saturating_sub(shown.len());
        ui::row(
            "abi",
            "typed",
            &format!("{} entry points: {}{}", b.lowered.entries.len(), shown.join(", "), if more > 0 { format!(", +{more} more") } else { String::new() }),
        );
        for (sig, why) in &b.lowered.skipped {
            ui::hint(&format!("{sig} has no typed entry point ({why}); call it through __evm_call"));
        }
        ui::hint("constructor calldata: [registry_address, typed arguments...] as in the class ABI");
    } else {
        ui::hint("constructor calldata: [registry_address, n, len, 16-byte chunks of the ABI-encoded args..., 0] (n = 1 + chunks)");
    }
    ui::hint(&format!("deploy it: hyperdrive deploy {} --network <name or rpc url> --account <name> --args \"...\"", file.display()));
    for (name, l) in &b.unit.config.links {
        if !b.report.findings.iter().any(|f| f.link.as_deref() == Some(name)) {
            continue;
        }
        match (&l.translate, &l.native) {
            (Some(c), _) => ui::hint(&format!(
                "link {name}: as the registry admin call pin(<deployer>, {}), then deploy {c} from <deployer>",
                l.evm
            )),
            (None, Some(n)) if l.adapter.is_some() => ui::hint(&format!(
                "link {name}: `hyperdrive deploy` (as the registry admin) calls link({}, {n}), declares {} and calls set_adapter({}, <its class hash>)",
                l.evm,
                hd_lower::adapter::ident(name),
                l.evm
            )),
            (None, Some(n)) => ui::hint(&format!("link {name}: as the registry admin call link({}, {n})", l.evm)),
            (None, None) => ui::hint(&format!("link {name}: set `translate` or `native` in hyperdrive.toml")),
        }
    }
    if b.report.findings.iter().any(|f| f.code.code == "HD0163") {
        ui::hint(&format!(
            "`new Child(...)`: build each child with `hyperdrive build {} -c Child`, declare its class, then as the registry admin call declare(selector(\"Child\"), <class hash>)",
            file.display()
        ));
    }
    ui::hint(&format!("try it locally: hyperdrive run {} \"<function>(<args>)\"", file.display()));
    Ok(b)
}

/// The environment assumptions this build relies on: the hypotheses of the
/// correctness statement in SPEC.md section 5.
/// Functions most calls go to, kept in the main class when splitting.
const HOT: &[&str] = &[
    "transfer(address,uint256)",
    "transferFrom(address,address,uint256)",
    "approve(address,uint256)",
    "balanceOf(address)",
    "allowance(address,address)",
    "totalSupply()",
    "ownerOf(uint256)",
    "safeTransferFrom(address,address,uint256)",
    "safeTransferFrom(address,address,uint256,bytes)",
    "safeTransferFrom(address,address,uint256,uint256,bytes)",
    "balanceOf(address,uint256)",
    "deposit(uint256,address)",
    "withdraw(uint256,address,address)",
    "swap(uint256)",
];

/// CASM felts of a class Starknet will still declare. The splitter sizes
/// classes in CASM felts; a class whose Sierra or serialized size is the
/// fuller limit counts as its `Measured::size` instead.
const LIMIT: usize = hd_cairo::declare_limits::CASM_FELTS.max;

/// A class measured against every declare-time limit (hd_cairo::declare_limits).
#[derive(Clone, Debug)]
struct Measured {
    /// Its size in CASM felts, scaled up when another declare limit is
    /// fuller (Sizes::equivalent_casm): at most [`LIMIT`] exactly when the
    /// class is under every cap. Equal to the CASM felts for every class
    /// whose CASM size binds, so those split as before.
    size: usize,
    /// The limits it is over, "" when none.
    over: String,
}

/// How full a class of `unit` may be: the declare limits less
/// hd_cairo::declare_limits::MARGIN, and `[split] max_class_bytes`.
fn budget(unit: &crate::project::Unit) -> hd_cairo::declare_limits::Budget {
    hd_cairo::declare_limits::Budget { max_class_bytes: unit.config.split.max_class_bytes, ..Default::default() }
}

/// Measure a class declared with `abi` (`None`: the ABI in its Sierra file).
fn measure(sierra_json: &str, casm_json: &str, abi: Option<&str>, budget: &hd_cairo::declare_limits::Budget) -> Result<Measured> {
    let s = hd_cairo::declare_limits::measure_class(sierra_json, casm_json, abi)?;
    Ok(Measured { size: s.equivalent_casm(budget), over: s.describe_over(budget) })
}

/// Measure the main class: it is declared with the constructor's typed ABI.
fn measure_main(b: &pipeline::Built, a: &hd_cairo::compile::ContractArtifacts) -> Result<Measured> {
    let sierra = hd_lower::typed::patch_abi(&a.sierra_json, &b.lowered.ctor_abi)?;
    measure(&sierra, &a.casm_json, None, &budget(&b.unit))
}

/// Build the main class; if it is over Starknet's class size limit, split
/// it by selector (hd_lower::split) until every class fits, writing the
/// part classes and `split.json`. Returns the main class.
fn build_fitting(file: &Path, opts: &Options) -> Result<(pipeline::Built, hd_cairo::compile::ContractArtifacts)> {
    let fname = file.file_name().unwrap_or_default().to_string_lossy();
    ui::step("Compiling", &format!("{fname} with solc {} (via Yul)", opts.solc));
    // solc runs once; every split round lowers the same unit again.
    let unit = crate::project::load(file, opts)?;
    fit_unit(unit)
}

/// [`build_fitting`] for a loaded unit (a contract, or a linked library:
/// pipeline::link_libraries).
pub(crate) fn fit_unit(unit: crate::project::Unit) -> Result<(pipeline::Built, hd_cairo::compile::ContractArtifacts)> {
    use hd_lower::split::{self, Plan};
    // Start unsplit: a plan from an earlier build may no longer be needed.
    let plan_file = pipeline::split_path(&unit);
    let _ = std::fs::remove_file(&plan_file);
    let lower_quiet = |unit: &crate::project::Unit| {
        let was = ui::is_quiet();
        ui::set_quiet(true);
        let b = pipeline::lower_unit(unit.clone(), false, false, true, false);
        ui::set_quiet(was);
        b
    };
    let b = pipeline::lower_unit(unit.clone(), false, false, true, false)?;
    let path = |b: &pipeline::Built, ident: &str| format!("hd_out::{}::{ident}", b.lowered.module);
    let ident = b.lowered.name.replace('$', "_S");
    remove_stale_parts(&b.out_dir, &ident);
    let art = class1(&b.project, &b.corelib, &path(&b, &ident))?;
    let whole = measure_main(&b, &art)?;
    let whole_size = whole.size;
    if whole_size <= LIMIT {
        return Ok((b, art));
    }
    // Measuring only: keep the class whole to see its unsplit size.
    if std::env::var_os("HD_NO_SPLIT").is_some() {
        ui::hint(&format!("{ident} is {} CASM felts unsplit (HD_NO_SPLIT), over {}", art.casm_len, whole.over));
        return Ok((b, art));
    }
    // Starknet would refuse to declare an oversized class: never succeed with one.
    let Some(sh) = b.unit.yul.runtime().and_then(split::shared) else {
        anyhow::bail!(
            "{ident} is over Starknet's declare limits ({}), and its runtime object has no selector dispatcher (`switch` on `shr(224, calldataload(0))`) to split it by",
            whole.over
        );
    };
    // The typed entry points stay in the main class whatever the split:
    // measure them as the difference to the class without them, and take
    // felts per unit of Yul weight from that class.
    let (code_len, typed_len) = if b.unit.config.abi.typed {
        let mut raw = unit.clone();
        raw.config.abi.typed = false;
        let rb = lower_quiet(&raw)?;
        let ra = class1(&rb.project, &rb.corelib, &path(&rb, &ident))?;
        let raw_size = measure_main(&rb, &ra)?.size;
        (raw_size, whole_size.saturating_sub(raw_size))
    } else {
        (whole_size, 0)
    };
    // Felts per unit of Yul weight, from the unsplit class; aim below the limit.
    let per = code_len as f64 / sh.total().max(1) as f64;
    let mut capacity = (0.85 * LIMIT as f64 / per) as usize;
    let main_extra = (typed_len as f64 / per).ceil() as usize;
    // Kept in the main class first: [split] main, then common token entry points.
    let mut sigs = b.unit.config.split.main.clone();
    sigs.extend(HOT.iter().map(|s| s.to_string()));
    let prefer: Vec<alloy_primitives::U256> = sigs
        .iter()
        .map(|s| alloy_primitives::U256::from_be_slice(&alloy_primitives::keccak256(s.as_bytes())[..4]))
        .collect();
    // The main class and the parts have separate capacities, each tightened
    // only when its own class came out too large; the rounds stop when the
    // plan no longer changes (compiling it again would give the same sizes).
    let mut main_capacity = capacity;
    let mut last: Option<(Vec<Vec<alloy_primitives::U256>>, Vec<Vec<String>>, Vec<(String, usize, String)>)> = None;
    // Outlining (hd_lower::outline) for external functions too large for a
    // class alone: per selector, the functions outlined and the fraction of
    // the limit aimed at.
    let runtime = b.unit.yul.runtime().expect("checked above").clone();
    let mut outlined: std::collections::BTreeMap<alloy_primitives::U256, (Vec<Vec<String>>, f64, usize)> = Default::default();
    for round in 1..=8 {
        let Some(parts) = split::assign_shared(&sh, main_extra, main_capacity, capacity, &prefer) else {
            anyhow::bail!("{ident} cannot be split under Starknet's declare limits (unsplit: {}): one external function alone is too large", whole.over);
        };
        // The functions outlined for every selector, packed together (the
        // choices for different selectors overlap).
        let fns: std::collections::BTreeSet<String> = outlined.values().flat_map(|v| v.0.iter().flatten().cloned()).collect();
        let target = outlined.values().map(|v| v.2).min().unwrap_or(0);
        let outline = if fns.is_empty() { Vec::new() } else { hd_lower::outline::pack(&runtime, &fns, target) };
        if let Some((prev, prev_outline, sizes)) = &last
            && *prev == parts
            && *prev_outline == outline
        {
            anyhow::bail!("{}", too_large(&ident, &b.unit.contract.abi, prev, sizes));
        }
        let plan = Plan { ctor: true, parts, outline, ..Plan::default() };
        ui::step("Splitting", &format!("round {round}: compiling {} part classes", plan.class_names(&ident).len()));
        let r = compile_plan(&unit, &plan, &ident, &lower_quiet)?;
        let sizes = r.sizes();
        let list = r.list();
        if sizes.iter().all(|(_, c)| *c <= LIMIT) {
            ui::step("Split", &format!("into {} classes by selector to fit Starknet's declare limits: {list}", sizes.len()));
            let r = compact(&unit, r, &ident, &lower_quiet)?;
            return Ok((r.built, r.main));
        }
        ui::step("Split", &format!("round {round}: {list} (over a declare limit; packing tighter)"));
        // sizes: main, constructor, parts, outline classes.
        let n = plan.parts.len();
        if sizes[0].1 > LIMIT {
            main_capacity = main_capacity * 3 / 4;
        }
        if sizes[2..2 + n].iter().zip(&plan.parts).any(|((_, c), p)| *c > LIMIT && p.len() > 1) {
            capacity = capacity * 3 / 4;
        }
        // An outline class too large: aim every outlined function lower.
        if sizes[2 + n..].iter().any(|(_, c)| *c > LIMIT) {
            for v in outlined.values_mut() {
                v.1 *= 0.8;
            }
        }
        // One external function alone too large for its class: outline
        // the functions it calls until the estimate fits.
        for ((_, c), p) in sizes[2..2 + n].iter().zip(&plan.parts) {
            if let [sel] = p.as_slice()
                && *c > LIMIT
            {
                let e = outlined.entry(*sel).or_insert((Vec::new(), 0.85 / 0.8, 0));
                e.1 *= 0.8;
                let load = sh.load(&[*sel]);
                let target = (load as f64 * e.1 * LIMIT as f64 / *c as f64) as usize;
                if let Some(o) = hd_lower::outline::choose(&runtime, *sel, load, target) {
                    e.0 = o;
                    e.2 = target;
                }
            }
        }
        last = Some((plan.parts.clone(), plan.outline.clone(), r.report()));
    }
    let (parts, _, sizes) = last.expect("at least one round");
    anyhow::bail!("{}", too_large(&ident, &b.unit.contract.abi, &parts, &sizes))
}

/// A split plan compiled: the main class (with the parts' class hashes),
/// then each split class in `plan.class_names` order.
struct Compiled {
    plan: hd_lower::split::Plan,
    built: pipeline::Built,
    main: hd_cairo::compile::ContractArtifacts,
    parts: Vec<(String, hd_cairo::compile::ContractArtifacts)>,
    /// Every class's declare-time measures, main class first.
    measures: Vec<Measured>,
}

impl Compiled {
    /// Each class's `Measured::size` (its CASM felts unless another limit
    /// is fuller): the splitter's size, at most [`LIMIT`] when it fits.
    fn sizes(&self) -> Vec<(String, usize)> {
        self.names().into_iter().zip(&self.measures).map(|(n, m)| (n, m.size)).collect()
    }

    /// Each class: name, `Measured::size`, and the limits it is over ("" if none).
    fn report(&self) -> Vec<(String, usize, String)> {
        self.names().into_iter().zip(&self.measures).map(|(n, m)| (n, m.size, m.over.clone())).collect()
    }

    fn names(&self) -> Vec<String> {
        let mut v = vec![self.built.lowered.name.replace('$', "_S")];
        v.extend(self.parts.iter().map(|(n, _)| n.clone()));
        v
    }

    /// CASM felts declared in all: what packing (compact) minimizes.
    fn total(&self) -> usize {
        self.main.casm_len + self.parts.iter().map(|(_, a)| a.casm_len).sum::<usize>()
    }

    /// "Name 70123, Name_P1 65000 (over: ...) CASM felts": CASM
    /// felts per class, and the limits a class is over.
    fn list(&self) -> String {
        let mut casm = vec![self.main.casm_len];
        casm.extend(self.parts.iter().map(|(_, a)| a.casm_len));
        self.names()
            .iter()
            .zip(casm)
            .zip(&self.measures)
            .map(|((n, c), m)| {
                let over = &m.over;
                if over.is_empty() { format!("{n} {c}") } else { format!("{n} {c} (over: {over})") }
            })
            .collect::<Vec<_>>()
            .join(", ")
            + " CASM felts"
    }
}

/// Lower and compile `plan`: the split classes first (they do not depend on
/// the hashes), written to `out/` with their class hashes, then the main
/// class, which embeds those hashes. Writes `split.json`.
fn compile_plan(
    unit: &crate::project::Unit,
    plan: &hd_lower::split::Plan,
    ident: &str,
    lower: &dyn Fn(&crate::project::Unit) -> Result<pipeline::Built>,
) -> Result<Compiled> {
    let plan_file = pipeline::split_path(unit);
    let names = plan.class_names(ident);
    let n_outline = plan.outline.len();
    let first = names.len() - n_outline;
    // Hashes in class_names order; "0" until compiled.
    let mut plan = hd_lower::split::Plan { hashes: vec!["0".to_string(); names.len()], ..plan.clone() };
    let mut parts: Vec<Option<(String, hd_cairo::compile::ContractArtifacts)>> = (0..names.len()).map(|_| None).collect();
    // The outline classes first, each after the outline classes it calls:
    // the classes that call one embed its hash. Then the ctor and parts,
    // then the main class.
    let mut phases: Vec<std::ops::Range<usize>> = Vec::new();
    if n_outline > 0 {
        let runtime = unit.yul.runtime().ok_or_else(|| anyhow::anyhow!("no runtime object"))?;
        let order = hd_lower::outline::order(&hd_lower::outline::deps(runtime, &plan.outline))
            .ok_or_else(|| anyhow::anyhow!("the outline classes in split.json call each other in a cycle"))?;
        phases.extend(order.into_iter().map(|k| first + k..first + k + 1));
    }
    if first > 0 {
        phases.push(0..first);
    }
    let mut removed = false;
    for range in phases {
        std::fs::write(&plan_file, plan.to_json())?;
        let b = lower(unit)?;
        if !removed {
            remove_stale_parts(&b.out_dir, ident);
            removed = true;
        }
        let paths: Vec<String> = names[range.clone()].iter().map(|n| format!("hd_out::{}::{n}", b.lowered.module)).collect();
        let arts = classes(&b.project, &b.corelib, &paths)?;
        for (i, a) in range.zip(arts) {
            let n = &names[i];
            // Split classes carry the ABI `[]`, so their hash is the same whatever tool declares them.
            let mut v: serde_json::Value = serde_json::from_str(&a.sierra_json)?;
            v["abi"] = serde_json::json!([]);
            let sierra = serde_json::to_string_pretty(&v)?;
            let h = hd_cairo::class_hash::sierra_class_hash(&sierra, "[]")?;
            plan.hashes[i] = format!("{h:#x}");
            std::fs::write(b.out_dir.join(format!("{n}.contract_class.json")), &sierra)?;
            std::fs::write(b.out_dir.join(format!("{n}.compiled_contract_class.json")), &a.casm_json)?;
            parts[i] = Some((n.clone(), a));
        }
    }
    let parts: Vec<(String, hd_cairo::compile::ContractArtifacts)> = parts.into_iter().map(|p| p.expect("every split class compiled")).collect();
    std::fs::write(&plan_file, plan.to_json())?;
    let built = lower(unit)?;
    let main = class1(&built.project, &built.corelib, &format!("hd_out::{}::{ident}", built.lowered.module))?;
    let mut measures = vec![measure_main(&built, &main)?];
    for (_, a) in &parts {
        measures.push(measure(&a.sierra_json, &a.casm_json, Some("[]"), &budget(unit))?);
    }
    Ok(Compiled { plan, built, main, parts, measures })
}

/// A function's name as two classes of one contract both compile it: the
/// part modules `runtime_p<k>` hold the same runtime object's functions.
fn shared_name(f: &str) -> String {
    match f.find("::runtime_p") {
        Some(i) => {
            let rest = &f[i + "::runtime_p".len()..];
            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            if digits > 0 && rest[digits..].starts_with("::") { format!("{}::runtime{}", &f[..i], &rest[digits..]) } else { f.to_string() }
        }
        None => f.to_string(),
    }
}

/// Estimated CASM felts of one class holding what classes `a` and `b` hold:
/// their functions, each counted once at its larger size (both classes
/// compile the same runtime library and the same Yul functions), except the
/// dispatchers (`runtime::main`, a different set of cases in each), which add.
fn merged_estimate(a: &hd_cairo::compile::ContractArtifacts, b: &hd_cairo::compile::ContractArtifacts) -> usize {
    let mut fns: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut mains = 0;
    for art in [a, b] {
        for (f, n) in &art.fn_sizes {
            let k = shared_name(f);
            if k.ends_with("::runtime::main") {
                mains += n;
            } else {
                let e = fns.entry(k).or_default();
                *e = (*e).max(*n);
            }
        }
    }
    // What lies outside the functions (the entry point table): the larger class's.
    let head = |x: &hd_cairo::compile::ContractArtifacts| x.casm_len.saturating_sub(x.fn_sizes.iter().map(|f| f.1).sum());
    fns.values().sum::<usize>() + mains + head(a).max(head(b))
}

/// One way to have one class fewer.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Merge {
    /// The constructor class into the main class.
    CtorToMain,
    /// The constructor class into part k.
    CtorToPart(usize),
    /// Part j's selectors into part i (i < j).
    Parts(usize, usize),
    /// Part k's selectors back into the main class.
    PartToMain(usize),
}

impl Merge {
    fn apply(&self, p: &hd_lower::split::Plan) -> hd_lower::split::Plan {
        let mut q = hd_lower::split::Plan { hashes: Vec::new(), ..p.clone() };
        // Part k (1-based) is removed: renumber the constructor's host.
        let remove = |q: &mut hd_lower::split::Plan, k: usize, into: usize| {
            q.parts.remove(k - 1);
            if q.ctor_part == k {
                q.ctor_part = into;
                if into == 0 {
                    q.ctor = false;
                }
            } else if q.ctor_part > k {
                q.ctor_part -= 1;
            }
        };
        match *self {
            Merge::CtorToMain => q.ctor = false,
            Merge::CtorToPart(k) => q.ctor_part = k,
            Merge::Parts(i, j) => {
                let moved = q.parts[j - 1].clone();
                q.parts[i - 1].extend(moved);
                q.parts[i - 1].sort();
                remove(&mut q, j, i);
            }
            Merge::PartToMain(k) => remove(&mut q, k, 0),
        }
        q
    }
}

/// After a split fits: merge classes while the estimate says the merged
/// class fits, keeping a merge only if compiling it confirms every class
/// fits. Each merge drops one copy of the runtime library and of the Yul
/// functions both classes reach, so the total declared CASM goes down; a
/// merge never moves code between the main class and a part except whole
/// cases, so the routing argument of the split is unchanged.
fn compact(
    unit: &crate::project::Unit,
    mut cur: Compiled,
    ident: &str,
    lower: &dyn Fn(&crate::project::Unit) -> Result<pipeline::Built>,
) -> Result<Compiled> {
    // Room the estimate keeps below the limit, and how many merges that
    // compiled over the limit end the search.
    const MARGIN: usize = 1_000;
    const MAX_FAILED: usize = 3;
    // Measuring only: keep the plan as packed.
    if std::env::var_os("HD_NO_COMPACT").is_some() {
        return Ok(cur);
    }
    let mut failed: std::collections::HashSet<(hd_lower::split::Plan, Merge)> = Default::default();
    let mut misses = 0;
    let start = cur.total();
    // The files in out/ and split.json are those of the last plan compiled.
    let mut on_disk_is_cur = true;
    while misses < MAX_FAILED {
        let plan = hd_lower::split::Plan { hashes: Vec::new(), ..cur.plan.clone() };
        // Class i of `cur.parts` and its Measured::size; the main class is `main`.
        let art = |i: usize| (&cur.parts[i].1, cur.measures[i + 1].size);
        let main = (&cur.main, cur.measures[0].size);
        let mut cands: Vec<(usize, Merge)> = Vec::new();
        let n = plan.parts.len();
        let mut consider = |m: Merge, (a, sa): (&hd_cairo::compile::ContractArtifacts, usize), (b, sb): (&hd_cairo::compile::ContractArtifacts, usize)| {
            let est = merged_estimate(a, b);
            // A declare limit fuller than CASM in either class: scale the
            // estimate by the larger size per CASM felt (1 when CASM binds).
            let ratio = |x: &hd_cairo::compile::ContractArtifacts, s: usize| s as f64 / x.casm_len.max(1) as f64;
            let r = ratio(a, sa).max(ratio(b, sb));
            let size = if r <= 1.0 { est } else { (est as f64 * r).ceil() as usize };
            if size + MARGIN <= LIMIT && !failed.contains(&(plan.clone(), m.clone())) {
                cands.push(((a.casm_len + b.casm_len).saturating_sub(est), m));
            }
        };
        if plan.ctor_class() {
            consider(Merge::CtorToMain, main, art(0));
            for k in 1..=n {
                consider(Merge::CtorToPart(k), art(plan.part_index(k)), art(0));
            }
        }
        for i in 1..=n {
            for j in i + 1..=n {
                consider(Merge::Parts(i, j), art(plan.part_index(i)), art(plan.part_index(j)));
            }
            consider(Merge::PartToMain(i), main, art(plan.part_index(i)));
        }
        let Some((_, m)) = cands.into_iter().max_by_key(|(saved, m)| (*saved, std::cmp::Reverse(format!("{m:?}")))) else { break };
        let next = m.apply(&plan);
        ui::step("Packing", &format!("{} classes -> {}: {m:?}", cur.parts.len() + 1, next.class_names(ident).len() + 1));
        let r = compile_plan(unit, &next, ident, lower)?;
        if r.sizes().iter().all(|(_, c)| *c <= LIMIT) && r.total() < cur.total() {
            cur = r;
            on_disk_is_cur = true;
        } else {
            failed.insert((plan, m));
            misses += 1;
            on_disk_is_cur = false;
        }
    }
    // Leave the files and split.json of the plan kept (from the build cache).
    let kept = if on_disk_is_cur { cur } else { compile_plan(unit, &cur.plan, ident, lower)? };
    if kept.total() < start {
        ui::step("Packed", &format!("into {} classes, {} -> {} CASM felts in all: {}", kept.measures.len(), start, kept.total(), kept.list()));
    }
    Ok(kept)
}

/// Why a split did not fit: each class over the limit, and for a part with
/// one function, that function.
fn too_large(ident: &str, abi: &serde_json::Value, parts: &[Vec<alloy_primitives::U256>], sizes: &[(String, usize, String)]) -> String {
    let abi: alloy_json_abi::JsonAbi = serde_json::from_value(abi.clone()).unwrap_or_default();
    let sig = |s: alloy_primitives::U256| {
        abi.functions()
            .find(|f| alloy_primitives::U256::from_be_slice(f.selector().as_slice()) == s)
            .map(|f| f.signature())
            .unwrap_or_else(|| format!("{s:#010x}"))
    };
    let mut why = Vec::new();
    for (i, (n, c, over)) in sizes.iter().enumerate() {
        if *c <= LIMIT {
            continue;
        }
        match i {
            0 => why.push(format!(
                "{n} is over ({over}): the code outside the selector dispatcher (fallback, receive, shared helpers) and the typed entry points (`[abi] typed = false` leaves them out)"
            )),
            1 => why.push(format!("{n} (the constructor) is over ({over})")),
            _ => match parts.get(i - 2).map(|p| p.as_slice()) {
                Some([one]) => why.push(format!("{n} is over ({over}) for one external function, {}, with the code it reaches", sig(*one))),
                Some(p) => why.push(format!("{n} is over ({over}) for {} functions", p.len())),
                None => why.push(format!("{n} is over ({over})")),
            },
        }
    }
    format!("{ident} could not be split under Starknet's declare limits (the split plan stopped changing): {}", why.join("; "))
}

pub(crate) fn assumptions_md(b: &pipeline::Built) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "# {}: environment assumptions\n", b.unit.contract.name);
    let _ = writeln!(
        s,
        "The compiled class behaves like solc's Yul for `{}` (excluding gas) under these assumptions.\n",
        b.unit.contract.name
    );
    let _ = writeln!(s, "- A-STORAGE-HASH: hyperdrive's Poseidon hashes have no collisions on reachable inputs: storage slots (HD0120), keccak256 cache keys and Poseidon slot hashes (HD0123).");
    let _ = writeln!(
        s,
        "- A-ALIAS: contracts are registered with the HdRegistry passed to their constructor, and an unregistered account's low 160 bits are not a registered alias. Registered addresses never share an alias (proved: RegistryProof.alias_injective)."
    );
    let addr = b.unit.config.addresses;
    if addr.ethereum_accounts {
        let _ = writeln!(
            s,
            "- Address mode `ethereum_accounts = true`: an account that claimed an Ethereum address in the registry is seen at it (msg.sender, tx.origin, typed address arguments); other accounts are their low 160 bits. Every msg.sender lookup asks the registry. Contracts built with `ethereum_accounts = false` see a claimed account as its low 160 bits instead."
        );
    } else {
        let _ = writeln!(
            s,
            "- A-TX-ACCOUNT (address mode `ethereum_accounts = false`): every account is the low 160 bits of its Starknet address and registry claims are ignored. The transaction's account is not a registered contract, so msg.sender and tx.origin of it are its low 160 bits without a registry call: a hyperdrive-compiled contract has no `__validate__`/`__execute__` entry points and cannot be an account, and no native link (`[links] X = {{ native = ... }}`) names an account contract. Proved under it: RegistryProof.resolve_accounts_mode."
        );
    }
    if addr.starknet_aliases() {
        let _ = writeln!(
            s,
            "- A-LOW160 (address mode `contract_aliases = \"starknet\"`): distinct Starknet addresses this contract sees have distinct low 160 bits. A contract's alias is the low 160 bits of its Starknet address (the registry rejects a taken alias, so registered contracts never collide); create and create2 return it (HD0169). For addresses drawn at random, a collision among n of them has probability about n^2 / 2^161, so it becomes likely only near 2^80 addresses. Proved under it: RegistryProof.resolve_starknet_mode."
        );
    }
    use hd_lower::slots::Mode;
    match b.slots.mode {
        Mode::Poseidon => {
            let _ = writeln!(
                s,
                "- A-SLOT-HASH: {} keccak256 storage slot computation(s) use Poseidon (HD0123): neither keccak256 nor rt::ctx::slot_hash collides on reachable slot preimages, no constant slot of the contract lies within 2^64 slots above a hashed slot, and offsets added to a hashed slot stay below 2^64 (solc's layout: array lengths capped at 2^64, bounds-checked indices). Proved under it: SlotsProof.slot_hashing_preserves_storage. Storage holds the EVM's words at renamed slots, so off-chain tools that compute a mapping entry's EVM slot number must use hyperdrive's slot function.",
                b.slots.sites.len()
            );
        }
        Mode::Keccak => {
            let _ = writeln!(s, "- Storage slots: solc's keccak256 slots, as on the EVM (slot mode `keccak`).");
        }
        Mode::Neutral => {}
    }
    if b.slots.mode != Mode::Neutral {
        let _ = writeln!(
            s,
            "- A-SLOT-MODE: code compiled with Poseidon slots and code with keccak256 slots never share storage. The constructor records slot mode `{}` in this contract's storage and every delegatecall frame running this code checks the storage owner's mode (reverting with \"hyperdrive: storage slot mode mismatch\"). Not checked: an upgrade with replace_class must keep the slot mode of the class it replaces (both builds' ASSUMPTIONS.md name it).",
            b.slots.mode.as_str()
        );
    }
    let plan = std::fs::read_to_string(pipeline::split_path(&b.unit)).ok().and_then(|t| hd_lower::split::Plan::from_json(&t));
    if plan.as_ref().is_some_and(|p| p.is_split()) {
        let _ = writeln!(
            s,
            "- A-SPLIT-HASH: the contract is split into several classes (split.json). Routing is proved (Lean `SplitProof.split_correct`, `ctor_correct`, `merge_wf`): every call and the constructor have the unsplit contract's outcomes. Assumed: the classes declared on the network are the ones whose class hashes are embedded here; the Starknet OS runs a library call with this contract's storage, caller and address and returns its result, or its panic data, unchanged (LC-CONTEXT, LC-RESULT, LC-PANIC). The dispatcher switches the split recognises, through variables, constants and one-line functions, are proved to compute the selector wherever the code reaches them (Lean `SplitProof.sel_correct`)."
        );
    }
    if let Some(p) = plan.as_ref().filter(|p| !p.outline.is_empty()) {
        let fns: Vec<&str> = p.outline.iter().flatten().map(String::as_str).collect();
        let _ = writeln!(
            s,
            "- A-OUTLINE-RT: Yul functions {} run in outline classes (split.json `outline`), by library call on the caller's frame. Proved (Lean `OutlineProof.outline_correct`): the frame round trip and the stub give the same results, frame, world and halts as a local call, and the keccak256 cache need not travel. Proved (Lean `OutlineEnvProof.full_good`, `outline_correct_env`) for all 91 builtins the lowering accepts, each transcribed from runtime/rt with every Starknet syscall and ctx-free runtime call as an arbitrary world step: they keep rt's frame invariants (memory zero from msize on, msize a multiple of 32 that only grows, calldata, code, static flag, value and code owner fixed, canonical returndata, 256-bit results) and behave the same from frames that differ only in sound keccak caches (only keccak256 and create2 use the cache). Assumed: those builtins are their transcriptions (differentially checked against the Cairo runtime: `hddiff runtime` suites word, memory, keccak, pure and frame) and the lowering accepts no other builtin (checked for every Yul builtin name: hd-lower test `builtins_match_lean`); the library call and embedded hashes as in A-SPLIT-HASH. Tested against revm (tests/rt/Outline.sol).",
            fns.join(", ")
        );
    }
    if !b.libraries.is_empty() {
        let libs: Vec<String> = b.libraries.iter().map(|l| format!("{} (class {:#x})", l.name, l.class_hash)).collect();
        let _ = writeln!(
            s,
            "- A-LIBRARY: linked libraries {} are their own classes, run by library call; each library's address is the low 160 bits of its class hash. Proved (Lean `LinkProof.link_correct`, `classOf_lookup`, `lib_delegatecall`): replacing `linkersymbol` by those addresses keeps every execution; the build checked that the addresses are distinct, nonzero and not precompiles, so the embedded table finds each library's class; and a delegatecall to one has the EVM DELEGATECALL outcome of the library's code in this contract's context (storage, address, caller, value, static flag): success, return data and the library's writes, or failure, revert data and no writes. Assumed: no registered contract alias equals a library's address (a 160-bit collision); the library classes declared on the network are the ones whose class hashes are embedded here; the library call as in A-SPLIT-HASH (LC-CONTEXT, LC-RESULT, LC-PANIC). Tested against revm with the library code at those addresses (tests/rt/libraries).",
            libs.join(", ")
        );
    }
    if b.report.findings.iter().any(|f| f.code.code == "HD0177") {
        let _ = writeln!(
            s,
            "- A-KECCAK: keccak256 has no collision between the creation code of a contract in `[create] stored` (or a child this contract embeds) and a prefix of other init code of the same length, so rt::create::stored_of deploys the stored contract only for init code that starts with its creation code (Lean `StoredCodeProof.stored_of_sound`, `stored_of_complete`)."
        );
    }
    let mut seen = std::collections::BTreeSet::new();
    for f in &b.report.findings {
        if f.code.tier == Tier::Mapped && seen.insert(f.code.code) {
            let _ = writeln!(s, "- {} (mapped): {}", f.code.code, f.code.title);
        }
    }
    for (name, l) in &b.unit.config.links {
        if b.report.findings.iter().any(|f| f.link.as_deref() == Some(name)) {
            let to = match (&l.translate, &l.native) {
                (Some(c), _) => format!("hyperdrive-compiled {c}, deployed at that alias"),
                (None, Some(n)) => format!("Starknet contract {n}"),
                (None, None) => "a contract registered at that alias".into(),
            };
            let _ = writeln!(s, "- LINK {name}: address {} resolves to {to} (registry link, set by the registry admin).", l.evm);
        }
    }
    for f in &b.report.findings {
        if let Some(why) = &f.acknowledged {
            if seen.insert(f.code.code) {
                let _ = writeln!(s, "- {} (acknowledged divergence): {} - \"{why}\"", f.code.code, f.code.title);
            }
        }
    }
    let _ = writeln!(s, "\nTrusted: solc, the Yul parser, the Cairo compiler (running the printed Cairo as the proof models it), the runtime library, the Starknet OS.");
    s
}

/// Compile (or fetch from the build cache) classes of a project, timed.
pub(crate) fn classes(project: &hd_cairo::Project, corelib: &Path, paths: &[String]) -> Result<Vec<hd_cairo::ContractArtifacts>> {
    let label = paths.iter().map(|p| p.rsplit("::").next().unwrap_or(p)).collect::<Vec<_>>().join(", ");
    let t = std::time::Instant::now();
    let spin = (!std::thread::current().name().is_some_and(|n| n == "infra")).then(|| ui::spinner("Compiling", &format!("Cairo class {label}")));
    let r = hd_cairo::contract_classes(project, corelib, paths)?;
    drop(spin);
    let hit = r.iter().all(|(_, s)| *s == hd_cairo::Source::Cache);
    crate::timings::record(&format!("class {label}{}", if hit { " (cached)" } else { "" }), t.elapsed());
    Ok(r.into_iter().map(|(a, _)| a).collect())
}

fn class1(project: &hd_cairo::Project, corelib: &Path, path: &str) -> Result<hd_cairo::ContractArtifacts> {
    Ok(classes(project, corelib, &[path.to_string()])?.remove(0))
}

/// Part classes (`<ident>_Ctor`, `<ident>_P<n>`) from an earlier build: the
/// contract may no longer split, or split differently, and `bench` and
/// `deploy` read every class file in `out/<Contract>/`.
fn remove_stale_parts(out_dir: &Path, ident: &str) {
    let Ok(entries) = std::fs::read_dir(out_dir) else { return };
    for e in entries.flatten() {
        let file = e.file_name().to_string_lossy().into_owned();
        let Some(stem) = file.strip_suffix(".compiled_contract_class.json").or_else(|| file.strip_suffix(".contract_class.json")) else {
            continue;
        };
        let Some(part) = stem.strip_prefix(ident).and_then(|r| r.strip_prefix('_')) else { continue };
        let numbered = |c: char| part.strip_prefix(c).is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()));
        let is_part = part == "Ctor" || numbered('P') || numbered('O');
        if is_part {
            let _ = std::fs::remove_file(e.path());
        }
    }
}

#[cfg(test)]
mod stale_parts_tests {
    #[test]
    fn removes_only_part_classes_of_the_contract() {
        let dir = std::env::temp_dir().join(format!("hd_stale_parts_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let files = [
            "Nft_Ctor.contract_class.json",
            "Nft_P1.compiled_contract_class.json",
            "Nft_P12.contract_class.json",
            "Nft_O2.compiled_contract_class.json",
            "Nft.contract_class.json",
            "Nft_Px.contract_class.json",
            "NftX_P1.contract_class.json",
            "HdAbi.contract_class.json",
        ];
        for f in files {
            std::fs::write(dir.join(f), "{}").unwrap();
        }
        super::remove_stale_parts(&dir, "Nft");
        let mut left: Vec<String> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
        left.sort();
        assert_eq!(left, ["HdAbi.contract_class.json", "Nft.contract_class.json", "NftX_P1.contract_class.json", "Nft_Px.contract_class.json"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
