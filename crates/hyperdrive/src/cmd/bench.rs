//! `hyperdrive bench`: what every scenario call would cost on Starknet.
//!
//! Runs each scenario (optimized Yul) on the local runner and on revm, then
//! prices every call in Starknet L2 gas with the network's own constants
//! (crate::cost): contract steps and builtins as measured, the OS's work per
//! syscall, calldata and event data. Also reports each call's storage writes
//! (an upper bound on state-diff felts, billed separately as L1 data gas),
//! its share of the per-transaction execution limit, and each class's CASM
//! size against the declare limit (the contract's own classes, then the
//! shared infrastructure classes: registry and precompiles). Native Cairo baselines from the same
//! runner put the numbers in context.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::Result;
use owo_colors::{OwoColorize, Stream::Stdout};

use super::run::{self, CallCost, RunArgs};
use super::test;
use crate::cost;
use crate::project::Options;
use crate::ui;

/// With `--json`, human-readable lines go to stderr and stdout carries only
/// the JSON document: this shadows `println!` for the whole module.
static JSON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

macro_rules! println {
    ($($t:tt)*) => {
        if JSON.load(std::sync::atomic::Ordering::Relaxed) { eprintln!($($t)*) } else { std::println!($($t)*) }
    };
}

fn row(c: &CallCost) -> (cost::Gas, usize) {
    let g = cost::gas(&c.usage, c.calldata_felts, c.event_keys, c.event_data);
    (g, c.usage.syscalls.get("StorageWrite").copied().unwrap_or(0))
}

fn fmt_gas(g: u64) -> String {
    if g >= 10_000_000 { format!("{:.1}M", g as f64 / 1e6) } else { format!("{}k", g.div_ceil(1000)) }
}

/// The infrastructure classes every build writes (declared once per
/// network, shared by all contracts): the registry and the precompiles.
fn is_infra(class: &str) -> bool {
    class == "HdRegistry" || hd_lower::runtime::PRECOMPILE_CLASSES.iter().any(|(ident, _, _)| *ident == class)
}

/// CASM bytecode felts of each class `hyperdrive build` wrote for `sol`:
/// the contract's own classes, then the infrastructure classes; then the
/// declare limits each class is over (hd_cairo::declare_limits, with the
/// margin `build` keeps), for the classes over any.
type ClassSizes = (Vec<(String, usize)>, Vec<(String, usize)>, std::collections::BTreeMap<String, String>);

fn class_sizes(sol: &Path) -> ClassSizes {
    // `out/` sits at the project root (tests/oz/out for tests/oz/src/X.sol):
    // the nearest ancestor that has one.
    let parent = sol.parent().unwrap_or(Path::new("."));
    let out = parent.ancestors().map(|a| a.join("out")).find(|o| o.is_dir()).unwrap_or_else(|| parent.join("out"));
    let mut dir = out.join(sol.file_stem().unwrap_or_default());
    // The main contract is not named after the file (e.g. Shares in
    // Vault4626.sol): `build` just wrote its directory, the newest one.
    if !dir.is_dir() {
        let newest = std::fs::read_dir(&out).into_iter().flatten().flatten().filter(|e| e.path().is_dir()).max_by_key(|e| e.metadata().and_then(|m| m.modified()).ok());
        if let Some(e) = newest {
            dir = e.path();
        }
    }
    let (mut own, mut infra, mut over) = (Vec::new(), Vec::new(), std::collections::BTreeMap::new());
    let Ok(entries) = std::fs::read_dir(&dir) else { return (own, infra, over) };
    for e in entries.flatten() {
        let p = e.path();
        let name = p.file_name().unwrap_or_default().to_string_lossy().to_string();
        let Some(class) = name.strip_suffix(".compiled_contract_class.json") else { continue };
        let Ok(text) = std::fs::read_to_string(&p) else { continue };
        let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else { continue };
        if let Some(b) = v.get("bytecode").and_then(|b| b.as_array()) {
            let to = if is_infra(class) { &mut infra } else { &mut own };
            to.push((class.to_string(), b.len()));
        }
        let sierra = std::fs::read_to_string(dir.join(format!("{class}.contract_class.json")));
        let measured = sierra.ok().and_then(|s| hd_cairo::declare_limits::measure_class(&s, &text, None).ok());
        // Without a readable Sierra file, only the CASM felts are known.
        let casm = v["bytecode"].as_array().map(Vec::len).unwrap_or(0);
        let why = match measured {
            Some(m) => m.describe_over(&Default::default()),
            None if casm > cost::MAX_BYTECODE_FELTS => format!("{casm} CASM felts > {}", cost::MAX_BYTECODE_FELTS),
            None => String::new(),
        };
        if !why.is_empty() {
            over.insert(class.to_string(), why);
        }
    }
    own.sort();
    infra.sort();
    (own, infra, over)
}

/// One benchmarked scenario: its calls and its contract's own classes.
struct Scenario {
    stem: String,
    costs: Vec<CallCost>,
    casm: Vec<(String, usize)>,
}

/// The contract kind of each scenario that has a native baseline.
const KINDS: &[(&str, &str)] =
    &[("Token", "ERC20"), ("HyperToken", "ERC20"), ("HyperNFT", "ERC721"), ("Vault4626", "ERC4626"), ("Multi", "ERC1155"), ("Gov", "Governor")];

/// (kind, compiled Solidity function, native Cairo entry point) compared.
const OPS: &[(&str, &str, &str)] = &[
    ("ERC20", "balanceOf", "balance_of"),
    ("ERC20", "transfer", "transfer"),
    ("ERC20", "approve", "approve"),
    ("ERC20", "transferFrom", "transfer_from"),
    ("ERC721", "mint", "mint"),
    ("ERC721", "approve", "approve"),
    ("ERC721", "transferFrom", "transfer_from"),
    ("ERC721", "safeTransferFrom", "safe_transfer_from"),
    ("ERC721", "ownerOf", "owner_of"),
    ("ERC721", "balanceOf", "balance_of"),
    ("ERC4626", "deposit", "deposit"),
    ("ERC4626", "withdraw", "withdraw"),
    ("ERC4626", "redeem", "redeem"),
    ("ERC1155", "safeTransferFrom", "safe_transfer_from"),
    ("ERC1155", "balanceOf", "balance_of"),
    ("ERC1155", "setApprovalForAll", "set_approval_for_all"),
    ("ERC1155", "safeBatchTransferFrom", "safe_batch_transfer_from"),
    ("Governor", "propose", "propose"),
    ("Governor", "castVote", "cast_vote"),
];

/// A compiled call next to its native counterpart.
struct Pair {
    stem: String,
    kind: &'static str,
    op: &'static str,
    /// The compiled call's label (the scenario line).
    call: String,
    /// L2 gas through the typed entry point (what wallets call), else through `__evm_call`.
    compiled: u64,
    /// L2 gas through `__evm_call`.
    raw: u64,
    native: u64,
    casm: Vec<(String, usize)>,
    native_casm: Option<usize>,
}

/// The function a scenario call label invokes: `bob: vault.deposit(1, x)` -> `deposit`.
fn function_of(label: &str) -> &str {
    let call = label.split_once('(').map(|(f, _)| f).unwrap_or(label);
    let call = call.rsplit(": ").next().unwrap_or(call);
    call.rsplit('.').next().unwrap_or(call).trim()
}

/// For each compared operation, the first successful call of that function
/// in each scenario of the operation's kind.
fn compare(runs: &[Scenario], native: &crate::native::Native) -> Vec<Pair> {
    let mut out = Vec::new();
    for r in runs {
        let Some((_, kind)) = KINDS.iter().find(|(s, _)| *s == r.stem) else { continue };
        for (k, func, op) in OPS.iter().filter(|(k, _, _)| k == kind) {
            let Some(c) = r.costs.iter().find(|c| c.ok && function_of(&c.label) == *func) else { continue };
            let Some(n) = native.calls.iter().find(|n| n.kind == *k && n.op == *op) else { continue };
            out.push(Pair {
                stem: r.stem.clone(),
                kind: k,
                op,
                call: c.label.clone(),
                compiled: c.typed.as_deref().map(|t| row(t).0.total()).unwrap_or(row(c).0.total()),
                raw: row(c).0.total(),
                native: row(&n.cost).0.total(),
                casm: r.casm.clone(),
                native_casm: native.class_size(k),
            });
        }
    }
    out
}

pub fn run(paths: &[PathBuf], solc: &str, csv: Option<&Path>, profile: usize, json: bool) -> Result<bool> {
    JSON.store(json, std::sync::atomic::Ordering::Relaxed);
    let files = test::find(paths)?;
    let mut runs: Vec<Scenario> = Vec::new();
    let mut native: Vec<CallCost> = Vec::new();
    let mut over = Vec::new();
    println!(
        "Starknet v{} pricing: {} L2 gas per step, execution limit {} L2 gas per transaction, classes up to {} CASM felts, {} Sierra felts and {} bytes of class JSON ({}% margin on bytes).",
        cost::STARKNET_VERSION,
        cost::STEP_GAS,
        cost::MAX_EXECUTE_GAS,
        cost::MAX_BYTECODE_FELTS,
        hd_cairo::declare_limits::SIERRA_FELTS.max,
        hd_cairo::declare_limits::CLASS_OBJECT_BYTES.max,
        ((1.0 - hd_cairo::declare_limits::MARGIN) * 100.0).round()
    );
    println!("L2 gas = contract code + Starknet OS work per syscall + calldata/event data; account validation and fee transfer excluded.\n");
    for f in &files {
        let sc = test::parse(f)?;
        let opts = Options { solc, contract: None, unoptimized: false };
        ui::set_quiet(true);
        let built = super::build::run(&sc.sol, &opts);
        let args = RunArgs { ctor_args: "", from: "alice", steps: &sc.steps, diff: true, quiet: true, bench: true, profile, typed: true };
        let s = run::execute(&sc.sol, &opts, &args);
        ui::set_quiet(false);
        let s = match s {
            Ok(s) => s,
            Err(e) => {
                println!("{} {}  {e:#}", "FAIL".if_supports_color(Stdout, |t| t.red().bold().to_string()), ui::tilde(&sc.path));
                continue;
            }
        };
        println!("{}", ui::tilde(&sc.path).if_supports_color(Stdout, |t| t.bold().to_string()));
        let stem = sc.path.file_stem().unwrap_or_default().to_string_lossy().to_string();
        let mut casm = Vec::new();
        if built.is_ok() {
            let (own, infra, limits) = class_sizes(&sc.sol);
            casm = own.clone();
            for (class, n) in own {
                let note = match limits.get(&class) {
                    None => "fits".to_string(),
                    Some(why) => format!("over: {why}"),
                };
                println!("  class {class}: {n} CASM felts ({note})");
                if limits.contains_key(&class) {
                    over.push(class);
                }
            }
            // Shared by every contract, declared once per network.
            let infra_over: Vec<&String> = infra.iter().filter(|(c, _)| limits.contains_key(c)).map(|(c, _)| c).collect();
            let list: Vec<String> = infra.iter().map(|(c, n)| format!("{c} {n}")).collect();
            if !list.is_empty() {
                println!(
                    "  infrastructure classes (once per network): {} CASM felts ({})",
                    list.join(", "),
                    if infra_over.is_empty() { "all fit".to_string() } else { format!("over the limit: {}", infra_over.iter().map(|c| c.as_str()).collect::<Vec<_>>().join(", ")) }
                );
                for c in infra_over {
                    if !over.contains(c) {
                        over.push(c.clone());
                    }
                }
            }
        }
        println!(
            "  {:<44} {:>9} {:>11} {:>9} {:>24} {:>6} {:>7} {:>9}",
            "call", "EVM gas", "Cairo steps", "L2 gas", "code / OS / data", "writes", "limit", "typed L2"
        );
        for c in &s.costs {
            let (g, writes) = row(c);
            let label: String = if c.label.chars().count() > 44 { c.label.chars().take(41).collect::<String>() + "..." } else { c.label.clone() };
            let pct = 100.0 * g.total() as f64 / cost::MAX_EXECUTE_GAS as f64;
            // The same call through its typed entry point (Serde calldata).
            let typed = c.typed.as_deref().map(|t| fmt_gas(row(t).0.total())).unwrap_or_else(|| "-".into());
            println!(
                "  {label:<44} {:>9} {:>11} {:>9} {:>24} {:>6} {:>6.2}% {:>9}{}",
                c.evm_gas.map(|g| g.to_string()).unwrap_or_default(),
                c.usage.steps,
                fmt_gas(g.total()),
                format!("{} / {} / {}", fmt_gas(g.code), fmt_gas(g.os), fmt_gas(g.data)),
                writes,
                pct,
                typed,
                if c.ok { "" } else { "  (reverts)" }
            );
            for (f, n) in &c.profile {
                let f = f.rsplit("::").take(2).collect::<Vec<_>>().into_iter().rev().collect::<Vec<_>>().join("::");
                println!("      {:>8} steps  {f}", n);
            }
        }
        if native.is_empty() {
            native = s.native.clone();
        }
        runs.push(Scenario { stem, costs: s.costs, casm });
        println!();
    }
    println!("{}", "Native Cairo baselines (same runner, same pricing)".if_supports_color(Stdout, |t| t.bold().to_string()));
    let measured = match crate::pipeline::corelib().and_then(|c| crate::native::measure(&c)) {
        Ok(n) => Some(n),
        Err(e) => {
            ui::error(&format!("native OpenZeppelin baselines unavailable: {e:#}"));
            None
        }
    };
    if let Some(n) = &measured {
        let list: Vec<String> = n.classes.iter().map(|(c, k)| format!("{c} {k}")).collect();
        println!("  OpenZeppelin Contracts for Cairo {} classes: {} CASM felts", hd_cairo::toolchain::OZ_CAIRO_VERSION, list.join(", "));
    }
    let mut native_rows: Vec<(&str, &CallCost)> = native.iter().map(|c| ("", c)).collect();
    if let Some(n) = &measured {
        native_rows.extend(n.calls.iter().map(|c| (c.kind, &c.cost)));
    }
    for (_, c) in &native_rows {
        let (g, writes) = row(c);
        println!("  {:<44} {:>9} {:>11} {:>9} {:>24} {:>6}", c.label, "", c.usage.steps, fmt_gas(g.total()), format!("{} / {} / {}", fmt_gas(g.code), fmt_gas(g.os), fmt_gas(g.data)), writes);
    }

    // Compiled vs native, per operation.
    let pairs = measured.as_ref().map(|n| compare(&runs, n)).unwrap_or_default();
    if !pairs.is_empty() {
        println!();
        println!(
            "{}",
            "Compiled vs native (L2 gas per call through the typed entry point, `__evm_call` alongside; CASM felts of the compiled contract's classes vs the native class)"
                .if_supports_color(Stdout, |t| t.bold().to_string())
        );
        println!("  {:<8} {:<26} {:<40} {:>9} {:>9} {:>9} {:>7}", "kind", "native op", "compiled call", "typed", "raw", "native", "ratio");
        let mut last = String::new();
        for p in &pairs {
            let key = format!("{} {}", p.stem, p.kind);
            if key != last && p.casm.is_empty() {
                println!("  {} ({}): compiled class sizes unknown (build failed) vs native {}", p.stem, p.kind, p.native_casm.map(|n| n.to_string()).unwrap_or_else(|| "?".into()));
                last = key;
            } else if key != last {
                let compiled: usize = p.casm.iter().map(|(_, n)| n).sum();
                let parts = if p.casm.len() > 1 { format!(" in {} classes", p.casm.len()) } else { String::new() };
                println!(
                    "  {} ({}): CASM {compiled}{parts} vs native {} ({})",
                    p.stem,
                    p.kind,
                    p.native_casm.map(|n| n.to_string()).unwrap_or_else(|| "?".into()),
                    p.native_casm.map(|n| format!("{:.1}x", compiled as f64 / n as f64)).unwrap_or_default()
                );
                last = key;
            }
            let label: String = if p.call.chars().count() > 40 { p.call.chars().take(37).collect::<String>() + "..." } else { p.call.clone() };
            println!(
                "  {:<8} {:<26} {label:<40} {:>9} {:>9} {:>9} {:>6.1}x",
                p.kind,
                p.op,
                fmt_gas(p.compiled),
                fmt_gas(p.raw),
                fmt_gas(p.native),
                p.compiled as f64 / p.native as f64
            );
        }
    }

    let mut records: Vec<serde_json::Value> = Vec::new();
    {
        let mut table = String::from("scenario,call,ok,evm_gas,cairo_steps,l2_gas,code_gas,os_gas,data_gas,storage_writes,syscalls,kind,native_op,native_l2_gas,l2_ratio,casm_felts,native_casm_felts,typed_l2_gas\n");
        for r in &runs {
            let casm: usize = r.casm.iter().map(|(_, n)| n).sum();
            for c in &r.costs {
                let (g, writes) = row(c);
                let sys: Vec<String> = c.usage.syscalls.iter().map(|(k, n)| format!("{k}={n}")).collect();
                let m = pairs.iter().find(|p| p.stem == r.stem && p.call == c.label);
                let typed = c.typed.as_deref().map(|t| row(t).0.total());
                records.push(serde_json::json!({
                    "scenario": r.stem, "call": c.label, "ok": c.ok, "evm_gas": c.evm_gas, "cairo_steps": c.usage.steps,
                    "l2_gas": g.total(), "code_gas": g.code, "os_gas": g.os, "data_gas": g.data, "storage_writes": writes,
                    "syscalls": c.usage.syscalls, "kind": m.map(|p| p.kind), "native_l2_gas": m.map(|p| p.native),
                    "casm_felts": if casm > 0 { Some(casm) } else { None }, "typed_l2_gas": typed,
                }));
                let _ = writeln!(
                    table,
                    "{},\"{}\",{},{},{},{},{},{},{},{},\"{}\",{},{},{},{},{},{},{}",
                    r.stem,
                    c.label.replace('"', "'"),
                    c.ok,
                    c.evm_gas.unwrap_or(0),
                    c.usage.steps,
                    g.total(),
                    g.code,
                    g.os,
                    g.data,
                    writes,
                    sys.join(" "),
                    m.map(|p| p.kind).unwrap_or(""),
                    m.map(|p| p.op).unwrap_or(""),
                    m.map(|p| p.native.to_string()).unwrap_or_default(),
                    m.map(|p| format!("{:.2}", p.compiled as f64 / p.native as f64)).unwrap_or_default(),
                    if casm > 0 { casm.to_string() } else { String::new() },
                    m.and_then(|p| p.native_casm).map(|n| n.to_string()).unwrap_or_default(),
                    typed.map(|n| n.to_string()).unwrap_or_default(),
                );
            }
        }
        for (kind, c) in &native_rows {
            let (g, writes) = row(c);
            let sys: Vec<String> = c.usage.syscalls.iter().map(|(k, n)| format!("{k}={n}")).collect();
            let class = measured.as_ref().and_then(|n| n.class_size(kind)).map(|n| n.to_string()).unwrap_or_default();
            records.push(serde_json::json!({
                "scenario": "native", "kind": kind, "call": c.label, "ok": true, "cairo_steps": c.usage.steps, "l2_gas": g.total(),
                "code_gas": g.code, "os_gas": g.os, "data_gas": g.data, "storage_writes": writes, "syscalls": c.usage.syscalls,
            }));
            let _ = writeln!(
                table,
                "native,\"{}\",true,0,{},{},{},{},{},{},\"{}\",{kind},,,,,{class},",
                c.label,
                c.usage.steps,
                g.total(),
                g.code,
                g.os,
                g.data,
                writes,
                sys.join(" ")
            );
        }
        if let Some(p) = csv {
            std::fs::write(p, table)?;
            ui::ok(&format!("per-call table written to {}", ui::tilde(p)));
        }
    }
    if json {
        std::println!("{}", serde_json::to_string_pretty(&serde_json::json!({ "calls": records, "over_limit": over }))?);
    }
    if !over.is_empty() {
        ui::error(&format!(
            "{} class(es) exceed Starknet's declare limits and cannot be declared: {}",
            over.len(),
            over.join(", ")
        ));
    }
    Ok(over.is_empty())
}

#[cfg(test)]
mod tests {
    #[test]
    fn function_of_scenario_labels() {
        assert_eq!(super::function_of("transfer(bob, 100)"), "transfer");
        assert_eq!(super::function_of("bob: vault.deposit(1, alice)"), "deposit");
        assert_eq!(super::function_of("carol: safeBatchTransferFrom(alice, bob, [1], [5], 0x)"), "safeBatchTransferFrom");
    }
}
