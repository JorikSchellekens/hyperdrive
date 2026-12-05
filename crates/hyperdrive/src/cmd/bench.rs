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
/// the contract's own classes, then the infrastructure classes.
fn class_sizes(sol: &Path) -> (Vec<(String, usize)>, Vec<(String, usize)>) {
    let dir = sol.parent().unwrap_or(Path::new(".")).join("out").join(sol.file_stem().unwrap_or_default());
    let (mut own, mut infra) = (Vec::new(), Vec::new());
    let Ok(entries) = std::fs::read_dir(&dir) else { return (own, infra) };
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
    }
    own.sort();
    infra.sort();
    (own, infra)
}

pub fn run(paths: &[PathBuf], solc: &str, csv: Option<&Path>, profile: usize) -> Result<bool> {
    let files = test::find(paths)?;
    let mut table = String::from("scenario,call,ok,evm_gas,cairo_steps,l2_gas,code_gas,os_gas,data_gas,storage_writes,syscalls\n");
    let mut native: Vec<CallCost> = Vec::new();
    let mut over = Vec::new();
    println!(
        "Starknet v{} pricing: {} L2 gas per step, execution limit {} L2 gas per transaction, classes up to {} CASM felts.",
        cost::STARKNET_VERSION,
        cost::STEP_GAS,
        cost::MAX_EXECUTE_GAS,
        cost::MAX_BYTECODE_FELTS
    );
    println!("L2 gas = contract code + Starknet OS work per syscall + calldata/event data; account validation and fee transfer excluded.\n");
    for f in &files {
        let sc = test::parse(f)?;
        let opts = Options { solc, contract: None, unoptimized: false };
        ui::set_quiet(true);
        let built = super::build::run(&sc.sol, &opts);
        let args = RunArgs { ctor_args: "", from: "alice", steps: &sc.steps, diff: true, quiet: true, bench: true, profile };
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
        if built.is_ok() {
            let (own, infra) = class_sizes(&sc.sol);
            for (class, n) in own {
                let fits = n <= cost::MAX_BYTECODE_FELTS;
                let note = if fits { "fits".to_string() } else { format!("{:.1}x over the limit", n as f64 / cost::MAX_BYTECODE_FELTS as f64) };
                println!("  class {class}: {n} CASM felts ({note})");
                if !fits {
                    over.push(class);
                }
            }
            // Shared by every contract, declared once per network.
            let infra_over: Vec<&String> = infra.iter().filter(|(_, n)| *n > cost::MAX_BYTECODE_FELTS).map(|(c, _)| c).collect();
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
        println!("  {:<44} {:>9} {:>11} {:>9} {:>24} {:>6} {:>7}", "call", "EVM gas", "Cairo steps", "L2 gas", "code / OS / data", "writes", "limit");
        for c in &s.costs {
            let (g, writes) = row(c);
            let label: String = if c.label.chars().count() > 44 { c.label.chars().take(41).collect::<String>() + "..." } else { c.label.clone() };
            let pct = 100.0 * g.total() as f64 / cost::MAX_EXECUTE_GAS as f64;
            println!(
                "  {label:<44} {:>9} {:>11} {:>9} {:>24} {:>6} {:>6.2}%{}",
                c.evm_gas.map(|g| g.to_string()).unwrap_or_default(),
                c.usage.steps,
                fmt_gas(g.total()),
                format!("{} / {} / {}", fmt_gas(g.code), fmt_gas(g.os), fmt_gas(g.data)),
                writes,
                pct,
                if c.ok { "" } else { "  (reverts)" }
            );
            for (f, n) in &c.profile {
                let f = f.rsplit("::").take(2).collect::<Vec<_>>().into_iter().rev().collect::<Vec<_>>().join("::");
                println!("      {:>8} steps  {f}", n);
            }
            let sys: Vec<String> = c.usage.syscalls.iter().map(|(k, n)| format!("{k}={n}")).collect();
            let _ = writeln!(
                table,
                "{},\"{}\",{},{},{},{},{},{},{},{},\"{}\"",
                sc.path.file_stem().unwrap_or_default().to_string_lossy(),
                c.label.replace('"', "'"),
                c.ok,
                c.evm_gas.unwrap_or(0),
                c.usage.steps,
                g.total(),
                g.code,
                g.os,
                g.data,
                writes,
                sys.join(" ")
            );
        }
        if native.is_empty() {
            native = s.native.clone();
        }
        println!();
    }
    println!("{}", "Native Cairo baselines (same runner, same pricing)".if_supports_color(Stdout, |t| t.bold().to_string()));
    for c in &native {
        let (g, writes) = row(c);
        println!("  {:<44} {:>9} {:>11} {:>9} {:>24} {:>6}", c.label, "", c.usage.steps, fmt_gas(g.total()), format!("{} / {} / {}", fmt_gas(g.code), fmt_gas(g.os), fmt_gas(g.data)), writes);
        let _ = writeln!(table, "native,\"{}\",true,0,{},{},{},{},{},{},\"\"", c.label, c.usage.steps, g.total(), g.code, g.os, g.data, writes);
    }
    if let Some(p) = csv {
        std::fs::write(p, table)?;
        ui::ok(&format!("per-call table written to {}", ui::tilde(p)));
    }
    if !over.is_empty() {
        ui::error(&format!(
            "{} class(es) exceed Starknet's {}-felt CASM limit and cannot be declared: {}",
            over.len(),
            cost::MAX_BYTECODE_FELTS,
            over.join(", ")
        ));
    }
    Ok(over.is_empty())
}
