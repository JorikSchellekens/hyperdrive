//! `hyperdrive test`: run every scenario file differentially against revm.
//!
//! A scenario `Name.scenario` sits next to `Name.sol`:
//!
//! ```text
//! # comments and blank lines are ignored
//! deploy "Hyper", "HYP", 1000000      # the main contract (optional line)
//! deploy Vault(token) as vault        # any contract of the file, named
//! from alice                          # default sender (optional line)
//! transfer(bob, 100)                  # call the last deployed instance
//! bob: token.transfer(vault, 30)      # explicit sender and instance
//! deposit{value: 1 ether}()           # attach value (wei, gwei, ether)
//! deploy Feed() at FEED               # place at a [links] address
//! erin: deposit{value: 5}()           # erin signs with an Ethereum key
//! ```
//!
//! Besides returns, reverts and events, the final storage of every
//! instance and the value balance of every account and instance are
//! compared with the EVM.
//!
//! Each scenario runs on solc's optimized and unoptimized Yul, so both the
//! inlined and the function-heavy shapes of the lowering are exercised.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result, bail};
use owo_colors::{OwoColorize, Stream::Stdout};

use super::run::{self, RunArgs};
use crate::project::Options;
use crate::ui;

pub struct Scenario {
    pub path: PathBuf,
    pub sol: PathBuf,
    pub steps: Vec<String>,
}

pub fn parse(path: &Path) -> Result<Scenario> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let sol = path.with_extension("sol");
    if !sol.exists() {
        bail!("{} has no matching {}", path.display(), sol.display());
    }
    let steps = text.lines().map(|l| strip_comment(l).trim().to_string()).filter(|l| !l.is_empty()).collect();
    Ok(Scenario { path: path.to_path_buf(), sol, steps })
}

/// Remove a `#` comment that is not inside a string literal.
fn strip_comment(line: &str) -> &str {
    let mut quote = false;
    for (i, c) in line.char_indices() {
        match c {
            '"' => quote = !quote,
            '#' if !quote => return &line[..i],
            _ => {}
        }
    }
    line
}

pub fn find(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let roots = if paths.is_empty() { vec![PathBuf::from(".")] } else { paths.to_vec() };
    for root in roots {
        if root.is_file() {
            out.push(if root.extension().is_some_and(|e| e == "sol") { root.with_extension("scenario") } else { root });
            continue;
        }
        let mut stack = vec![root];
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).with_context(|| format!("reading {}", dir.display()))? {
                let p = entry?.path();
                let skip = p.file_name().is_some_and(|n| n == "out" || n == "lib" || n == "node_modules" || n.to_string_lossy().starts_with('.'));
                if p.is_dir() && !skip {
                    stack.push(p);
                } else if p.extension().is_some_and(|e| e == "scenario") {
                    out.push(p);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

/// 1-based line of the scenario's `index`-th step.
fn line_of(path: &Path, index: usize) -> Option<usize> {
    let text = std::fs::read_to_string(path).ok()?;
    text.lines().enumerate().filter(|(_, l)| !strip_comment(l).trim().is_empty()).nth(index).map(|(n, _)| n + 1)
}

/// One scenario on one Yul flavour.
struct Job {
    sc: usize,
    unoptimized: bool,
}

struct Done {
    result: Result<run::Stats>,
    /// Mismatch details the run printed (captured, so parallel runs do not interleave).
    log: String,
    secs: f64,
}

/// Default parallelism: scenarios compile and run independently; each
/// compile holds a Cairo database in memory, so stay well below the core count.
fn default_jobs() -> usize {
    std::thread::available_parallelism().map(|n| n.get() / 2).unwrap_or(1).clamp(1, 4)
}

/// `hyperdrive test`: scenarios (`*.scenario`, on Cairo and the EVM) and
/// Foundry tests (`*.t.sol`, on Cairo; see cmd::forge) under `paths`.
pub fn run_all(paths: &[PathBuf], args: &super::forge::Args, jobs: Option<usize>) -> Result<bool> {
    let roots = if paths.is_empty() { vec![PathBuf::from(".")] } else { paths.to_vec() };
    if let Some(missing) = roots.iter().find(|p| !p.exists()) {
        bail!("cannot open {}: no such file or directory", missing.display());
    }
    let scenario_roots: Vec<PathBuf> = roots.iter().filter(|p| !super::forge::is_test_file(p)).cloned().collect();
    let scenarios = if scenario_roots.is_empty() { Vec::new() } else { find(&scenario_roots)? };
    let forge_files = super::forge::find(&roots)?;
    if scenarios.is_empty() && forge_files.is_empty() {
        bail!(
            "no tests found in {}: write Foundry tests in test/*.t.sol, or a Name.scenario next to Name.sol (see `hyperdrive test --help`)",
            roots.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join(", ")
        );
    }
    let mut ok = true;
    let mut doc = serde_json::Map::new();
    if !scenarios.is_empty() {
        let (pass, results) = run(&scenarios, args.solc, args.json, jobs)?;
        ok &= pass;
        doc.insert("scenarios".into(), serde_json::Value::Array(results));
    }
    if !forge_files.is_empty() {
        let suites = super::forge::run(&forge_files, args)?;
        if args.json {
            ok &= suites.iter().all(|s| s.tests.iter().all(|t| t.status != super::forge::Status::Fail));
        } else {
            ok &= super::forge::summary(&suites, args.compare);
        }
        doc.insert("foundry".into(), super::forge::suites_json(&suites));
    }
    if args.json {
        doc.insert("ok".into(), ok.into());
        println!("{}", serde_json::to_string_pretty(&serde_json::Value::Object(doc))?);
    }
    Ok(ok)
}

/// Run scenario files on both Yul shapes, `jobs` at a time, printing in
/// input order. Returns whether all matched, and one JSON record per run.
pub fn run(files: &[PathBuf], solc: &str, json: bool, jobs: Option<usize>) -> Result<(bool, Vec<serde_json::Value>)> {
    let scenarios = files.iter().map(|f| parse(f)).collect::<Result<Vec<_>>>()?;
    let work: Vec<Job> = (0..scenarios.len()).flat_map(|sc| [false, true].map(|unoptimized| Job { sc, unoptimized })).collect();
    let jobs = jobs.unwrap_or_else(default_jobs).max(1).min(work.len().max(1));
    let mut records = Vec::new();
    ui::set_quiet(true);
    let start = Instant::now();
    let (mut passed, mut failed) = (0, 0);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (tx, rx) = std::sync::mpsc::channel::<(usize, Done)>();
    std::thread::scope(|s| -> Result<()> {
        for _ in 0..jobs {
            let tx = tx.clone();
            let (work, scenarios, next) = (&work, &scenarios, &next);
            std::thread::Builder::new().stack_size(crate::STACK).spawn_scoped(s, move || {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(job) = work.get(i) else { break };
                    let sc = &scenarios[job.sc];
                    let opts = Options { solc, contract: None, unoptimized: job.unoptimized };
                    let args = RunArgs { ctor_args: "", from: "alice", steps: &sc.steps, diff: true, quiet: true, bench: false, profile: 0, typed: !job.unoptimized };
                    let t = Instant::now();
                    let (result, log) = ui::capture(|| run::execute(&sc.sol, &opts, &args));
                    if tx.send((i, Done { result, log, secs: t.elapsed().as_secs_f64() })).is_err() {
                        break;
                    }
                }
            })?;
        }
        drop(tx);
        // Print in a fixed order, whatever order the jobs finish in.
        let mut pending = std::collections::BTreeMap::new();
        let mut shown = 0;
        for (i, done) in rx {
            pending.insert(i, done);
            while let Some(done) = pending.remove(&shown) {
                let job = &work[shown];
                let sc = &scenarios[job.sc];
                let label = format!("{} ({})", ui::tilde(&sc.path), if job.unoptimized { "unoptimized Yul" } else { "optimized Yul" });
                let fail = "FAIL".if_supports_color(Stdout, |t| t.red().bold().to_string()).to_string();
                let mut rec = serde_json::json!({ "scenario": sc.path.display().to_string(), "yul": if job.unoptimized { "unoptimized" } else { "optimized" }, "secs": done.secs });
                match &done.result {
                    Ok(s) if s.mismatches == 0 => {
                        passed += 1;
                        rec["status"] = "pass".into();
                        rec["calls"] = s.calls.into();
                        rec["slots"] = s.slots.into();
                        rec["evm_gas"] = s.evm_gas.into();
                        rec["cairo_steps"] = s.cairo_steps.into();
                        if !json {
                            println!(
                                "{} {label}  {}",
                                "pass".if_supports_color(Stdout, |t| t.green().bold().to_string()),
                                format!(
                                    "{} calls, {} slots, EVM gas {}, Cairo steps {}{}, {:.1}s",
                                    s.calls,
                                    s.slots,
                                    s.evm_gas,
                                    s.cairo_steps,
                                    s.mod_ops_note(),
                                    done.secs
                                )
                                .if_supports_color(Stdout, |t| t.dimmed())
                            );
                        }
                    }
                    Ok(s) => {
                        failed += 1;
                        rec["status"] = "fail".into();
                        rec["mismatches"] = s.mismatches.into();
                        if !json {
                            println!("{fail} {label}  {} mismatch(es)", s.mismatches);
                        }
                    }
                    Err(e) => {
                        failed += 1;
                        rec["status"] = "fail".into();
                        rec["error"] = format!("{e:#}").into();
                        if !json {
                            // A bad step points at its scenario line.
                            match e.downcast_ref::<crate::validate::StepError>() {
                                Some(se) => {
                                    let at = se.index.and_then(|i| line_of(&sc.path, i)).map(|l| format!("{}:{l}", ui::tilde(&sc.path)));
                                    println!("{fail} {label}\n  {}: {:#}", at.unwrap_or_else(|| ui::tilde(&sc.path)), se.error);
                                    println!("    {}", se.step);
                                }
                                None => println!("{fail} {label}  {e:#}"),
                            }
                        }
                    }
                }
                if json {
                    eprint!("{}", done.log);
                } else {
                    print!("{}", done.log);
                }
                shown += 1;
                records.push(rec);
            }
        }
        Ok(())
    })?;
    ui::set_quiet(false);
    if !json {
        eprintln!();
        let summary = format!("{passed} passed, {failed} failed in {:.1}s ({jobs} in parallel)", start.elapsed().as_secs_f64());
        if failed == 0 {
            ui::ok(&format!("{summary}: Cairo matches the EVM on every scenario"));
        } else {
            ui::error(&summary);
            ui::hint("rerun one with `hyperdrive diff <file.sol> ...` to see every call");
        }
    }
    Ok((failed == 0, records))
}
