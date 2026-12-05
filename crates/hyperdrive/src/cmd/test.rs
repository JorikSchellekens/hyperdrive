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

pub fn run(paths: &[PathBuf], solc: &str) -> Result<bool> {
    let files = find(paths)?;
    if files.is_empty() {
        bail!("no .scenario files found; write one next to your contract (see `hyperdrive test --help`)");
    }
    ui::set_quiet(true);
    let start = Instant::now();
    let (mut passed, mut failed) = (0, 0);
    for f in &files {
        let sc = parse(f)?;
        for unoptimized in [false, true] {
            let opts = Options { solc, contract: None, unoptimized };
            let args = RunArgs { ctor_args: "", from: "alice", steps: &sc.steps, diff: true, quiet: true, bench: false, profile: 0 };
            let label = format!("{} ({})", ui::tilde(&sc.path), if unoptimized { "unoptimized Yul" } else { "optimized Yul" });
            let t = Instant::now();
            match run::execute(&sc.sol, &opts, &args) {
                Ok(s) if s.mismatches == 0 => {
                    passed += 1;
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
                            t.elapsed().as_secs_f64()
                        )
                        .if_supports_color(Stdout, |t| t.dimmed())
                    );
                }
                Ok(s) => {
                    failed += 1;
                    println!("{} {label}  {} mismatch(es)", "FAIL".if_supports_color(Stdout, |t| t.red().bold().to_string()), s.mismatches);
                }
                Err(e) => {
                    failed += 1;
                    println!("{} {label}  {e:#}", "FAIL".if_supports_color(Stdout, |t| t.red().bold().to_string()));
                }
            }
        }
    }
    ui::set_quiet(false);
    eprintln!();
    let summary = format!("{passed} passed, {failed} failed in {:.1}s", start.elapsed().as_secs_f64());
    if failed == 0 {
        ui::ok(&format!("{summary}: Cairo matches the EVM on every scenario"));
    } else {
        ui::error(&summary);
        ui::hint("rerun one with `hyperdrive diff <file.sol> ...` to see every call");
    }
    Ok(failed == 0)
}
