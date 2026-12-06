//! `hyperdrive doctor`: show (and repair) the toolchain, and say what the
//! current directory needs.

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use anyhow::Result;

use crate::ui;

/// The first line of `<tool> --version`, if the tool runs.
fn version_of(tool: &str) -> Option<String> {
    let out = Command::new(tool).arg("--version").output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").trim().to_string())
}

fn dir_size(p: &Path) -> u64 {
    let Ok(meta) = std::fs::symlink_metadata(p) else { return 0 };
    if meta.is_file() {
        return meta.len();
    }
    std::fs::read_dir(p).map(|es| es.flatten().map(|e| dir_size(&e.path())).sum()).unwrap_or(0)
}

fn mb(bytes: u64) -> String {
    format!("{:.1} MB", bytes as f64 / 1e6)
}

pub fn run(solc_version: &str) -> Result<()> {
    ui::header(&format!("hyperdrive {}", env!("CARGO_PKG_VERSION")));
    let home = hd_solc::home()?;
    let need_solc = hd_solc::find(solc_version)?.is_none();
    let need_corelib = hd_cairo::toolchain::find_corelib()?.is_none();
    eprintln!();
    if need_solc || need_corelib {
        let mut what = Vec::new();
        if need_solc {
            what.push(format!("solc {solc_version}"));
        }
        if need_corelib {
            what.push(format!("the Cairo {} corelib", hd_cairo::toolchain::CAIRO_VERSION));
        }
        ui::step("Missing", &format!("{}; fetching into {} (one time, checksum-verified)", what.join(" and "), ui::tilde(&home)));
    }

    eprintln!("required (fetched automatically into {}):", ui::tilde(&home));
    let t = Instant::now();
    let solc = crate::project::solc(solc_version)?;
    let fetched = if need_solc { format!(", fetched now in {:.1}s ({})", t.elapsed().as_secs_f64(), mb(dir_size(&solc.path))) } else { String::new() };
    ui::row("solc", &solc.version, &format!("{}{fetched}", ui::tilde(&solc.path)));
    let t = Instant::now();
    let corelib = crate::pipeline::corelib()?;
    let fetched = if need_corelib { format!(", fetched now in {:.1}s ({} unpacked)", t.elapsed().as_secs_f64(), mb(dir_size(&corelib))) } else { String::new() };
    ui::row("cairo", hd_cairo::toolchain::CAIRO_VERSION, &format!("compiler built in; corelib {}{fetched}", ui::tilde(&corelib)));
    ui::row("revm", "built in", "reference EVM for `diff`, `test` and `bench`");

    eprintln!("optional:");
    match version_of("forge") {
        Some(v) => ui::row("forge", v.split_whitespace().nth(1).unwrap_or("?"), "`hyperdrive test --compare` also runs your tests on forge"),
        None => ui::row("forge", "missing", "only for `hyperdrive test --compare`; install: curl -L https://foundry.paradigm.xyz | bash"),
    }
    match version_of("lean") {
        Some(text) => {
            let version = text.split_whitespace().nth(2).unwrap_or("?").trim_end_matches(',').to_string();
            ui::row("lean", &version, "used by `hyperdrive prove`");
        }
        None => ui::row("lean", "missing", "only for `hyperdrive prove`; install elan: https://github.com/leanprover/elan"),
    }

    // What this directory needs.
    let cwd = std::env::current_dir()?;
    eprintln!("this directory ({}):", ui::tilde(&cwd));
    let foundry = cwd.join("foundry.toml").exists();
    let hd = cwd.join(hd_check::config::FILE).exists();
    ui::row("foundry", if foundry { "yes" } else { "no" }, if foundry { "src/, test/, libs and remappings are read from foundry.toml" } else { "" });
    ui::row(
        "config",
        if hd { "yes" } else { "missing" },
        if hd { "hyperdrive.toml: acknowledgements and links" } else { "run `hyperdrive init` to add hyperdrive.toml" },
    );
    if foundry {
        let f = crate::project::Foundry::read(&cwd);
        let own = f.libs.iter().any(|l| cwd.join(l).join("forge-std").is_dir());
        ui::row(
            "forge-std",
            if own { "yes" } else { "built in" },
            if own { "the project's own (lib/forge-std)" } else { "none in lib/: `hyperdrive test` uses its minimal forge-std" },
        );
    }

    eprintln!();
    ui::ok("toolchain ready");
    if !hd && !foundry {
        ui::hint("start a project with `hyperdrive init my-project`, or `hyperdrive init` inside a Foundry project");
    }
    Ok(())
}
