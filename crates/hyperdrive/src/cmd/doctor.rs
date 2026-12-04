//! `hyperdrive doctor`: show (and repair) the toolchain.

use std::process::Command;

use anyhow::Result;

use crate::ui;

pub fn run(solc_version: &str) -> Result<()> {
    ui::header(&format!("hyperdrive {}", env!("CARGO_PKG_VERSION")));
    eprintln!();

    let solc = crate::project::solc(solc_version)?;
    ui::row("solc", &solc.version, &ui::tilde(&solc.path));
    let corelib = crate::pipeline::corelib()?;
    ui::row("cairo", hd_cairo::toolchain::CAIRO_VERSION, &format!("compiler built in; corelib {}", ui::tilde(&corelib)));
    ui::row("revm", "43", "built in; reference EVM for `diff` and `test`");

    match Command::new("lean").arg("--version").output() {
        Ok(out) if out.status.success() => {
            let text = String::from_utf8_lossy(&out.stdout);
            let version = text.split_whitespace().nth(2).unwrap_or("?").trim_end_matches(',');
            ui::row("lean", version, "used by `hyperdrive prove` (optional)");
        }
        _ => ui::row("lean", "missing", "optional: install elan to run `hyperdrive prove`"),
    }

    eprintln!();
    ui::ok("toolchain ready");
    Ok(())
}
