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
    let t = Instant::now();
    let b = pipeline::lower(file, opts, false, false)?;
    let contract_path = format!("hd_out::{}::{}", b.lowered.module, b.lowered.name.replace('$', "_S"));
    let art = hd_cairo::contract_class(&b.out_dir.join("cairo"), &b.corelib, &contract_path)?;
    ui::step(
        "Compiled",
        &format!("Sierra ({} felts) and CASM ({} words) with Cairo {}", art.sierra_len, art.casm_len, hd_cairo::toolchain::CAIRO_VERSION),
    );

    let name = &b.unit.contract.name;
    let sierra = b.out_dir.join(format!("{name}.contract_class.json"));
    let casm = b.out_dir.join(format!("{name}.compiled_contract_class.json"));
    std::fs::write(&sierra, &art.sierra_json)?;
    std::fs::write(&casm, &art.casm_json)?;
    // The alias registry class, deployed once per network.
    let reg = hd_cairo::contract_class(&b.out_dir.join("cairo"), &b.corelib, "hd_out::registry::HdRegistry")?;
    let reg_path = b.out_dir.join("HdRegistry.contract_class.json");
    std::fs::write(&reg_path, &reg.sierra_json)?;
    std::fs::write(b.out_dir.join("HdRegistry.compiled_contract_class.json"), &reg.casm_json)?;
    let assumptions = b.out_dir.join("ASSUMPTIONS.md");
    std::fs::write(&assumptions, assumptions_md(&b))?;

    ui::step("Finished", &format!("{name} in {:.1}s", t.elapsed().as_secs_f64()));
    eprintln!();
    ui::row("class", "sierra", &ui::tilde(&sierra));
    ui::row("", "casm", &ui::tilde(&casm));
    ui::row("", "registry", &ui::tilde(&reg_path));
    ui::row("cairo", "source", &ui::tilde(&b.out_dir.join("cairo")));
    ui::row("proof", "hypotheses", &ui::tilde(&assumptions));
    eprintln!();
    ui::hint("constructor calldata: [registry_address, len, 16-byte chunks of the ABI-encoded args...]");
    ui::hint(&format!("try it locally: hyperdrive run {} \"<function>(<args>)\"", file.display()));
    Ok(())
}

/// The environment assumptions this build relies on: the hypotheses of the
/// correctness statement in SPEC.md section 5.
fn assumptions_md(b: &pipeline::Built) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "# {}: environment assumptions\n", b.unit.contract.name);
    let _ = writeln!(
        s,
        "The compiled class behaves like solc's Yul for `{}` (excluding gas) under these assumptions.\n",
        b.unit.contract.name
    );
    let _ = writeln!(s, "- A-STORAGE-HASH: hyperdrive's storage slot hash has no collisions on reachable slots (HD0120).");
    let _ = writeln!(
        s,
        "- A-ALIAS: no two Starknet addresses share a 160-bit alias; contracts are registered with the HdRegistry passed to their constructor."
    );
    let mut seen = std::collections::BTreeSet::new();
    for f in &b.report.findings {
        if f.code.tier == Tier::Mapped && seen.insert(f.code.code) {
            let _ = writeln!(s, "- {} (mapped): {}", f.code.code, f.code.title);
        }
    }
    for f in &b.report.findings {
        if let Some(why) = &f.acknowledged {
            if seen.insert(f.code.code) {
                let _ = writeln!(s, "- {} (acknowledged divergence): {} - \"{why}\"", f.code.code, f.code.title);
            }
        }
    }
    let _ = writeln!(s, "\nTrusted: solc, the Yul parser, the Cairo printer, the Cairo compiler, the runtime library, the Starknet OS.");
    s
}
