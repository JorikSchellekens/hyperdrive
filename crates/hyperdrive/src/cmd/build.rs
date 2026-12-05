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
    // Adapter classes of native links (declared, never deployed).
    for (link, _) in &b.adapters {
        let ident = hd_lower::adapter::ident(link);
        let path = format!("hd_out::adapter_{}::{ident}", link.to_lowercase());
        let art = hd_cairo::contract_class(&b.out_dir.join("cairo"), &b.corelib, &path)?;
        std::fs::write(b.out_dir.join(format!("{ident}.contract_class.json")), &art.sierra_json)?;
        std::fs::write(b.out_dir.join(format!("{ident}.compiled_contract_class.json")), &art.casm_json)?;
        ui::row("adapter", link, &ui::tilde(&b.out_dir.join(format!("{ident}.contract_class.json"))));
    }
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
    ui::hint("constructor calldata: [registry_address, n, len, 16-byte chunks of the ABI-encoded args..., 0] (n = 1 + chunks)");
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
                "link {name}: as the registry admin call link({}, {n}), declare {} and call set_adapter({}, <its class hash>)",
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
    Ok(())
}

/// The environment assumptions this build relies on: the hypotheses of the
/// correctness statement in SPEC.md section 5.
pub(crate) fn assumptions_md(b: &pipeline::Built) -> String {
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
        "- A-ALIAS: contracts are registered with the HdRegistry passed to their constructor, and an unregistered account's low 160 bits are not a registered alias. Registered addresses never share an alias (proved: RegistryProof.alias_injective)."
    );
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
    let _ = writeln!(s, "\nTrusted: solc, the Yul parser, the Cairo printer, the Cairo compiler, the runtime library, the Starknet OS.");
    s
}
