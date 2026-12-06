//! Cairo steps of runtime library code, for comparing implementations:
//! `cargo run -p hd-cairo --example rt_steps -- <bench.cairo>`.
//!
//! Compiles the runtime with `bench.cairo` as module `bench` (which can
//! `use super::rt;`) and runs every `pub fn bench_*()` in it (no arguments),
//! printing the steps each takes, the call overhead included. Write each
//! bench to consume its results (e.g. return them) so they are not
//! optimised away.
use cairo_lang_runner::{SierraCasmRunner, StarknetState};

fn main() -> anyhow::Result<()> {
    let a: Vec<String> = std::env::args().collect();
    let bench = std::fs::read_to_string(&a[1])?;
    let corelib = hd_cairo::toolchain::ensure_corelib(&mut |_, _| {})?;
    let mut files: Vec<(String, String)> =
        hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    files.push(("bench.cairo".into(), bench));
    files.push((
        "lib.cairo".into(),
        "pub mod rt;\npub mod registry;\npub mod value_token;\npub mod precompiles;\npub mod bench;\n".into(),
    ));
    let dir = std::env::temp_dir().join("hd_rt_steps");
    hd_cairo::Project { name: "hd_out".into(), files }.write(&dir)?;
    let compiled = hd_cairo::compile(&dir, &corelib)?;
    let runner = SierraCasmRunner::new(
        compiled.program.clone(),
        Some(compiled.metadata_config()),
        compiled.contracts_info.clone(),
        None,
    )
    .map_err(|e| anyhow::anyhow!("{e}"))?;
    let mut fns: Vec<_> = compiled
        .program
        .funcs
        .iter()
        .filter(|f| f.id.to_string().contains("::bench::bench_"))
        .cloned()
        .collect();
    fns.sort_by_key(|f| f.id.to_string());
    for f in fns {
        // Functions the compiler outlined from a bench (loops) take arguments: skip them.
        let r = match runner.run_function_with_starknet_context(&f, vec![], Some(1_000_000_000), StarknetState::default()) {
            Ok(r) => r,
            Err(_) => continue,
        };
        let ok = matches!(r.value, cairo_lang_runner::RunResultValue::Success(_));
        println!("{:8} steps  {}{}", r.used_resources.basic_resources.n_steps, f.id, if ok { "" } else { "  (panicked)" });
    }
    Ok(())
}
