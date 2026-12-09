//! Cairo steps of runtime library code, for comparing implementations:
//! `cargo run -p hd-cairo --example rt_steps -- <bench.cairo> [filter]`.
//!
//! Compiles the runtime with `bench.cairo` as module `bench` (which can
//! `use super::rt;`) and runs every `pub fn bench_*()` in it (no arguments)
//! whose name contains `filter`, printing the steps each takes (the call
//! overhead included), its builtin instances and their L2 gas at Starknet
//! v0.14.5 prices (see crates/hyperdrive/src/cost.rs). Write each bench to
//! consume its results (e.g. return or assert on them) so they are not
//! optimised away, and mark it `#[test]` if nothing else reaches it (the
//! program keeps only what tests and contracts reach).
//! `PROFILE=N` also lists each bench's N most expensive functions by steps.
use cairo_lang_runner::{ProfilingInfoCollectionConfig, SierraCasmRunner, StarknetState};

/// L2 gas per builtin instance (cost.rs, Starknet v0.14.5).
fn builtin_gas(name: &str) -> u64 {
    match name {
        "range_check" => 70,
        "range_check96" => 56,
        "keccak" => 136_189,
        "pedersen" => 4_050,
        "bitwise" => 583,
        "ec_op" => 4_085,
        "poseidon" => 491,
        "add_mod" => 230,
        "mul_mod" => 604,
        _ => 0,
    }
}

fn main() -> anyhow::Result<()> {
    let a: Vec<String> = std::env::args().collect();
    let bench = std::fs::read_to_string(&a[1])?;
    let filter = a.get(2).cloned().unwrap_or_default();
    let profile: usize = std::env::var("PROFILE").ok().and_then(|p| p.parse().ok()).unwrap_or(0);
    let corelib = hd_cairo::toolchain::ensure_corelib(&mut |_, _| {})?;
    let mut files: Vec<(String, String)> =
        hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    files.push(("bench.cairo".into(), bench));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(false)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push((
        "lib.cairo".into(),
        "pub mod rt;\npub mod registry;\npub mod value_token;\npub mod precompiles;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\npub mod bench;\n".into(),
    ));
    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd_rt_steps-{}", std::process::id()));
    hd_cairo::Project { name: "hd_out".into(), files }.write(&dir)?;
    let compiled = hd_cairo::compile(&dir, &corelib)?;
    let _ = std::fs::remove_dir_all(&dir);
    let runner = SierraCasmRunner::new(
        compiled.program.clone(),
        Some(compiled.metadata_config()),
        compiled.contracts_info.clone(),
        (profile > 0).then(ProfilingInfoCollectionConfig::default),
    )
    .map_err(|e| anyhow::anyhow!("{e}"))?;
    let mut fns: Vec<_> = compiled
        .program
        .funcs
        .iter()
        .filter(|f| f.id.to_string().contains("::bench::bench_") && f.id.to_string().contains(filter.as_str()))
        .cloned()
        .collect();
    fns.sort_by_key(|f| f.id.to_string());
    let mut entries: Vec<(usize, String)> = compiled.program.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
    entries.sort();
    for f in fns {
        // Functions the compiler outlined from a bench (loops) take arguments: skip them.
        let r = match runner.run_function_with_starknet_context(&f, vec![], Some(10_000_000_000), StarknetState::default()) {
            Ok(r) => r,
            Err(e) => {
                if std::env::var_os("VERBOSE").is_some() {
                    eprintln!("{}: {e}", f.id);
                }
                continue;
            }
        };
        let ok = matches!(r.value, cairo_lang_runner::RunResultValue::Success(_));
        let res = &r.used_resources.basic_resources;
        let mut gas = res.n_steps as u64 * 100;
        let mut b = String::new();
        let mut bl: Vec<_> = res.builtin_instance_counter.iter().filter(|(_, n)| **n > 0).collect();
        bl.sort_by_key(|(k, _)| k.to_str());
        for (k, n) in bl {
            gas += builtin_gas(k.to_str()) * *n as u64;
            b.push_str(&format!(" {}={}", k.to_str(), n));
        }
        let sys: Vec<String> = r.used_resources.syscalls.iter().map(|(k, n)| format!("{k}={n}")).collect();
        println!(
            "{:9} steps {:>12} L2 gas (code){}{}  {}{}",
            res.n_steps,
            gas,
            b,
            if sys.is_empty() { String::new() } else { format!(" syscalls: {}", sys.join(" ")) },
            f.id,
            if ok { "" } else { "  (panicked)" }
        );
        if let Some(info) = r.profiling_info {
            let mut by_fn: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
            for (idx, w) in info.sierra_statement_weights.iter_sorted_by_key(|(k, _)| k.0) {
                let i = entries.partition_point(|(e, _)| *e <= idx.0);
                let name = if i == 0 { "?".to_string() } else { entries[i - 1].1.clone() };
                *by_fn.entry(name).or_default() += *w;
            }
            let mut v: Vec<_> = by_fn.into_iter().collect();
            v.sort_by(|a, b| b.1.cmp(&a.1));
            for (name, n) in v.into_iter().take(profile) {
                println!("      {n:9} steps  {name}");
            }
        }
    }
    Ok(())
}
