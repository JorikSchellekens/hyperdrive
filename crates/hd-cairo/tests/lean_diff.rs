//! Differential check of the Lean runtime models (proofs/Hyperdrive/Word.lean,
//! Memory.lean) against the Cairo runtime (runtime/rt): `hddiff runtime`
//! prints inputs with the outputs the Lean models give; `CHECK` runs them on
//! the Cairo VM through the real `rt::word` and `rt::memory`.
//!
//! Needs `lake` and `hyperdrive doctor`; without `lake` the test says so
//! and passes, unless `HD_REQUIRE_LEAN` is set. `HD_LEAN_DIFF_RT_N` sets
//! the cases per function (default 500), `HD_LEAN_DIFF_SEED` the seed.

use std::path::PathBuf;
use std::process::Command;

use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use hd_cairo::{Project, compile, toolchain};
use starknet_types_core::felt::Felt;

fn hddiff() -> Option<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    match Command::new("lake").args(["build", "hddiff"]).current_dir(&dir).output() {
        Ok(o) if o.status.success() => Some(dir.join(".lake/build/bin/hddiff")),
        Ok(o) => panic!("lake build hddiff failed:\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)),
        Err(_) if std::env::var_os("HD_REQUIRE_LEAN").is_none() => {
            eprintln!("lean_diff: `lake` not found, Lean differential check skipped");
            None
        }
        Err(e) => panic!("running lake: {e}"),
    }
}

/// Runs the records `hddiff runtime` prints (proofs/Diff.lean: tag 0 a word
/// function case, tag 1 a memory store/load sequence) through the runtime;
/// returns the ids of the cases whose result differs from the Lean model's.
/// To check another model, add a record kind here and a suite in Diff.lean.
const CHECK: &str = r#"use super::rt;

fn num(ref d: Span<felt252>) -> u32 {
    (*d.pop_front().unwrap()).try_into().unwrap()
}

fn word(ref d: Span<felt252>) -> u256 {
    let low: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    let high: u128 = (*d.pop_front().unwrap()).try_into().unwrap();
    u256 { low, high }
}

fn op(o: u32, x: u256, y: u256, z: u256) -> u256 {
    if o == 0 { rt::word::sdiv(x, y) }
    else if o == 1 { rt::word::smod(x, y) }
    else if o == 2 { rt::word::slt(x, y) }
    else if o == 3 { rt::word::shl(x, y) }
    else if o == 4 { rt::word::shr(x, y) }
    else if o == 5 { rt::word::sar(x, y) }
    else if o == 6 { rt::word::byte(x, y) }
    else if o == 7 { rt::word::addmod(x, y, z) }
    else if o == 8 { rt::word::exp(x, y) }
    else if o == 9 { rt::word::signextend(x, y) }
    else if o == 10 { rt::word::not(x) }
    else if o == 11 { rt::word::iszero(x) }
    else if o == 12 { rt::word::sub(x, y) }
    else { core::panic_with_felt252('lean_diff: bad op') }
}

#[inline(never)]
pub fn check(mut d: Span<felt252>) -> Array<felt252> {
    let mut bad: Array<felt252> = array![];
    while let Some(tag) = d.pop_front() {
        if *tag == 0 {
            let o = num(ref d);
            let x = word(ref d);
            let y = word(ref d);
            let z = word(ref d);
            let e = word(ref d);
            let id = *d.pop_front().unwrap();
            if op(o, x, y, z) != e {
                bad.append(id);
            }
        } else {
            let mut m = rt::memory::new();
            let k = num(ref d);
            for _ in 0..k {
                let kind = num(ref d);
                let off = num(ref d);
                let v = word(ref d);
                if kind == 0 {
                    rt::memory::store(ref m, off, v);
                } else {
                    rt::memory::store_byte(ref m, off, v.low.try_into().unwrap());
                }
            };
            let l = num(ref d);
            for _ in 0..l {
                let off = num(ref d);
                let e = word(ref d);
                let id = *d.pop_front().unwrap();
                if rt::memory::load(ref m, off) != e {
                    bad.append(id);
                }
            };
        }
    };
    bad
}

#[test]
fn keep() {
    let _ = check(array![].span());
}
"#;

#[test]
fn runtime_matches_lean() {
    let Some(exe) = hddiff() else { return };
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let n: u64 = std::env::var("HD_LEAN_DIFF_RT_N").ok().and_then(|s| s.parse().ok()).unwrap_or(500);
    let seed: u64 = std::env::var("HD_LEAN_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let t0 = std::time::Instant::now();
    let out = Command::new(&exe).args(["runtime", &seed.to_string(), &n.to_string()]).output().unwrap();
    assert!(out.status.success(), "hddiff runtime failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lines = text.lines();
    let cases: usize = lines.next().unwrap().parse().unwrap();
    let data: Vec<Arg> =
        lines.next().unwrap_or("").split_whitespace().map(|t| Arg::Value(Felt::from_dec_str(t).unwrap())).collect();

    let mut files: Vec<(String, String)> =
        hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(true)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("diff.cairo".into(), CHECK.into()));
    files.push(("lib.cairo".into(), "pub mod rt;\npub mod slot_trace;\npub mod addr_mode;\npub mod libs;\npub mod diff;\n".into()));
    let dir = std::env::temp_dir().join("hd-lean-diff");
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_test".into(), files }.write(&dir).unwrap();
    let compiled = compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let t1 = t0.elapsed();

    let func = compiled
        .program
        .funcs
        .iter()
        .find(|f| f.id.debug_name.as_deref() == Some("hd_test::diff::check"))
        .cloned()
        .expect("check in the Sierra program");
    let runner =
        SierraCasmRunner::new(compiled.program.clone(), Some(compiled.metadata_config()), compiled.contracts_info.clone(), None)
            .unwrap();
    let (mut hp, ctx) = runner
        .prepare_starknet_context(&func, vec![Arg::Array(data)], Some(usize::MAX / 4), StarknetState::default())
        .unwrap();
    let res = runner.run_function_with_prepared_starknet_context(&func, &mut hp, ctx).unwrap();
    eprintln!(
        "lean_diff: {cases} runtime cases (seed {seed}), generate + compile {:.1}s, run {:.1}s",
        t1.as_secs_f64(),
        (t0.elapsed() - t1).as_secs_f64()
    );
    let bad: Vec<Felt> = match res.value {
        RunResultValue::Success(v) => {
            let [start, end] = v.as_slice() else { panic!("unexpected return shape {v:?}") };
            let s: usize = start.to_string().parse().unwrap();
            let e: usize = end.to_string().parse().unwrap();
            (s..e).map(|i| res.memory[i].unwrap_or_default()).collect()
        }
        RunResultValue::Panic(p) => panic!("check panicked: {p:?}"),
    };
    assert!(bad.is_empty(), "the Cairo runtime and the Lean model disagree on cases {bad:?} (see `hddiff runtime {seed} {n}`)");
}
