//! Differential check of the Lean final exponentiation transcriptions
//! (proofs/Hyperdrive/Precompiles/BnFinal.lean, BlsFinal.lean) against the
//! Cairo `final_exp` of runtime/rt/pairing.cairo (bn254) and
//! runtime/rt/bls.cairo (bls12-381), and bls12-381's `cyc_pow` on both of
//! its paths: `finaldiff <seed>` (proofs/FinalDiff.lean) prints inputs with
//! the Fp12 values the Lean twins compute (`compFinal`, `cycPowC`, proved
//! equal to the transcriptions in FinalComp.lean); `RUN` evaluates the same
//! inputs on the Cairo VM and returns the results, which must match.
//!
//! Mutation check: `finaldiff <seed> <mutant>` prints the results of a
//! deliberately wrong copy of the transcription (one changed step each);
//! every mutant must disagree with the Cairo results on some case.
//!
//! The runtime's `final_exp` and `cyc_pow` are private to their modules: the
//! test appends `diff_*` entry points to each module's text (`HOOK_BN`,
//! `HOOK_BLS`); the runtime itself is unchanged.
//!
//! Needs `lake` and `hyperdrive doctor`; without `lake` the test says so and
//! passes, unless `HD_REQUIRE_LEAN` is set. `HD_LEAN_DIFF_SEED` sets the seed
//! of the random inputs.

use std::path::{Path, PathBuf};
use std::process::Command;

use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use hd_cairo::{Project, compile, toolchain};
use starknet_types_core::felt::Felt;

const MUTANTS: [&str; 7] = ["bnWindow", "bnHard", "bnEasy", "blsSeg", "blsHard", "blsKdec", "blsFallback"];

fn finaldiff() -> Option<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    match Command::new("lake").args(["build", "finaldiff"]).current_dir(&dir).output() {
        Ok(o) if o.status.success() => Some(dir.join(".lake/build/bin/finaldiff")),
        Ok(o) => panic!("lake build finaldiff failed:\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)),
        Err(_) if std::env::var_os("HD_REQUIRE_LEAN").is_none() => {
            eprintln!("final_diff: `lake` not found, Lean differential check skipped");
            None
        }
        Err(e) => panic!("running lake: {e}"),
    }
}

/// Twelve u384 (c0.a, c0.b, ..., c5.b) as an F12, and back.
const F12_IO: &str = r#"
fn diff_f12(v: Span<u384>) -> F12 {
    BoxTrait::new(F12V {
        c0: F2 { a: *v.at(0), b: *v.at(1) }, c1: F2 { a: *v.at(2), b: *v.at(3) },
        c2: F2 { a: *v.at(4), b: *v.at(5) }, c3: F2 { a: *v.at(6), b: *v.at(7) },
        c4: F2 { a: *v.at(8), b: *v.at(9) }, c5: F2 { a: *v.at(10), b: *v.at(11) },
    })
}

fn diff_out(f: F12, ref out: Array<u384>) {
    let f = f.unbox();
    out.append(f.c0.a); out.append(f.c0.b); out.append(f.c1.a); out.append(f.c1.b);
    out.append(f.c2.a); out.append(f.c2.b); out.append(f.c3.a); out.append(f.c3.b);
    out.append(f.c4.a); out.append(f.c4.b); out.append(f.c5.a); out.append(f.c5.b);
}
"#;

/// Appended to rt/pairing.cairo.
const HOOK_BN: &str = r#"
pub fn diff_final(v: Span<u384>, ref out: Array<u384>) {
    diff_out(final_exp(diff_f12(v)), ref out);
}
"#;

/// Appended to rt/bls.cairo.
const HOOK_BLS: &str = r#"
pub fn diff_final(v: Span<u384>, ref out: Array<u384>) {
    diff_out(final_exp(diff_f12(v)), ref out);
}

pub fn diff_cyc_pow(v: Span<u384>, k: u32, ref out: Array<u384>) {
    diff_out(cyc_pow(diff_f12(v), k), ref out);
}
"#;

/// Reads records `[tag, k, f^12]` (values as four 96-bit limbs; tag 0
/// bn254 `final_exp`, 1 bls12-381 `final_exp`, 2 bls12-381 `cyc_pow(f, k)`)
/// and returns the twelve result values of each, in order.
const RUN: &str = r#"use super::rt;
use core::circuit::{u384, u96};

fn felt(ref d: Span<felt252>) -> felt252 {
    *d.pop_front().unwrap()
}

fn limb(ref d: Span<felt252>) -> u96 {
    felt(ref d).try_into().unwrap()
}

fn val(ref d: Span<felt252>) -> u384 {
    let limb0 = limb(ref d);
    let limb1 = limb(ref d);
    let limb2 = limb(ref d);
    let limb3 = limb(ref d);
    u384 { limb0, limb1, limb2, limb3 }
}

#[inline(never)]
pub fn run(mut d: Span<felt252>) -> Array<u384> {
    let mut out: Array<u384> = array![];
    while let Option::Some(tag) = d.pop_front() {
        let tag = *tag;
        let k: u32 = felt(ref d).try_into().unwrap();
        let mut f: Array<u384> = array![];
        for _ in 0..12_u32 {
            f.append(val(ref d));
        };
        if tag == 0 {
            rt::pairing::diff_final(f.span(), ref out);
        } else if tag == 1 {
            rt::bls::diff_final(f.span(), ref out);
        } else if tag == 2 {
            rt::bls::diff_cyc_pow(f.span(), k, ref out);
        } else {
            core::panic_with_felt252('final_diff: bad tag');
        }
    };
    out
}

#[test]
fn keep() {
    let _ = run(array![].span());
}
"#;

/// One `finaldiff` record: tag, k, input limbs, result limbs, id.
struct Case {
    tag: Felt,
    k: Felt,
    input: Vec<Felt>,
    result: Vec<Felt>,
    id: Felt,
}

const LIMBS: usize = 48;

fn lean_cases(exe: &Path, seed: u64, mutant: Option<&str>) -> Vec<Case> {
    let mut cmd = Command::new(exe);
    cmd.arg(seed.to_string());
    if let Some(m) = mutant {
        cmd.arg(m);
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "finaldiff {mutant:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lines = text.lines();
    let n: usize = lines.next().unwrap().parse().unwrap();
    let data: Vec<Felt> = lines.next().unwrap_or("").split_whitespace().map(|t| Felt::from_dec_str(t).unwrap()).collect();
    let rec = 2 + 2 * LIMBS + 1;
    assert_eq!(data.len(), n * rec, "finaldiff printed {} felts for {n} cases", data.len());
    data.chunks(rec)
        .map(|r| Case {
            tag: r[0],
            k: r[1],
            input: r[2..2 + LIMBS].to_vec(),
            result: r[2 + LIMBS..2 + 2 * LIMBS].to_vec(),
            id: r[rec - 1],
        })
        .collect()
}

/// The ids of the cases whose Lean result differs from the Cairo result.
fn differing(cases: &[Case], cairo: &[Vec<Felt>]) -> Vec<Felt> {
    cases.iter().zip(cairo).filter(|(c, r)| &c.result != *r).map(|(c, _)| c.id).collect()
}

#[test]
fn final_exp_matches_lean() {
    let Some(exe) = finaldiff() else { return };
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let seed: u64 = std::env::var("HD_LEAN_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let t0 = std::time::Instant::now();
    let cases = lean_cases(&exe, seed, None);
    assert!(!cases.is_empty(), "finaldiff printed no cases");
    let mut data: Vec<Arg> = Vec::new();
    for c in &cases {
        data.push(Arg::Value(c.tag));
        data.push(Arg::Value(c.k));
        data.extend(c.input.iter().map(|v| Arg::Value(*v)));
    }

    hd_lower::runtime::assert_current(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime"));

    let mut files: Vec<(String, String)> = hd_lower::runtime::FILES
        .iter()
        .map(|(p, t)| {
            let t = match *p {
                "rt/pairing.cairo" => format!("{t}{F12_IO}{HOOK_BN}"),
                "rt/bls.cairo" => format!("{t}{F12_IO}{HOOK_BLS}"),
                _ => t.to_string(),
            };
            (p.to_string(), t)
        })
        .collect();
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(true)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("diff.cairo".into(), RUN.into()));
    files.push((
        "lib.cairo".into(),
        "pub mod rt;\npub mod registry;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\npub mod diff;\n".into(),
    ));
    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd-final-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_test".into(), files }.write(&dir).unwrap();
    let compiled = compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(&dir);
    let t1 = t0.elapsed();

    let func = compiled
        .program
        .funcs
        .iter()
        .find(|f| f.id.debug_name.as_deref() == Some("hd_test::diff::run"))
        .cloned()
        .expect("run in the Sierra program");
    let runner =
        SierraCasmRunner::new(compiled.program.clone(), Some(compiled.metadata_config()), compiled.contracts_info.clone(), None)
            .unwrap();
    let (mut hp, ctx) = runner
        .prepare_starknet_context(&func, vec![Arg::Array(data)], Some(usize::MAX / 4), StarknetState::default())
        .unwrap();
    let res = runner.run_function_with_prepared_starknet_context(&func, &mut hp, ctx).unwrap();
    let t2 = t0.elapsed();
    // An Array<u384> is its limbs, four cells per value.
    let cairo: Vec<Vec<Felt>> = match res.value {
        RunResultValue::Success(v) => {
            let [start, end] = v.as_slice() else { panic!("unexpected return shape {v:?}") };
            let s: usize = start.to_string().parse().unwrap();
            let e: usize = end.to_string().parse().unwrap();
            let cells: Vec<Felt> = (s..e).map(|i| res.memory[i].unwrap_or_default()).collect();
            cells.chunks(LIMBS).map(|c| c.to_vec()).collect()
        }
        RunResultValue::Panic(p) => panic!("run panicked: {p:?}"),
    };
    assert_eq!(cairo.len(), cases.len(), "the Cairo run returned {} results for {} cases", cairo.len(), cases.len());
    let count = |t: u64| cases.iter().filter(|c| c.tag == Felt::from(t)).count();
    eprintln!(
        "final_diff: {} cases (seed {seed}): bn254 final_exp {}, bls12-381 final_exp {}, bls12-381 cyc_pow {}; \
         generate + compile {:.1}s, run {:.1}s",
        cases.len(),
        count(0),
        count(1),
        count(2),
        t1.as_secs_f64(),
        (t2 - t1).as_secs_f64()
    );
    let bad = differing(&cases, &cairo);
    assert!(bad.is_empty(), "the Cairo final_exp and the Lean transcription disagree on cases {bad:?} (see `finaldiff {seed}`)");

    // Mutation check: each deliberately wrong copy of the transcription must
    // disagree with the Cairo results on some case.
    let mut missed = Vec::new();
    for m in MUTANTS {
        let diff = differing(&lean_cases(&exe, seed, Some(m)), &cairo);
        eprintln!("final_diff: mutant {m}: {} cases differ", diff.len());
        if diff.is_empty() {
            missed.push(m);
        }
    }
    assert!(missed.is_empty(), "mutants not detected: {missed:?}");
}
