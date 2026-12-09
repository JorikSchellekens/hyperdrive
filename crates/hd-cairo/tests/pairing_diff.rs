//! Differential check of the Lean Miller loop transcriptions
//! (proofs/Hyperdrive/Precompiles/BnMiller.lean, BlsMiller.lean) against
//! the Cairo `miller` of runtime/rt/pairing.cairo (bn254) and
//! runtime/rt/bls.cairo (bls12-381): `millerdiff <seed>` (proofs/MillerDiff.lean)
//! prints input pairs with the Fp12 value the Lean drivers compute; `CHECK`
//! builds the same pairs on the Cairo VM the way `pairing` does
//! (`miller_prep`, and for bn254 `f2_neg` for -q), runs `miller` and returns
//! the ids of the cases whose result differs.
//!
//! The runtime's `miller` is private to its module: the test appends a
//! `diff_miller` entry point to each module's text (`HOOK_BN`, `HOOK_BLS`);
//! the runtime itself is unchanged.
//!
//! Needs `lake` and `hyperdrive doctor`; without `lake` the test says so and
//! passes, unless `HD_REQUIRE_LEAN` is set. `HD_LEAN_DIFF_SEED` sets the seed
//! of the random pairs.

use std::path::PathBuf;
use std::process::Command;

use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use hd_cairo::{Project, compile, toolchain};
use starknet_types_core::felt::Felt;

fn millerdiff() -> Option<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    match Command::new("lake").args(["build", "millerdiff"]).current_dir(&dir).output() {
        Ok(o) if o.status.success() => Some(dir.join(".lake/build/bin/millerdiff")),
        Ok(o) => panic!("lake build millerdiff failed:\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)),
        Err(_) if std::env::var_os("HD_REQUIRE_LEAN").is_none() => {
            eprintln!("pairing_diff: `lake` not found, Lean differential check skipped");
            None
        }
        Err(e) => panic!("running lake: {e}"),
    }
}

/// Appended to rt/pairing.cairo: the pairs `pairing` builds from (xp, yp, q),
/// then `miller`, as twelve u384 (c0.a, c0.b, ..., c5.b).
const HOOK_BN: &str = r#"
pub fn diff_miller(pts: Span<(u384, u384, u384, u384, u384, u384)>) -> Array<u384> {
    let mut pairs: Array<(G2, G2, u384, u384)> = array![];
    for pt in pts {
        let (xp, yp, xa, xb, ya, yb) = *pt;
        let q = mk_g2(F2 { a: xa, b: xb }, F2 { a: ya, b: yb });
        let (pa, pb) = miller_prep(xp, yp);
        pairs.append((q, mk_g2(q.x, f2_neg(q.y)), pa, pb));
    }
    let f = miller(pairs.span()).unbox();
    array![f.c0.a, f.c0.b, f.c1.a, f.c1.b, f.c2.a, f.c2.b, f.c3.a, f.c3.b, f.c4.a, f.c4.b, f.c5.a, f.c5.b]
}
"#;

/// Appended to rt/bls.cairo: the pairs `pairing` builds from (p, q), then
/// `miller`.
const HOOK_BLS: &str = r#"
pub fn diff_miller(pts: Span<(u384, u384, u384, u384, u384, u384)>) -> Array<u384> {
    let mut pairs: Array<(G2, G1)> = array![];
    for pt in pts {
        let (xp, yp, xa, xb, ya, yb) = *pt;
        let q = mk_g2(F2 { a: xa, b: xb }, F2 { a: ya, b: yb });
        pairs.append((q, miller_prep(G1 { x: xp, y: yp })));
    }
    let f = miller(pairs.span()).unbox();
    array![f.c0.a, f.c0.b, f.c1.a, f.c1.b, f.c2.a, f.c2.b, f.c3.a, f.c3.b, f.c4.a, f.c4.b, f.c5.a, f.c5.b]
}
"#;

/// Runs the records `millerdiff` prints (`[tag, k, (xp, yp, q.x.a, q.x.b,
/// q.y.a, q.y.b)^k, f^12, id]`, values as four 96-bit limbs; tag 0 bn254,
/// 1 bls12-381) and returns the ids of the cases where `miller` differs.
const CHECK: &str = r#"use super::rt;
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
pub fn check(mut d: Span<felt252>) -> Array<felt252> {
    let mut bad: Array<felt252> = array![];
    while let Option::Some(tag) = d.pop_front() {
        let tag = *tag;
        let k: u32 = felt(ref d).try_into().unwrap();
        let mut pts: Array<(u384, u384, u384, u384, u384, u384)> = array![];
        for _ in 0..k {
            let xp = val(ref d);
            let yp = val(ref d);
            let xa = val(ref d);
            let xb = val(ref d);
            let ya = val(ref d);
            let yb = val(ref d);
            pts.append((xp, yp, xa, xb, ya, yb));
        };
        let mut expected: Array<u384> = array![];
        for _ in 0..12_u32 {
            expected.append(val(ref d));
        };
        let id = felt(ref d);
        let got = if tag == 0 {
            rt::pairing::diff_miller(pts.span())
        } else if tag == 1 {
            rt::bls::diff_miller(pts.span())
        } else {
            core::panic_with_felt252('pairing_diff: bad tag')
        };
        if got != expected {
            bad.append(id);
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
fn miller_matches_lean() {
    let Some(exe) = millerdiff() else { return };
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let seed: u64 = std::env::var("HD_LEAN_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let t0 = std::time::Instant::now();
    let out = Command::new(&exe).arg(seed.to_string()).output().unwrap();
    assert!(out.status.success(), "millerdiff failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lines = text.lines();
    let cases: usize = lines.next().unwrap().parse().unwrap();
    let data: Vec<Arg> =
        lines.next().unwrap_or("").split_whitespace().map(|t| Arg::Value(Felt::from_dec_str(t).unwrap())).collect();

    hd_lower::runtime::assert_current(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime"));

    let mut files: Vec<(String, String)> = hd_lower::runtime::FILES
        .iter()
        .map(|(p, t)| {
            let t = match *p {
                "rt/pairing.cairo" => format!("{t}{HOOK_BN}"),
                "rt/bls.cairo" => format!("{t}{HOOK_BLS}"),
                _ => t.to_string(),
            };
            (p.to_string(), t)
        })
        .collect();
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(true)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("diff.cairo".into(), CHECK.into()));
    files.push((
        "lib.cairo".into(),
        "pub mod rt;\npub mod registry;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\npub mod diff;\n".into(),
    ));
    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd-pairing-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_test".into(), files }.write(&dir).unwrap();
    let compiled = compile(&dir, &corelib).unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(&dir);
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
        "pairing_diff: {cases} Miller loop cases (seed {seed}), generate + compile {:.1}s, run {:.1}s",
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
    assert!(cases > 0, "millerdiff printed no cases");
    assert!(bad.is_empty(), "the Cairo miller and the Lean transcription disagree on cases {bad:?} (see `millerdiff {seed}`)");
}
