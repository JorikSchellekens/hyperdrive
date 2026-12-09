//! Differential test of the proved mode (hyperdrive.toml `[precompiles]
//! proved_g2`) against the default fast paths, on the Cairo VM:
//!
//! - bls12-381 G1 and G2 and bn254 G2 subgroup checks: `in_g1` / `in_g1_r`,
//!   `in_g2` / `in_g2_r` (rt/bls.cairo), `in_subgroup` / `in_subgroup_r`
//!   (rt/pairing.cairo) give the same answer, and it is r q = O as ark
//!   computes it (`mul_bigint` by r, the definition; not ark's own
//!   endomorphism test). Points: subgroup points, random points of the
//!   curve, points of small order dividing the cofactor, and sums of a
//!   subgroup point and a small-order point.
//! - bls12-381 MAP_FP2_TO_G2: `map_g2` (h(psi)) and `map_g2_heff` ([h_eff])
//!   return the same point on the scenario's vectors (u = 0, 1, i) and on
//!   random u.
//!
//! The functions are private to their modules: the test appends `diff_*`
//! entry points to each module's text (`HOOK_BLS`, `HOOK_BN`); the runtime
//! itself is unchanged. `HD_PROVED_DIFF_SEED` sets the seed.

use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{BigInteger, PrimeField, Zero};
use cairo_lang_runner::{Arg, RunResultValue, SierraCasmRunner, StarknetState};
use hd_cairo::{Project, compile, toolchain};
use num_bigint::BigUint;
use starknet_types_core::felt::Felt;

const HOOK_BLS: &str = r#"
fn diff_eq_g2(a: Option<G2>, b: Option<G2>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.unbox() == b.unbox(),
        (None, None) => true,
        _ => false,
    }
}

pub fn diff_g1(x: u384, y: u384) -> (bool, bool) {
    let p = Some(G1 { x, y });
    (in_g1(p), in_g1_r(p))
}

pub fn diff_g2(xa: u384, xb: u384, ya: u384, yb: u384) -> (bool, bool) {
    let q = Some(mk_g2(F2 { a: xa, b: xb }, F2 { a: ya, b: yb }));
    (in_g2(q), in_g2_r(q))
}

pub fn diff_map(a: u384, b: u384) -> bool {
    let u = F2 { a, b };
    diff_eq_g2(map_g2(u), map_g2_heff(u))
}
"#;

const HOOK_BN: &str = r#"
pub fn diff_g2(xa: u384, xb: u384, ya: u384, yb: u384) -> (bool, bool) {
    let q = mk_g2(F2 { a: xa, b: xb }, F2 { a: ya, b: yb });
    (in_subgroup(q), in_subgroup_r(q))
}
"#;

/// Records `[tag, values..., expected, id]` (values as four 96-bit limbs):
/// tag 0 bls12-381 G1 (x, y), 1 bls12-381 G2 (x.a, x.b, y.a, y.b), 2 bn254
/// G2 (same), expected 1 if r q = O; tag 3 MAP_FP2_TO_G2 (u.a, u.b),
/// expected unused. Returns the ids of the cases where the paths differ or
/// differ from the expected membership.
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
        let ok = if tag == 0 {
            let x = val(ref d);
            let y = val(ref d);
            let want = felt(ref d) == 1;
            let (fast, proved) = rt::bls::diff_g1(x, y);
            fast == proved && proved == want
        } else if tag == 1 || tag == 2 {
            let xa = val(ref d);
            let xb = val(ref d);
            let ya = val(ref d);
            let yb = val(ref d);
            let want = felt(ref d) == 1;
            let (fast, proved) = if tag == 1 {
                rt::bls::diff_g2(xa, xb, ya, yb)
            } else {
                rt::pairing::diff_g2(xa, xb, ya, yb)
            };
            fast == proved && proved == want
        } else {
            let a = val(ref d);
            let b = val(ref d);
            let _ = felt(ref d);
            rt::bls::diff_map(a, b)
        };
        let id = felt(ref d);
        if !ok {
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

/// splitmix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn field<F: PrimeField>(&mut self) -> F {
        let bytes: Vec<u8> = (0..8).flat_map(|_| self.next().to_be_bytes()).collect();
        F::from_be_bytes_mod_order(&bytes)
    }
}

fn big<F: PrimeField>(v: F) -> BigUint {
    BigUint::from_bytes_le(&v.into_bigint().to_bytes_le())
}

/// A field element as four 96-bit limbs.
fn limbs(v: &BigUint, out: &mut Vec<Arg>) {
    let mask = (BigUint::from(1u8) << 96) - 1u8;
    for i in 0..4 {
        let l: BigUint = (v >> (96 * i)) & &mask;
        out.push(Arg::Value(Felt::from_dec_str(&l.to_string()).unwrap()));
    }
}

fn hex(s: &str) -> BigUint {
    BigUint::parse_bytes(s.as_bytes(), 16).unwrap()
}

fn words(v: &BigUint) -> Vec<u64> {
    v.to_u64_digits()
}

/// Test points of a curve whose group has order `r * h`: subgroup points,
/// random points, points of order q for each small q | h, and subgroup
/// point + small-order point. `rand` gives a random point of the curve.
fn points<A: AffineRepr>(rng: &mut Rng, r: &BigUint, h: &BigUint, small: &[u64], n: usize, rand: impl Fn(&mut Rng) -> A) -> Vec<A> {
    let g = A::generator();
    let mut out = Vec::new();
    for _ in 0..n {
        let k = BigUint::from(rng.next()) * BigUint::from(rng.next()) % r;
        out.push(g.mul_bigint(words(&k)).into_affine());
        out.push(rand(rng));
    }
    for &q in small {
        assert!(h % q == BigUint::from(0u8), "{q} does not divide the cofactor");
        // m kills everything but the q-part (q^k exactly divides h); then
        // multiply by q until the point has order exactly q.
        let mut qk = BigUint::from(1u8);
        while h % (&qk * q) == BigUint::from(0u8) {
            qk *= q;
        }
        let m = r * h / &qk;
        let mut t = loop {
            let t = rand(rng).mul_bigint(words(&m)).into_affine();
            if !t.is_zero() {
                break t;
            }
        };
        while !t.mul_bigint([q]).is_zero() {
            t = t.mul_bigint([q]).into_affine();
        }
        out.push(t);
        out.push((g.mul_bigint([rng.next()]) + t).into_affine());
    }
    out
}

fn member<A: AffineRepr>(p: &A, r: &BigUint) -> bool {
    p.mul_bigint(words(r)).is_zero()
}

#[test]
fn proved_mode_matches_fast_path() {
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    let seed: u64 = std::env::var("HD_PROVED_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let mut rng = Rng(seed);
    let mut data: Vec<Arg> = Vec::new();
    let mut cases: Vec<String> = Vec::new();
    let mut members = [0usize; 3];
    let mut push = |tag: u8, vals: &[BigUint], want: bool, what: String, data: &mut Vec<Arg>| {
        data.push(Arg::Value(Felt::from(tag)));
        for v in vals {
            limbs(v, data);
        }
        data.push(Arg::Value(Felt::from(u8::from(want))));
        data.push(Arg::Value(Felt::from(cases.len())));
        cases.push(what);
        if tag < 3 && want {
            members[tag as usize] += 1;
        }
    };

    // bls12-381 G1: y^2 = x^3 + 4, h1 = 3 * 11^2 * 10177^2 * 859267^2 * 52437899^2.
    {
        use ark_bls12_381::{Fq, Fr, G1Affine};
        let r = big(-Fr::from(1u8)) + 1u8;
        let h = hex("396c8c005555e1568c00aaab0000aaab");
        let rand = |rng: &mut Rng| loop {
            if let Some(p) = G1Affine::get_point_from_x_unchecked(rng.field::<Fq>(), rng.next() % 2 == 0) {
                break p;
            }
        };
        for p in points(&mut rng, &r, &h, &[3, 11, 10177, 859267, 52437899], 4, rand) {
            let want = member(&p, &r);
            push(0, &[big(p.x), big(p.y)], want, format!("bls G1 {p}"), &mut data);
        }
    }
    // bls12-381 G2: the M-twist, h2 = 13^2 * 23^2 * 2713 * 11953 * 262069 * ...
    {
        use ark_bls12_381::{Fq, Fq2, Fr, G2Affine};
        let r = big(-Fr::from(1u8)) + 1u8;
        let h = hex(
            "5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddfa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5",
        );
        let rand = |rng: &mut Rng| loop {
            let x = Fq2::new(rng.field::<Fq>(), rng.field::<Fq>());
            if let Some(p) = G2Affine::get_point_from_x_unchecked(x, rng.next() % 2 == 0) {
                break p;
            }
        };
        for p in points(&mut rng, &r, &h, &[13, 23, 2713, 11953], 4, rand) {
            let want = member(&p, &r);
            push(1, &[big(p.x.c0), big(p.x.c1), big(p.y.c0), big(p.y.c1)], want, format!("bls G2 {p}"), &mut data);
        }
    }
    // bn254 G2: the D-twist, h = 2p - r = 10069 * 5864401 * 1875725156269 * ...
    {
        use ark_bn254::{Fq, Fq2, Fr, G2Affine};
        let r = big(-Fr::from(1u8)) + 1u8;
        let p = big(-Fq::from(1u8)) + 1u8;
        let h = &p * 2u8 - &r;
        let rand = |rng: &mut Rng| loop {
            let x = Fq2::new(rng.field::<Fq>(), rng.field::<Fq>());
            if let Some(p) = G2Affine::get_point_from_x_unchecked(x, rng.next() % 2 == 0) {
                break p;
            }
        };
        for q in points(&mut rng, &r, &h, &[10069, 5864401], 4, rand) {
            let want = member(&q, &r);
            push(2, &[big(q.x.c0), big(q.x.c1), big(q.y.c0), big(q.y.c1)], want, format!("bn G2 {q}"), &mut data);
        }
    }
    // MAP_FP2_TO_G2: the scenario's u = 0, 1, i, then random u.
    {
        use ark_bls12_381::Fq;
        let mut us = vec![(BigUint::from(0u8), BigUint::from(0u8)), (BigUint::from(1u8), BigUint::from(0u8)), (BigUint::from(0u8), BigUint::from(1u8))];
        for _ in 0..4 {
            us.push((big(rng.field::<Fq>()), big(rng.field::<Fq>())));
        }
        for (a, b) in us {
            let what = format!("map u = ({a}, {b})");
            push(3, &[a, b], false, what, &mut data);
        }
    }
    assert!(members.iter().all(|&m| m > 0), "every curve needs subgroup points: {members:?}");
    assert!(cases.len() > members.iter().sum::<usize>() + 7, "every curve needs points outside the subgroup");

    let t0 = std::time::Instant::now();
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
    let dir = std::env::temp_dir().join(format!("hd-proved-diff-{}", std::process::id()));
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
        "proved_diff: {} cases (seed {seed}; subgroup members bls G1 {}, bls G2 {}, bn G2 {}), compile {:.1}s, run {:.1}s",
        cases.len(),
        members[0],
        members[1],
        members[2],
        t1.as_secs_f64(),
        (t0.elapsed() - t1).as_secs_f64()
    );
    let bad: Vec<usize> = match res.value {
        RunResultValue::Success(v) => {
            let [start, end] = v.as_slice() else { panic!("unexpected return shape {v:?}") };
            let s: usize = start.to_string().parse().unwrap();
            let e: usize = end.to_string().parse().unwrap();
            (s..e).map(|i| res.memory[i].unwrap_or_default().to_string().parse().unwrap()).collect()
        }
        RunResultValue::Panic(p) => panic!("check panicked: {p:?}"),
    };
    let names: Vec<&str> = bad.iter().map(|&i| cases[i].as_str()).collect();
    assert!(bad.is_empty(), "the proved mode and the fast path disagree (or miss r q = O) on: {names:#?}");
}
