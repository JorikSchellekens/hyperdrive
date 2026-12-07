//! The constant tables j G (j = 1..15) of `k1_gtable` / `r1_gtable` in
//! runtime/rt/precompile.cairo are transcribed in
//! proofs/Hyperdrive/Precompiles/EcStraus.lean (`k1Gt`, `r1Gt`), where the
//! kernel checks that they are the multiples of the SEC 2 generators. This
//! test fails when the Lean tables and the Cairo tables differ.

use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The limbs of every `u384 { limb0: .., limb1: .., limb2: .., limb3: .. }`
/// in `text`, in order.
fn cairo_limbs(text: &str) -> Vec<[String; 4]> {
    let mut out = vec![];
    let mut rest = text;
    while let Some(i) = rest.find("u384 { ") {
        rest = &rest[i + 7..];
        let end = rest.find('}').expect("closing brace");
        let mut limbs: Vec<String> = vec![];
        for part in rest[..end].split(',') {
            let v = part.split(':').nth(1).expect("limb value").trim();
            limbs.push(v.to_string());
        }
        assert_eq!(limbs.len(), 4, "four limbs");
        out.push([limbs[0].clone(), limbs[1].clone(), limbs[2].clone(), limbs[3].clone()]);
        rest = &rest[end..];
    }
    out
}

/// The limbs of every `u384N l0 l1 l2 l3` in `text`, in order.
fn lean_limbs(text: &str) -> Vec<[String; 4]> {
    let mut out = vec![];
    let mut rest = text;
    while let Some(i) = rest.find("u384N ") {
        rest = &rest[i + 6..];
        let end = rest.find(')').expect("closing paren");
        let l: Vec<String> = rest[..end].split_whitespace().map(str::to_string).collect();
        assert_eq!(l.len(), 4, "four limbs");
        out.push([l[0].clone(), l[1].clone(), l[2].clone(), l[3].clone()]);
        rest = &rest[end..];
    }
    out
}

fn section<'a>(text: &'a str, start: &str, end: &str) -> &'a str {
    let i = text.find(start).unwrap_or_else(|| panic!("{start} not found"));
    let rest = &text[i..];
    let j = rest.find(end).unwrap_or_else(|| panic!("{end} not found after {start}"));
    &rest[..j]
}

#[test]
fn gtables_match() {
    let cairo = std::fs::read_to_string(root().join("runtime/rt/precompile.cairo")).unwrap();
    let lean = std::fs::read_to_string(root().join("proofs/Hyperdrive/Precompiles/EcStraus.lean")).unwrap();
    for c in ["k1", "r1"] {
        let ct = cairo_limbs(section(&cairo, &format!("fn {c}_gtable()"), ".span()"));
        let lt = lean_limbs(section(&lean, &format!("def {c}Gt "), "]\n"));
        assert_eq!(ct.len(), 30, "{c}: 15 points of two coordinates in the Cairo table");
        assert_eq!(ct, lt, "{c}_gtable differs between the Cairo runtime and EcStraus.lean");
    }
}
