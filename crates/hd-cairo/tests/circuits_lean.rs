//! The Lean transcriptions of the runtime's modular-arithmetic circuits
//! (proofs/Hyperdrive/Precompiles/Circuits/*.lean) are derived from the Cairo
//! sources by this test: every `#[inline(never)] fn` whose body evaluates a
//! `core::circuit` circuit becomes a Lean `def` with the same inputs (in
//! `.next` order), the same gates (`circuit_add/sub/mul/inverse` as `+ - *`
//! and `inv` over `Fin p`), the same outputs, and `ok`: no inverse gate meets
//! zero (otherwise `eval` fails: `.unwrap()` panics or the function returns
//! None). The test fails when a committed transcription differs from the
//! one derived from the current runtime; `HD_BLESS=1` rewrites them.

use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// (Cairo source, Lean file, Lean namespace, [(modulus function, Lean field,
/// Lean prime)]: the generated `*_modulus_eq` theorems check the modulus
/// limbs against the prime).
const FILES: &[(&str, &str, &str, &[(&str, &str, &str)])] = &[
    ("runtime/rt/pairing.cairo", "proofs/Hyperdrive/Precompiles/Circuits/Bn254.lean", "Bn254", &[("modulus", "Fp", "bnP")]),
    ("runtime/rt/bls.cairo", "proofs/Hyperdrive/Precompiles/Circuits/Bls.lean", "Bls", &[("modulus", "Fp", "blsP")]),
    (
        "runtime/rt/precompile.cairo",
        "proofs/Hyperdrive/Precompiles/Circuits/Ecdsa.lean",
        "Ecdsa",
        &[("k1_modulus", "K1", "k1P"), ("r1_modulus", "R1", "r1P")],
    ),
];

fn lean_type(cairo: &str, field: &str) -> String {
    let t = cairo.trim();
    if let Some(inner) = t.strip_prefix("Option<").and_then(|s| s.strip_suffix('>')) {
        return lean_type(inner, field);
    }
    if let Some(inner) = t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let parts: Vec<String> = split_top(inner).iter().map(|p| lean_type(p, field)).collect();
        return parts.join(" × ");
    }
    match t {
        "u384" => field.to_string(),
        "F2" | "F12" | "G2" | "G1" | "K4" | "Pt" => format!("({t} {field})"),
        _ => panic!("unknown circuit type {t}"),
    }
}

/// Split at top-level commas.
fn split_top(s: &str) -> Vec<String> {
    let (mut out, mut depth, mut cur) = (Vec::new(), 0i32, String::new());
    for ch in s.chars() {
        match ch {
            '(' | '{' | '<' | '[' => depth += 1,
            ')' | '}' | '>' | ']' => depth -= 1,
            _ => {}
        }
        if ch == ',' && depth == 0 {
            out.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// A Cairo `.next(...)` argument as a Lean term.
fn lean_input(e: &str) -> String {
    let e = e.trim();
    if let Some(body) = e.strip_prefix("u384 {").and_then(|s| s.strip_suffix('}')) {
        let limbs: Vec<String> =
            split_top(body).iter().map(|f| f.split_once(':').expect("limb").1.trim().to_string()).collect();
        assert_eq!(limbs.len(), 4, "{e}");
        // The value l0 + 2^96 l1 + 2^192 l2 + 2^288 l3: the limbs' 24-digit
        // hex strings, most significant first.
        let mut hex = String::new();
        for l in limbs.iter().rev() {
            let h = l.strip_prefix("0x").unwrap_or_else(|| panic!("limb {l}"));
            assert!(h.len() <= 24 && h.chars().all(|c| c.is_ascii_hexdigit()), "limb {l}");
            hex.push_str(&format!("{h:0>24}"));
        }
        let hex = hex.trim_start_matches('0');
        return format!("cst 0x{}", if hex.is_empty() { "0" } else { hex });
    }
    assert!(e.chars().all(|c| c.is_ascii_alphanumeric() || c == '.' || c == '_'), "input {e}");
    e.to_string()
}

/// The result expression (`Some(..)`, `BoxTrait::new(..)`, `mk_g2(a, b)`,
/// struct literals, tuples, output names) as a Lean term.
fn lean_build(e: &str) -> String {
    let e = e.trim();
    for pre in ["Some(", "BoxTrait::new("] {
        if let Some(inner) = e.strip_prefix(pre).and_then(|s| s.strip_suffix(')')) {
            return lean_build(inner);
        }
    }
    if let Some(inner) = e.strip_prefix("mk_g2(").and_then(|s| s.strip_suffix(')')) {
        let parts: Vec<String> = split_top(inner).iter().map(|p| lean_build(p)).collect();
        return format!("⟨{}⟩", parts.join(", "));
    }
    if let Some(inner) = e.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let parts: Vec<String> = split_top(inner).iter().map(|p| lean_build(p)).collect();
        return format!("({})", parts.join(", "));
    }
    if let Some((name, rest)) = e.split_once(" {") {
        assert!(name.chars().all(|c| c.is_ascii_alphanumeric()), "struct {name}");
        let body = rest.strip_suffix('}').expect("struct literal");
        let parts: Vec<String> =
            split_top(body).iter().map(|f| lean_build(f.split_once(':').expect("field").1)).collect();
        return format!("⟨{}⟩", parts.join(", "));
    }
    assert!(e.chars().all(|c| c.is_ascii_alphanumeric()), "build {e}");
    e.to_string()
}

struct Circuit {
    lean: String,
}

fn transcribe(src: &str, moduli: &[(&str, &str, &str)]) -> Vec<Circuit> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].trim() != "#[inline(never)]" || !lines[i + 1].starts_with("fn ") {
            i += 1;
            continue;
        }
        let head = lines[i + 1];
        let end = (i + 1..lines.len()).find(|&j| lines[j] == "}").expect("fn end");
        let body = &lines[i + 2..end];
        if !body.iter().any(|l| l.contains("CircuitElement::<CircuitInput<")) {
            i = end;
            continue;
        }
        let sig = head.strip_prefix("fn ").unwrap().strip_suffix(" {").unwrap().to_string();
        let (name, rest) = sig.split_once('(').unwrap();
        let (args, ret) = rest.rsplit_once(") -> ").unwrap();
        let eval = body.iter().find_map(|l| l.trim().strip_prefix(".eval(")).expect("eval");
        let modf = eval.split_once("()").unwrap().0;
        let field = moduli.iter().find(|(m, _, _)| *m == modf).unwrap_or_else(|| panic!("modulus {modf}")).1;

        let mut lean = String::new();
        lean.push_str(&format!("/-- `fn {sig}` -/\ndef {name}"));
        for a in split_top(args) {
            let (n, t) = a.split_once(':').unwrap();
            lean.push_str(&format!(" ({} : {})", n.trim(), lean_type(t, field)));
        }
        lean.push_str(&format!(" : Circ ({}) :=\n", lean_type(ret, field)));

        let mut inputs = Vec::new();
        let mut gates = Vec::new();
        let mut invs = Vec::new();
        let mut outs = Vec::new();
        let mut build = None;
        let mut n_in = 0;
        for (k, l) in body.iter().enumerate() {
            let t = l.trim();
            if let Some(r) = t.strip_prefix("let in").filter(|r| r.starts_with(|c: char| c.is_ascii_digit())) {
                let (idx, rhs) = r.split_once(" = ").unwrap();
                assert_eq!(rhs, format!("CircuitElement::<CircuitInput<{idx}>> {{}};"));
                assert_eq!(idx.parse::<usize>().unwrap(), n_in);
                n_in += 1;
            } else if let Some(r) = t.strip_prefix("let g").filter(|r| r.starts_with(|c: char| c.is_ascii_digit())) {
                let (g, rhs) = r.split_once(" = ").unwrap();
                let rhs = rhs.strip_suffix(");").unwrap();
                let (op, args) = rhs.split_once('(').unwrap();
                let a: Vec<&str> = args.split(", ").collect();
                let e = match (op, a.as_slice()) {
                    ("circuit_add", [x, y]) => format!("{x} + {y}"),
                    ("circuit_sub", [x, y]) => format!("{x} - {y}"),
                    ("circuit_mul", [x, y]) => format!("{x} * {y}"),
                    ("circuit_inverse", [x]) => {
                        invs.push(x.to_string());
                        format!("inv {x}")
                    }
                    _ => panic!("gate {t}"),
                };
                gates.push(format!("  let g{g} := {e}"));
            } else if let Some(r) = t.strip_prefix(".next(") {
                inputs.push(lean_input(r.strip_suffix(')').unwrap()));
            } else if let Some(r) = t.strip_prefix("let o").filter(|r| r.starts_with(|c: char| c.is_ascii_digit())) {
                let (o, rhs) = r.split_once(" = outputs.get_output(").unwrap();
                outs.push(format!("  let o{o} := {}", rhs.strip_suffix(");").unwrap()));
            } else if k + 1 == body.len() {
                build = Some(lean_build(t));
            }
        }
        assert_eq!(inputs.len(), n_in, "{name}: inputs");
        for (k, e) in inputs.iter().enumerate() {
            lean.push_str(&format!("  let in{k} : {field} := {e}\n"));
        }
        for g in &gates {
            lean.push_str(g);
            lean.push('\n');
        }
        for o in &outs {
            lean.push_str(o);
            lean.push('\n');
        }
        let ok = if invs.is_empty() {
            "True".to_string()
        } else {
            invs.iter().map(|x| format!("{x} ≠ 0")).collect::<Vec<_>>().join(" ∧ ")
        };
        lean.push_str(&format!("  ⟨{ok}, {}⟩\n", build.expect("result")));
        out.push(Circuit { lean });
        i = end;
    }
    out
}

/// The limbs of `fn NAME() -> CircuitModulus { TryInto::<_,
/// CircuitModulus>::try_into([l0, l1, l2, l3]).unwrap() }`.
fn modulus_limbs(src: &str, f: &str) -> String {
    let head = format!("fn {f}() -> CircuitModulus {{");
    let i = src.find(&head).unwrap_or_else(|| panic!("no {f}"));
    let line = src[i + head.len()..].trim_start().lines().next().unwrap();
    let inner = line.split_once("try_into([").unwrap().1.split_once("])").unwrap().0;
    inner.split(", ").collect::<Vec<_>>().join(" ")
}

fn render(cairo: &str, ns: &str, src: &str, moduli: &[(&str, &str, &str)], circuits: &[Circuit]) -> String {
    let mut s = format!(
        "import Hyperdrive.Precompiles.Circuit\n\n\
         /-!\n# The circuits of `{cairo}`, transcribed\n\n\
         Generated from the Cairo source by crates/hd-cairo/tests/circuits_lean.rs\n\
         (`HD_BLESS=1 cargo test -p hd-cairo --test circuits_lean` rewrites this\n\
         file; the test fails when it is stale). One `def` per circuit function:\n\
         inputs in `.next` order, gates in order, `ok` the condition under which\n\
         `eval` succeeds (no inverse gate meets zero). {} circuits.\n-/\n\n\
         set_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\n\
         namespace Hyperdrive.PrecompileProof.Circuits.{ns}\n\
         open Hyperdrive.PrecompileProof.Circuit\n\nnoncomputable section\n\n",
        circuits.len()
    );
    for (f, field, p) in moduli {
        s.push_str(&format!(
            "/-- `fn {f}()`: the circuits' modulus is `{p}`. -/\ntheorem {f}_eq : u384N {} = {p} := by decide\n\n\
             abbrev {field} := Fin {p}\n\n",
            modulus_limbs(src, f)
        ));
    }
    for c in circuits {
        s.push_str(&c.lean);
        s.push('\n');
    }
    s.push_str(&format!("end\n\nend Hyperdrive.PrecompileProof.Circuits.{ns}\n"));
    s
}

#[test]
fn circuits_lean() {
    let bless = std::env::var("HD_BLESS").is_ok();
    let mut stale = Vec::new();
    for (cairo, lean, ns, moduli) in FILES {
        let src = std::fs::read_to_string(root().join(cairo)).unwrap();
        let circuits = transcribe(&src, moduli);
        assert!(!circuits.is_empty(), "{cairo}: no circuits");
        let text = render(cairo, ns, &src, moduli, &circuits);
        let path = root().join(lean);
        if bless {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, &text).unwrap();
        } else if std::fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
            stale.push(*lean);
        }
    }
    assert!(stale.is_empty(), "stale circuit transcriptions (rerun with HD_BLESS=1): {stale:?}");
}
