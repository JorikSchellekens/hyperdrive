//! Differential check of the Lean printer model (proofs/Hyperdrive/Render.lean,
//! through Lower.lean and Printer.lean) against `lower_object`: random Yul
//! programs, printed by both, must give the same Cairo text.
//!
//! Needs `lake` (the Lean toolchain); without it the test says so and
//! passes, unless `HD_REQUIRE_LEAN` is set. `HD_LEAN_DIFF_N` sets the
//! number of programs (default 2000).

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use hd_yul::{Block, Expr, Stmt};

fn proofs_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs")
}

/// Build `hddiff`; `None` when Lean is not installed.
pub fn hddiff() -> Option<PathBuf> {
    let dir = proofs_dir();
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

/// A small deterministic generator.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, k: usize, n: usize) -> bool {
        self.below(n) < k
    }
}

/// Builtins the generator calls: name, arguments, returns.
const BUILTINS: &[(&str, usize, usize)] = &[
    ("add", 2, 1),
    ("sub", 2, 1),
    ("mul", 2, 1),
    ("div", 2, 1),
    ("mod", 2, 1),
    ("lt", 2, 1),
    ("gt", 2, 1),
    ("eq", 2, 1),
    ("iszero", 1, 1),
    ("and", 2, 1),
    ("shl", 2, 1),
    ("not", 1, 1),
    ("addmod", 3, 1),
    ("mload", 1, 1),
    ("sload", 1, 1),
    ("calldataload", 1, 1),
    ("caller", 0, 1),
    ("keccak256", 2, 1),
];
const STMT_BUILTINS: &[(&str, usize)] =
    &[("mstore", 2), ("sstore", 2), ("pop", 1), ("revert", 2), ("return", 2), ("stop", 0), ("log2", 4)];

struct Fun {
    name: String,
    params: usize,
    rets: usize,
}

struct Gen<'a> {
    rng: Rng,
    funs: &'a [Fun],
    fresh: usize,
}

impl Gen<'_> {
    fn name(&mut self) -> String {
        self.fresh += 1;
        let n = self.fresh;
        match self.rng.below(5) {
            0 => format!("x_{n}"),
            1 => format!("a.b{n}"),
            2 => format!("c$d{n}"),
            _ => format!("v{n}"),
        }
    }

    fn lit(&mut self) -> String {
        match self.rng.below(4) {
            0 => "0".into(),
            1 => (self.rng.below(1000)).to_string(),
            2 => "4294967296".into(),
            _ => format!("0x{:x}{:016x}", self.rng.next(), self.rng.next()),
        }
    }

    fn expr(&mut self, scope: &[String], depth: usize) -> String {
        let r = self.rng.below(10);
        if depth == 0 || r < 3 {
            if !scope.is_empty() && self.rng.chance(1, 2) {
                return scope[self.rng.below(scope.len())].clone();
            }
            return self.lit();
        }
        let user: Vec<&Fun> = self.funs.iter().filter(|f| f.rets == 1).collect();
        if r < 5 && !user.is_empty() {
            let f = user[self.rng.below(user.len())];
            let args: Vec<String> = (0..f.params).map(|_| self.expr(scope, depth - 1)).collect();
            return format!("{}({})", f.name, args.join(", "));
        }
        let (b, a, _) = BUILTINS[self.rng.below(BUILTINS.len())];
        let args: Vec<String> = (0..a).map(|_| self.expr(scope, depth - 1)).collect();
        format!("{b}({})", args.join(", "))
    }

    /// A block; `scope` is the variables in scope (assignable ones), `lp`
    /// whether break/continue are allowed, `fun` whether leave is.
    fn block(&mut self, scope: &mut Vec<String>, depth: usize, lp: bool, fun: bool) -> String {
        let n = self.rng.below(if depth == 0 { 2 } else { 4 });
        let outer = scope.len();
        let mut out = String::from("{\n");
        for _ in 0..n {
            out.push_str(&self.stmt(scope, depth, lp, fun));
            out.push('\n');
        }
        scope.truncate(outer);
        out.push('}');
        out
    }

    fn stmt(&mut self, scope: &mut Vec<String>, depth: usize, lp: bool, fun: bool) -> String {
        let d = depth.saturating_sub(1);
        match self.rng.below(16) {
            0 | 1 => {
                let x = self.name();
                let s = if self.rng.chance(1, 5) { format!("let {x}") } else { format!("let {x} := {}", self.expr(scope, 2)) };
                scope.push(x);
                s
            }
            2 => {
                let multi: Vec<&Fun> = self.funs.iter().filter(|f| f.rets >= 2).collect();
                if multi.is_empty() {
                    return format!("pop({})", self.expr(scope, 2));
                }
                let f = multi[self.rng.below(multi.len())];
                let xs: Vec<String> = (0..f.rets).map(|_| self.name()).collect();
                let args: Vec<String> = (0..f.params).map(|_| self.expr(scope, 1)).collect();
                let s = format!("let {} := {}({})", xs.join(", "), f.name, args.join(", "));
                scope.extend(xs);
                s
            }
            3 | 4 if !scope.is_empty() => {
                let x = scope[self.rng.below(scope.len())].clone();
                format!("{x} := {}", self.expr(scope, 2))
            }
            5 if depth > 0 => format!("if {} {}", self.expr(scope, 2), self.block(scope, d, lp, fun)),
            6 if depth > 0 => {
                let mut s = format!("switch {}\n", self.expr(scope, 2));
                let mut used = std::collections::HashSet::new();
                for _ in 0..self.rng.below(3) {
                    let v = self.rng.below(5);
                    if used.insert(v) {
                        s.push_str(&format!("case {v} {}\n", self.block(scope, d, lp, fun)));
                    }
                }
                if used.is_empty() || self.rng.chance(1, 2) {
                    s.push_str(&format!("default {}\n", self.block(scope, d, lp, fun)));
                }
                s
            }
            7 if depth > 0 => {
                let outer = scope.len();
                let init = self.block(scope, 0, false, fun);
                let c = self.expr(scope, 2);
                let post = self.block(scope, 0, false, fun);
                let body = self.block(scope, d, true, fun);
                scope.truncate(outer);
                format!("for {init} {c} {post} {body}")
            }
            8 if depth > 0 => self.block(scope, d, lp, fun),
            9 if lp => if self.rng.chance(1, 2) { "break".into() } else { "continue".into() },
            10 if fun && self.rng.chance(1, 3) => "leave".into(),
            11 => {
                let (b, a) = STMT_BUILTINS[self.rng.below(STMT_BUILTINS.len())];
                if matches!(b, "revert" | "return" | "stop") && self.rng.chance(1, 3) {
                    return format!("mstore({}, {})", self.expr(scope, 1), self.expr(scope, 1));
                }
                let args: Vec<String> = (0..a).map(|_| self.expr(scope, 1)).collect();
                format!("{b}({})", args.join(", "))
            }
            12 => {
                let user: Vec<&Fun> = self.funs.iter().filter(|f| f.rets == 0).collect();
                if user.is_empty() {
                    return format!("sstore({}, {})", self.expr(scope, 1), self.expr(scope, 1));
                }
                let f = user[self.rng.below(user.len())];
                let args: Vec<String> = (0..f.params).map(|_| self.expr(scope, 1)).collect();
                format!("{}({})", f.name, args.join(", "))
            }
            _ => format!("mstore({}, {})", self.expr(scope, 2), self.expr(scope, 2)),
        }
    }
}

/// A random Yul object: some functions, then the main code.
fn program(seed: u64) -> String {
    let mut rng = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(1));
    let nf = rng.below(4);
    let funs: Vec<Fun> = (0..nf)
        .map(|i| Fun { name: if i % 2 == 0 { format!("fun_{i}") } else { format!("g.{i}") }, params: rng.below(3), rets: rng.below(3) })
        .collect();
    let mut g = Gen { rng, funs: &funs, fresh: 0 };
    let mut code = String::new();
    for f in &funs {
        let ps: Vec<String> = (0..f.params).map(|_| g.name()).collect();
        let rs: Vec<String> = (0..f.rets).map(|_| g.name()).collect();
        let mut scope: Vec<String> = ps.iter().chain(rs.iter()).cloned().collect();
        let body = g.block(&mut scope, 3, false, true);
        let ret = if rs.is_empty() { String::new() } else { format!(" -> {}", rs.join(", ")) };
        code.push_str(&format!("function {}({}){ret} {body}\n", f.name, ps.join(", ")));
    }
    let mut scope = Vec::new();
    for _ in 0..1 + g.rng.below(5) {
        code.push_str(&g.stmt(&mut scope, 3, false, false));
        code.push('\n');
    }
    format!("object \"o\" {{ code {{\n{code}}} }}")
}

/// The token form `hddiff print` reads (proofs/Diff.lean).
fn tokens(funs: &[&hd_yul::FunctionDef], code: &Block) -> String {
    fn e(x: &Expr, o: &mut Vec<String>) {
        match x {
            Expr::Lit(l) => {
                o.push("L".into());
                o.push(l.value.to_string());
            }
            Expr::Ident(i) => {
                o.push("V".into());
                o.push(i.name.clone());
            }
            Expr::Call { name, args, .. } => {
                o.push("C".into());
                o.push(name.name.clone());
                o.push(args.len().to_string());
                for a in args {
                    e(a, o);
                }
            }
        }
    }
    fn b(x: &Block, o: &mut Vec<String>) {
        let ss: Vec<&Stmt> = x.stmts.iter().filter(|s| !matches!(s, Stmt::Function(_))).collect();
        o.push(ss.len().to_string());
        for st in ss {
            s(st, o);
        }
    }
    fn names(xs: &[hd_yul::Ident], o: &mut Vec<String>) {
        o.push(xs.len().to_string());
        o.extend(xs.iter().map(|x| x.name.clone()));
    }
    fn s(x: &Stmt, o: &mut Vec<String>) {
        match x {
            Stmt::Block(bl) => {
                o.push("B".into());
                b(bl, o);
            }
            Stmt::Function(_) => unreachable!(),
            Stmt::Let { vars, value, .. } => {
                o.push("D".into());
                names(vars, o);
                match value {
                    Some(v) => {
                        o.push("1".into());
                        e(v, o);
                    }
                    None => o.push("0".into()),
                }
            }
            Stmt::Assign { vars, value, .. } => {
                o.push("A".into());
                names(vars, o);
                e(value, o);
            }
            Stmt::Expr(x) => {
                o.push("E".into());
                e(x, o);
            }
            Stmt::If { cond, body, .. } => {
                o.push("I".into());
                e(cond, o);
                b(body, o);
            }
            Stmt::Switch { expr, cases, default, .. } => {
                o.push("S".into());
                e(expr, o);
                o.push(cases.len().to_string());
                for c in cases {
                    o.push(c.value.value.to_string());
                    b(&c.body, o);
                }
                match default {
                    Some(d) => {
                        o.push("1".into());
                        b(d, o);
                    }
                    None => o.push("0".into()),
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                o.push("F".into());
                b(init, o);
                e(cond, o);
                b(post, o);
                b(body, o);
            }
            Stmt::Break(_) => o.push("K".into()),
            Stmt::Continue(_) => o.push("N".into()),
            Stmt::Leave(_) => o.push("R".into()),
        }
    }
    let mut o = vec!["P".to_string(), funs.len().to_string()];
    for f in funs {
        o.push(f.name.name.clone());
        names(&f.params, &mut o);
        names(&f.returns, &mut o);
        b(&f.body, &mut o);
    }
    b(code, &mut o);
    o.join(" ")
}

/// Text the two printers may legitimately differ in: Cairo-Core has no
/// empty `else` (an empty switch default is no default) and no empty block
/// statement, so drop both before comparing.
fn normalize(s: &str) -> String {
    let mut lines: Vec<&str> = s.lines().collect();
    loop {
        let mut changed = false;
        let mut out: Vec<&str> = Vec::new();
        let mut i = 0;
        while i < lines.len() {
            let (a, b) = (lines[i].trim(), lines.get(i + 1).map(|l| l.trim()));
            if (a == "{" || a == "} else {") && b == Some("}") {
                if a == "{" {
                    i += 2;
                } else {
                    out.push(lines[i + 1]);
                    i += 2;
                }
                changed = true;
                continue;
            }
            out.push(lines[i]);
            i += 1;
        }
        lines = out;
        if !changed {
            break;
        }
    }
    lines.iter().map(|l| l.trim()).collect::<Vec<_>>().join("\n")
}

#[test]
fn printer_matches_lean() {
    let Some(exe) = hddiff() else { return };
    // The Lean model prints the lowering without any pass (dataprop too).
    unsafe { std::env::set_var("HD_NO_OPT", "all,dataprop") };
    let n: u64 = std::env::var("HD_LEAN_DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(2000);
    let t0 = std::time::Instant::now();
    let mut inputs = Vec::new();
    let mut rust = Vec::new();
    for seed in 0..n {
        let src = program(seed);
        let obj = hd_yul::parse_object(&src).unwrap_or_else(|e| panic!("generated Yul does not parse: {e}\n{src}"));
        let mut fns = Vec::new();
        for s in &obj.code.stmts {
            if let Stmt::Function(f) = s {
                fns.push(f);
            }
        }
        inputs.push(tokens(&fns, &obj.code));
        rust.push((src.clone(), hd_lower::lower::lower_object(&obj).unwrap_or_else(|e| panic!("{e}\n{src}"))));
    }
    let mut child = Command::new(&exe).arg("print").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let text = inputs.join("\n") + "\n";
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    let lean = String::from_utf8(out.stdout).unwrap();
    let lean: Vec<&str> = lean.split("<<<END>>>\n").collect();
    assert_eq!(lean.len(), rust.len() + 1, "hddiff printed {} programs for {}", lean.len() - 1, rust.len());
    let mut bad = 0;
    for (i, ((src, r), l)) in rust.iter().zip(&lean).enumerate() {
        if std::env::var("HD_LEAN_DIFF_SHOW").ok() == Some(i.to_string()) {
            eprintln!("--- Yul\n{src}\n--- Rust\n{r}\n--- Lean\n{l}");
        }
        if normalize(r) != normalize(l) {
            bad += 1;
            if bad <= 2 {
                eprintln!("program {i} differs\n--- Yul\n{src}\n--- Rust\n{r}\n--- Lean\n{l}");
            }
        }
    }
    // How many programs exercise each printer feature.
    let features = ["loop {", ": bool = loop {", "} else if", "} else {", ")?", "return Err(", "return;", "return (", "break true;", "if !(", "let mut", ") -> Result<", "if (", "if rt::word::is_zero(", "if !rt::word::is_zero(", "if !(!"];
    let counts: Vec<String> =
        features.iter().map(|f| format!("`{f}` {}", rust.iter().filter(|(_, r)| r.contains(f)).count())).collect();
    eprintln!("lean_diff: features: {}", counts.join(", "));
    eprintln!("lean_diff: {n} programs, {bad} differ, {:.2}s", t0.elapsed().as_secs_f64());
    assert_eq!(bad, 0, "{bad} of {n} programs print differently in Lean and Rust");
}

/// A-OUTLINE-RT's proof (proofs/Hyperdrive/OutlineEnv.lean,
/// `outline_correct_env`) covers the builtins of `OutlineEnvProof.full` and
/// assumes the lowering accepts no others (`HypsEnv.hNone`). Every builtin
/// of the Yul dialect (hd_yul::builtins), hyperdrive's slot hashes and two
/// names that are no builtin are called with their arity: the lowering
/// accepts the call exactly when Lean transcribes the name, and refuses the
/// others as unknown or "not supported by the lowering yet".
#[test]
fn builtins_match_lean() {
    let Some(exe) = hddiff() else { return };
    // Without the passes, which may drop a call whose value is unused.
    unsafe { std::env::set_var("HD_NO_OPT", "all,dataprop") };
    let out = Command::new(&exe).arg("builtins").output().unwrap();
    assert!(out.status.success(), "hddiff builtins failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let lean: Vec<&str> = text.split_whitespace().collect();
    let mut names: Vec<(&str, usize, usize)> = hd_yul::builtins::BUILTINS.to_vec();
    names.extend([("hd.slot_hash", 2, 1), ("hd.slot_hash_words", 2, 1), ("hd.slot_hash_word", 1, 1)]);
    names.extend([("verbatim_1i_1o", 1, 1), ("no_such_builtin", 1, 1)]);
    for n in &lean {
        assert!(names.iter().any(|(m, _, _)| m == n), "Lean transcribes `{n}`, which is no Yul builtin");
    }
    let mut bad = Vec::new();
    let mut accepted = 0;
    for &(name, a, r) in &names {
        // Immutables, libraries and objects are named by string literals.
        let args = match name {
            "setimmutable" => "1, \"x\", 3".to_string(),
            "loadimmutable" | "linkersymbol" | "datasize" | "dataoffset" => "\"x\"".to_string(),
            _ => (1..=a).map(|i| i.to_string()).collect::<Vec<_>>().join(", "),
        };
        let call = if r == 0 { format!("{name}({args})") } else { format!("pop({name}({args}))") };
        let src = format!("object \"o\" {{ code {{ function f() {{ {call} }} }} }}");
        let obj = hd_yul::parse_object(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let refused = match hd_lower::lower::lower_object(&obj) {
            Ok(_) => false,
            Err(e) => {
                let e = format!("{e:#}");
                if !e.contains("is not supported by the lowering yet") && !e.contains("unknown function") {
                    bad.push(format!("{name} (fails otherwise: {e})"));
                    continue;
                }
                true
            }
        };
        accepted += usize::from(!refused);
        if refused == lean.contains(&name) {
            bad.push(format!("{name} (lowering {}, Lean {})", if refused { "refuses" } else { "accepts" }, if refused { "transcribes" } else { "does not" }));
        }
    }
    eprintln!("lean_diff: {} names, {accepted} lowered, {} transcribed in Lean", names.len(), lean.len());
    assert!(bad.is_empty(), "the lowering and OutlineEnvProof.full disagree on: {}", bad.join(", "));
}

// ---------------------------------------------------------------------------
// Selector recognition: split.rs `Defs` against its Lean transcription
// (proofs/Hyperdrive/SplitSel.lean, `hddiff sel`). `HD_LEAN_SEL_N` sets the
// number of random programs (default 3000).

/// Pieces of dispatcher expressions, right and wrong.
fn sel_pick<'a>(r: &mut Rng, xs: &[&'a str]) -> &'a str {
    xs[r.below(xs.len())]
}

fn sel_zero(r: &mut Rng) -> String {
    sel_pick(r, &["0", "0", "z", "add(0, 0)", "sub(4, 4)", "4", "calldatasize()", "and(0, 1)", "fi(0)", "u"]).into()
}

fn sel_word0(r: &mut Rng, depth: usize) -> String {
    match r.below(8) {
        0..=3 => format!("calldataload({})", sel_zero(r)),
        4 => "w".into(),
        5 if depth > 0 => format!("fi({})", sel_word0(r, depth - 1)),
        6 => "mload(0)".into(),
        _ => "calldataload(0)".into(),
    }
}

fn sel_expr(r: &mut Rng, depth: usize) -> String {
    const D224: &str = "0x100000000000000000000000000000000000000000000000000000000";
    if depth == 0 {
        return sel_pick(r, &["s", "t", "shr(224, calldataload(0))", "c3"]).into();
    }
    let amt = |r: &mut Rng| -> String { sel_pick(r, &["224", "224", "0xe0", "k", "add(200, 24)", "225", "sub(225, 1)", "fi(224)"]).into() };
    let d = |r: &mut Rng| -> String { sel_pick(r, &[D224, D224, "shl(224, 1)", "d", "0x10000000000000000000000000000000000000000000000000000000"]).into() };
    let mask = |r: &mut Rng| -> String {
        sel_pick(r, &["0xffffffff", "0xffffffff", "0xffff", "0xffffffffffff", "not(0)", "m", "sub(shl(32, 1), 1)", "0xfffffffe"]).into()
    };
    match r.below(14) {
        0..=2 => format!("shr({}, {})", amt(r), sel_word0(r, depth)),
        3 => format!("div({}, {})", sel_word0(r, depth), d(r)),
        4 | 5 => format!("and({}, {})", sel_expr(r, depth - 1), mask(r)),
        6 => format!("and({}, {})", mask(r), sel_expr(r, depth - 1)),
        7 => format!("{}({})", sel_pick(r, &["fs", "fs", "fr", "fk", "fx", "fy", "fz", "fq"]), sel_word0(r, depth)),
        8 => format!("{}({})", sel_pick(r, &["fm", "fi", "fm"]), sel_expr(r, depth - 1)),
        9 => sel_pick(r, &["s", "t", "c3"]).into(),
        10 => format!("shr({})", amt(r)),
        11 => format!("add({}, 0)", sel_expr(r, depth - 1)),
        12 => format!("div({}, {})", d(r), sel_word0(r, depth)),
        _ => format!("shr({}, {})", sel_word0(r, depth), amt(r)),
    }
}

/// A value for variable `v`, by the role its name plays.
fn sel_value(r: &mut Rng, v: &str, depth: usize) -> String {
    match v {
        "z" | "u" => sel_zero(r),
        "k" => sel_pick(r, &["224", "add(200, 24)", "225", "z"]).into(),
        "d" => sel_pick(r, &["shl(224, 1)", "0x100000000000000000000000000000000000000000000000000000000", "4"]).into(),
        "m" => sel_pick(r, &["0xffffffff", "not(0)", "0xff"]).into(),
        "w" => sel_word0(r, depth),
        _ => sel_expr(r, depth),
    }
}

const SEL_VARS: &[&str] = &["z", "u", "k", "d", "m", "w", "s", "t"];

/// One-line functions (and near misses) the expressions call.
fn sel_function(r: &mut Rng) -> String {
    const D224: &str = "0x100000000000000000000000000000000000000000000000000000000";
    match r.below(12) {
        0 | 1 => "function fs(v) -> r { r := shr(224, v) }".into(),
        2 => format!("function fs(v) -> r {{ r := div(v, {D224}) }}"),
        3 => "function fi(v) -> r { r := v }".into(),
        4 => "function fm(v) -> r { r := and(v, 0xffffffff) }".into(),
        5 => "function fr(v) -> r { r := shr(r, v) }".into(),
        6 => "function fk(v) -> r { r := shr(k, v) }".into(),
        7 => "function fx(v, q) -> r { r := shr(224, v) }".into(),
        8 => "function fy(v) -> r { r := shr(224, v) sstore(0, 0) }".into(),
        9 => "function fz(v) -> r, q { r := shr(224, v) }".into(),
        10 => "function fq(v) -> r { q := shr(224, v) }".into(),
        _ => "function fs(v) -> r { r := shr(225, v) }".into(),
    }
}

const SEL_BODY: &str = "case 0x11 { sstore(0, 1) } case 0x22 { sstore(0, 2) } default { revert(0, 0) }";

fn sel_stmts(r: &mut Rng, depth: usize, n: usize, out: &mut String) {
    for _ in 0..n {
        let v = SEL_VARS[r.below(SEL_VARS.len())];
        match r.below(16) {
            0..=3 => out.push_str(&format!("let {v} := {}\n", sel_value(r, v, 2))),
            4 => out.push_str(&format!("{v} := {}\n", sel_value(r, v, 1))),
            5 => out.push_str(&format!("{v} := {v}\n")),
            6 => out.push_str(&format!("let {v}\n")),
            7 => out.push_str(&format!("let {v}, x{} := {}\n", r.below(3), if r.chance(1, 2) { "pair()".to_string() } else { sel_value(r, v, 2) })),
            8 if depth > 0 => {
                out.push_str("{\n");
                let k = 1 + r.below(3);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("}\n");
            }
            9 => out.push_str(&format!("{}\n", sel_function(r))),
            10 if depth > 0 => {
                out.push_str("if calldatasize() {\n");
                let k = 1 + r.below(3);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("}\n");
            }
            11 if depth > 0 => {
                out.push_str("for { ");
                let k = r.below(2);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("} lt(i, 2) { ");
                let k = r.below(2);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("} {\n");
                let k = 1 + r.below(2);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("}\n");
            }
            12 if depth > 0 => {
                out.push_str(&format!("switch {}\ncase 0x11 {{\n", sel_expr(r, 3)));
                let k = 1 + r.below(2);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("}\ndefault {\n");
                let k = r.below(2);
                sel_stmts(r, depth - 1, k, out);
                out.push_str("}\n");
            }
            13 => out.push_str(&format!("switch {} {SEL_BODY}\n", if r.chance(1, 2) { sel_word0(r, 2) } else { sel_value(r, v, 2) })),
            _ => out.push_str(&format!("switch {} {SEL_BODY}\n", sel_expr(r, 3))),
        }
    }
}

/// A random program around dispatcher expressions: variables declared,
/// redeclared, assigned, self-assigned, in nested scopes, one-line
/// functions and near misses, and chains as deep as the depth bound.
fn sel_program(seed: u64) -> String {
    let mut r = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) ^ 0x5e1);
    let mut out = String::new();
    if r.chance(1, 3) {
        // A chain c0 := .., c_i := c_{i-1}: resolution depth grows by one per link.
        let len = 10 + r.below(10);
        out.push_str(&format!("let c0 := {}\n", sel_expr(&mut r, 2)));
        for i in 1..=len {
            out.push_str(&format!("let c{i} := c{}\n", i - 1));
        }
        out.push_str(&format!("switch c{len} {SEL_BODY}\nswitch c{} {SEL_BODY}\n", len.saturating_sub(2)));
    }
    if r.chance(1, 4) {
        // Nested masks: `and` depth grows by one per level.
        let lv = 12 + r.below(8);
        let mut e = sel_expr(&mut r, 1);
        for _ in 0..lv {
            e = if r.chance(1, 2) { format!("and({e}, 0xffffffff)") } else { format!("and(0xffffffff, {e})") };
        }
        out.push_str(&format!("switch {e} {SEL_BODY}\n"));
    }
    let n = 2 + r.below(8);
    sel_stmts(&mut r, 3, n, &mut out);
    format!("object \"o\" {{ code {{\n{out}}} }}")
}

/// split.rs `dispatcher_shapes` and `one_line_functions_read_only_their_parameter`.
fn sel_fixed() -> Vec<String> {
    let body = SEL_BODY;
    [
        format!("switch shr(224, calldataload(0)) {body}"),
        format!("let _2 := 0 if iszero(lt(calldatasize(), 4)) {{ switch shr(224, calldataload(_2)) {body} }}"),
        format!("let _1 let k := 224 let s := shr(k, calldataload(_1)) switch s {body}"),
        format!("function shift_right_224_unsigned(value) -> newValue {{ newValue := shr(224, value) }} let selector := shift_right_224_unsigned(calldataload(0)) switch selector {body}"),
        format!("switch and(div(calldataload(0), 0x100000000000000000000000000000000000000000000000000000000), 0xffffffff) {body}"),
        format!("let _1 := 0 if 1 {{ _1 := _1 }} switch shr(224, calldataload(_1)) {body}"),
        format!("let z := 0 z := 4 switch shr(224, calldataload(z)) {body}"),
        format!("let z := 0 let z := 4 switch shr(224, calldataload(z)) {body}"),
        format!("switch shr(224, calldataload(4)) {body}"),
        format!("switch shr(225, calldataload(0)) {body}"),
        format!("switch and(shr(224, calldataload(0)), 0xffff) {body}"),
        format!("switch shr(224, calldataload(calldatasize())) {body}"),
        format!("let r := 224 function f(v) -> r {{ r := shr(r, v) }} switch f(calldataload(0)) {body}"),
        format!("let k := 224 function f(v) -> r {{ r := shr(k, v) }} switch f(calldataload(0)) {body}"),
        format!("function f(v) -> r {{ r := shr(224, v) }} switch f(calldataload(0)) {body}"),
    ]
    .into_iter()
    .map(|c| format!("object \"o\" {{ code {{ {c} }} }}"))
    .collect()
}

/// The functions of `b` in the order `collect_defs` meets them.
fn sel_fn_order<'a>(b: &'a Block, out: &mut Vec<&'a hd_yul::FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => out.push(f),
            Stmt::Block(b) | Stmt::If { body: b, .. } => sel_fn_order(b, out),
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    sel_fn_order(&c.body, out);
                }
                if let Some(d) = default {
                    sel_fn_order(d, out);
                }
            }
            Stmt::For { init, post, body, .. } => {
                sel_fn_order(init, out);
                sel_fn_order(post, out);
                sel_fn_order(body, out);
            }
            _ => {}
        }
    }
}

/// The switch expressions of the top-level code in the order `hddiff sel`
/// lists them (pre-order; cases, then default; for: init, post, body).
fn sel_switches<'a>(b: &'a Block, out: &mut Vec<&'a Expr>) {
    for s in &b.stmts {
        match s {
            Stmt::Block(b) | Stmt::If { body: b, .. } => sel_switches(b, out),
            Stmt::Switch { expr, cases, default, .. } => {
                out.push(expr);
                for c in cases {
                    sel_switches(&c.body, out);
                }
                if let Some(d) = default {
                    sel_switches(d, out);
                }
            }
            Stmt::For { init, post, body, .. } => {
                sel_switches(init, out);
                sel_switches(post, out);
                sel_switches(body, out);
            }
            _ => {}
        }
    }
}

fn sel_run(exe: &PathBuf, mutant: Option<&str>, input: &str) -> Vec<String> {
    let mut cmd = Command::new(exe);
    cmd.arg("sel");
    if let Some(m) = mutant {
        cmd.arg(m);
    }
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let text = input.to_string();
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    assert!(out.status.success(), "hddiff sel {mutant:?} failed");
    String::from_utf8(out.stdout).unwrap().lines().map(String::from).collect()
}

#[test]
fn selector_matches_lean() {
    use hd_lower::split::Defs;
    let Some(exe) = hddiff() else { return };
    let n: u64 = std::env::var("HD_LEAN_SEL_N").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let t0 = std::time::Instant::now();
    let mut srcs = sel_fixed();
    srcs.extend((0..n).map(sel_program));
    let mut inputs = Vec::new();
    let mut rust = Vec::new();
    let (mut yes, mut no, mut konst, mut word0) = (0usize, 0usize, 0usize, 0usize);
    for src in &srcs {
        let obj = hd_yul::parse_object(src).unwrap_or_else(|e| panic!("generated Yul does not parse: {e}\n{src}"));
        let mut fns = Vec::new();
        sel_fn_order(&obj.code, &mut fns);
        inputs.push(tokens(&fns, &obj.code));
        let d = Defs::of(&obj.code);
        let mut es = Vec::new();
        sel_switches(&obj.code, &mut es);
        let mut line = vec!["S".to_string()];
        for e in es {
            let (v, k, w) = (d.is_selector(e), d.konst(e, 0), d.word0(e, 0));
            if v { yes += 1 } else { no += 1 }
            konst += k.is_some() as usize;
            word0 += w as usize;
            line.push(format!("{}:{}:{}", v as u8, k.map_or("-".to_string(), |k| k.to_string()), w as u8));
        }
        rust.push(line.join(" "));
    }
    // The fixed cases give the verdicts split.rs's unit tests expect.
    let fixed: Vec<&str> = rust[..15].iter().map(|l| l.split(' ').nth(1).unwrap_or("")).collect();
    let want = [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    for (i, (f, w)) in fixed.iter().zip(want).enumerate() {
        assert!(f.starts_with(&format!("{w}:")), "fixed case {i}: {f}\n{}", srcs[i]);
    }
    let text = inputs.join("\n") + "\n";
    let lean = sel_run(&exe, None, &text);
    assert_eq!(lean.len(), rust.len(), "hddiff sel printed {} lines for {}", lean.len(), rust.len());
    let mut bad = 0;
    for (i, (r, l)) in rust.iter().zip(&lean).enumerate() {
        if r != l {
            bad += 1;
            if bad <= 3 {
                eprintln!("program {i} differs\n--- Yul\n{}\n--- Rust\n{r}\n--- Lean\n{l}", srcs[i]);
            }
        }
    }
    eprintln!(
        "lean_diff sel: {} programs ({} fixed), {} switches: {yes} selector, {no} not; konst defined {konst}, word0 {word0}; {bad} differ, {:.2}s",
        srcs.len(),
        15,
        yes + no,
        t0.elapsed().as_secs_f64()
    );
    assert_eq!(bad, 0, "{bad} of {} programs get different verdicts in Lean and Rust", srcs.len());
    // Mutation check: each deliberately wrong copy of the transcription must
    // disagree with split.rs on some program.
    let mut missed = Vec::new();
    for m in ["bound", "mask16", "noAndL", "loose", "selfAsg", "multi", "redecl", "let0"] {
        let out = sel_run(&exe, Some(m), &text);
        let diff = rust.iter().zip(&out).filter(|(r, l)| r != l).count();
        eprintln!("lean_diff sel: mutant {m}: {diff} programs differ");
        if diff == 0 {
            missed.push(m);
        }
    }
    assert!(missed.is_empty(), "mutants not detected: {missed:?}");
}
