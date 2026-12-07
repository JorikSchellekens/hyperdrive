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
    // The Lean model prints the lowering without the optimisation passes.
    unsafe { std::env::set_var("HD_NO_OPT", "all") };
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
    unsafe { std::env::set_var("HD_NO_OPT", "all") };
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
