//! Yul -> Cairo-Core lowering.
//!
//! The translation is syntax-directed; each rule is mirrored by the Lean
//! definition in `proofs/` (M6):
//!
//! | Yul                         | Cairo                                              |
//! |-----------------------------|----------------------------------------------------|
//! | value                       | `u256`                                             |
//! | `function f(a) -> r { B }`  | `fn f(ref ctx: Ctx, a: u256) -> Result<u256, Halt>`|
//! | `let x := e`                | `let mut x = e;` (args evaluated right-to-left)    |
//! | `x := e`                    | `x = e;`                                           |
//! | `if c { B }`                | `if !rt::word::is_zero(c) { B }` (= `c != 0`)      |
//! | `switch e case k { B } ...` | `let s = e; if s == k { B } else ...`              |
//! | `for {I} c {P} {B}`         | `{ I loop { if c == 0 { break; } B P } }`          |
//! | `leave`                     | `return Ok(returns);`                              |
//! | `return/stop`               | `return Err(Halt::..);`                            |
//! | `revert/invalid`            | `rt::ctx::revert(..)` / `invalid()`: a panic       |
//!
//! A function that cannot reach `return`/`stop` (crate::halts) returns its
//! values without `Result`, and its call sites have no `?`.
//! | user call `f(a)`            | `f(ref ctx, a)?`                                   |
//! | builtin `b(a)`              | `rt::..::b(..)` (one runtime function per builtin) |

use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;

use alloy_primitives::U256;
use anyhow::{Result, bail};
use hd_yul::{Block, Expr, FunctionDef, Ident, Literal, Object, Stmt};

/// Lower one Yul object's code into a Cairo module body (functions plus
/// `pub fn main(ref ctx: Ctx) -> Result<(), Halt>`).
pub fn lower_object(o: &Object) -> Result<String> {
    lower_object_with(o, &BTreeMap::new(), &[])
}

/// `lower_object`, with the functions in `stubs` (name -> outline class,
/// entry id) lowered as stubs that run them in their outline class
/// (crate::outline, rt::outline), and, for an outline class, an entry
/// `__hd_outlined_<i>(ref ctx, args) -> Result<Span<u256>, Halt>` for each
/// function of `entries`. Every other function is lowered as usual.
pub fn lower_object_with(o: &Object, stubs: &BTreeMap<String, (usize, usize)>, entries: &[String]) -> Result<String> {
    // The passes' proofs need well-scoped Yul without functions named like
    // builtins (crate::wf, proved sufficient in Pipeline/WF.lean).
    crate::wf::check_input(o)?;
    let o = &crate::passes::run(o);
    let mut fns: Vec<&FunctionDef> = Vec::new();
    collect_functions(&o.code, &mut fns);
    let mut seen = HashSet::new();
    let mut arity = BTreeMap::new();
    for f in &fns {
        if !seen.insert(f.name.name.as_str()) {
            bail!("Yul function `{}` is defined twice in object `{}`", f.name.name, o.name);
        }
        arity.insert(f.name.name.clone(), (f.params.len(), f.returns.len()));
    }

    // Nested creation objects of `o` (`new Child`), by object name.
    let children: HashSet<String> =
        o.objects.iter().filter(|c| child_name(&c.name).is_some()).map(|c| c.name.clone()).collect();
    let results = crate::halts::result_functions(&fns);
    let mut out = String::new();
    out.push_str("use super::super::rt;\nuse super::super::rt::{Ctx, Halt};\n\n");
    for f in &fns {
        if let Some(&(class, id)) = stubs.get(&f.name.name) {
            out.push_str(&stub(f, class, id, results.contains(&f.name.name)));
            out.push('\n');
            continue;
        }
        let mut l = Lowerer::new(&arity, &children, &results, f.returns.iter().map(|r| mangle_var(&r.name)).collect());
        l.in_result = results.contains(&f.name.name);
        out.push_str(&l.function(f)?);
        out.push('\n');
    }
    for (i, name) in entries.iter().enumerate() {
        let f = fns.iter().find(|f| f.name.name == *name).ok_or_else(|| anyhow::anyhow!("outlined function `{name}` not found"))?;
        let args: Vec<String> = (0..f.params.len()).map(|k| format!(", rt::outline::at(args, {k})")).collect();
        let call = format!("{}(ref ctx{}){}", mangle_fn(name), args.concat(), if results.contains(name) { "?" } else { "" });
        let (bind, vals) = match f.returns.len() {
            0 => (format!("{call};"), String::new()),
            1 => (format!("let r0 = {call};"), "r0".to_string()),
            n => {
                let rs: Vec<String> = (0..n).map(|k| format!("r{k}")).collect();
                (format!("let ({}) = {call};", rs.join(", ")), rs.join(", "))
            }
        };
        let _ = write!(
            out,
            "/// Entry {i} of this outline class: `{name}`.\nfn __hd_outlined_{i}(ref ctx: Ctx, args: Span<u256>) -> Result<Span<u256>, Halt> {{\n    {bind}\n    Ok(array![{vals}].span())\n}}\n\n"
        );
    }
    if !entries.is_empty() {
        let mut arms = String::new();
        for i in 0..entries.len() {
            let _ = writeln!(arms, "    if id == {i} {{\n        return __hd_outlined_{i}(ref ctx, args);\n    }}");
        }
        let _ = write!(
            out,
            "/// Run entry `id` of this outline class (rt::outline::enter, leave).\npub fn outlined(ref ctx: Ctx, id: felt252, args: Span<u256>) -> Result<Span<u256>, Halt> {{\n{arms}    core::panic_with_felt252('hd: bad outline entry')\n}}\n"
        );
    }
    let mut l = Lowerer::new(&arity, &children, &results, Vec::new());
    l.indent = 1;
    l.mutated = assigned_vars(&o.code);
    l.block_stmts(&o.code)?;
    let _ = write!(out, "pub fn main(ref ctx: Ctx) -> Result<(), Halt> {{\n{}    Ok(())\n}}\n", l.out);
    Ok(out)
}

fn collect_functions<'a>(b: &'a Block, out: &mut Vec<&'a FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.push(f);
                collect_functions(&f.body, out);
            }
            Stmt::Block(b) => collect_functions(b, out),
            Stmt::If { body, .. } => collect_functions(body, out),
            Stmt::For { init, post, body, .. } => {
                collect_functions(init, out);
                collect_functions(post, out);
                collect_functions(body, out);
            }
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    collect_functions(&c.body, out);
                }
                if let Some(d) = default {
                    collect_functions(d, out);
                }
            }
            _ => {}
        }
    }
}

/// Variables that are ever assigned after declaration (need `mut`).
fn assigned_vars(b: &Block) -> HashSet<String> {
    fn walk(b: &Block, out: &mut HashSet<String>) {
        for s in &b.stmts {
            match s {
                Stmt::Assign { vars, .. } => out.extend(vars.iter().map(|v| v.name.clone())),
                Stmt::Block(b) | Stmt::If { body: b, .. } => walk(b, out),
                Stmt::For { init, post, body, .. } => {
                    walk(init, out);
                    walk(post, out);
                    walk(body, out);
                }
                Stmt::Switch { cases, default, .. } => {
                    for c in cases {
                        walk(&c.body, out);
                    }
                    if let Some(d) = default {
                        walk(d, out);
                    }
                }
                // Nested function bodies have their own scope.
                _ => {}
            }
        }
    }
    let mut out = HashSet::new();
    walk(b, &mut out);
    out
}

/// Identifier escaping: injective and keyword-proof.
/// `_` -> `__`, `.` -> `_d`, `$` -> `_s`, then a prefix.
fn escape(name: &str) -> String {
    let mut s = String::with_capacity(name.len() + 4);
    for c in name.chars() {
        match c {
            '_' => s.push_str("__"),
            '.' => s.push_str("_d"),
            '$' => s.push_str("_s"),
            c => s.push(c),
        }
    }
    s
}

pub fn mangle_var(name: &str) -> String {
    format!("v_{}", escape(name))
}

pub fn mangle_fn(name: &str) -> String {
    format!("f_{}", escape(name))
}

fn lit(v: U256) -> String {
    if v < U256::from(1u64 << 32) { format!("{v}_u256") } else { format!("{v:#x}_u256") }
}

fn literal(l: &Literal) -> String {
    lit(l.value)
}

/// Felt encoding of a string literal's bytes (for immutable names).
/// `dataoffset("Child_12")` of a nested creation object: the Solidity
/// contract name `Child`. Deployed objects (`..._deployed`) are not children.
fn creation_object(e: &Expr, children: &HashSet<String>) -> Option<String> {
    let Expr::Call { name, args, .. } = e else { return None };
    let [Expr::Lit(l)] = args.as_slice() else { return None };
    if name.name != "dataoffset" || !children.contains(l.text.trim_matches('"')) {
        return None;
    }
    child_name(&l.text)
}

/// `"Child_12"` -> `Child`; `None` for deployed objects (`..._deployed`).
pub fn child_name(text: &str) -> Option<String> {
    let obj = text.trim_matches('"');
    if obj.ends_with("_deployed") {
        return None;
    }
    let base = match obj.rsplit_once('_') {
        Some((b, id)) if !id.is_empty() && id.chars().all(|c| c.is_ascii_digit()) => b,
        _ => obj,
    };
    Some(base.to_string())
}

fn literal_felt(l: &Literal) -> Result<String> {
    let bytes = l.value.to_be_bytes::<32>();
    let len = bytes.iter().rposition(|b| *b != 0).map_or(0, |p| p + 1);
    if len > 31 {
        bail!("immutable name longer than 31 bytes: {}", l.text);
    }
    let mut word = [0u8; 32];
    word[32 - len..].copy_from_slice(&bytes[..len]);
    Ok(format!("{:#x}", U256::from_be_bytes(word)))
}

struct LoopFrame {
    /// The body runs inside a value-returning wrapper loop (`continue`
    /// present): `break` becomes `break true`, `continue` becomes `break false`.
    wrapped: bool,
}

/// An outlined function's stub (crate::outline): same signature, its body
/// runs in outline class `class` as entry `id` (rt::outline::call). A
/// function without `Result` cannot end the frame successfully, so its
/// outlined run cannot either.
fn stub(f: &FunctionDef, class: usize, id: usize, result: bool) -> String {
    let params: Vec<String> = f.params.iter().map(|p| format!(", {}: u256", mangle_var(&p.name))).collect();
    let args: Vec<String> = f.params.iter().map(|p| mangle_var(&p.name)).collect();
    let n = f.returns.len();
    let ret_ty = match n {
        0 => "()".to_string(),
        1 => "u256".to_string(),
        n => format!("({})", vec!["u256"; n].join(", ")),
    };
    let sig_ret = if result { format!("Result<{ret_ty}, Halt>") } else { ret_ty };
    let call = format!("rt::outline::call(ref ctx, super::outline_class({class}), {id}, array![{}].span())", args.join(", "));
    let get = if result { format!("{call}?") } else { format!("rt::outline::values({call})") };
    let vals = match n {
        0 => "()".to_string(),
        1 => "rt::outline::at(r, 0)".to_string(),
        n => format!("({})", (0..n).map(|k| format!("rt::outline::at(r, {k})")).collect::<Vec<_>>().join(", ")),
    };
    let ret = if result { format!("Ok({vals})") } else { vals };
    let r = if n == 0 { "_r" } else { "r" };
    format!(
        "/// `{}` runs in outline class {class} (crate::outline).\npub fn {}(ref ctx: Ctx{}) -> {sig_ret} {{\n    let {r} = {get};\n    {ret}\n}}\n",
        f.name.name,
        mangle_fn(&f.name.name),
        params.concat()
    )
}

struct Lowerer<'a> {
    arity: &'a BTreeMap<String, (usize, usize)>,
    /// Names of the nested creation objects of the object being lowered.
    children: &'a HashSet<String>,
    /// User functions lowered with a `Result` (crate::halts).
    results: &'a HashSet<String>,
    /// The current function returns `Result` (always for `main`).
    in_result: bool,
    /// Mangled return variable names of the current function.
    returns: Vec<String>,
    mutated: HashSet<String>,
    out: String,
    indent: usize,
    tmp: usize,
    loops: Vec<LoopFrame>,
    /// Solidity range of the last `// @src` comment written.
    src: Option<hd_yul::SrcRange>,
}

impl<'a> Lowerer<'a> {
    fn new(
        arity: &'a BTreeMap<String, (usize, usize)>,
        children: &'a HashSet<String>,
        results: &'a HashSet<String>,
        returns: Vec<String>,
    ) -> Self {
        Lowerer { arity, children, results, in_result: true, returns, mutated: HashSet::new(), out: String::new(), indent: 0, tmp: 0, loops: Vec::new(), src: None }
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn fresh(&mut self, base: &str) -> String {
        self.tmp += 1;
        format!("{base}{}", self.tmp)
    }

    /// The current function's return value: `Ok(..)` of its return
    /// variables, or the bare values when it returns no `Result`.
    fn ok_returns(&self) -> String {
        let v = match self.returns.len() {
            0 => "()".to_string(),
            1 => self.returns[0].clone(),
            _ => format!("({})", self.returns.join(", ")),
        };
        if self.in_result { format!("Ok({v})") } else { v }
    }

    fn function(&mut self, f: &FunctionDef) -> Result<String> {
        self.mutated = assigned_vars(&f.body);
        self.src = None;
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                let m = if self.mutated.contains(&p.name) { "mut " } else { "" };
                format!("{m}{}: u256", mangle_var(&p.name))
            })
            .collect();
        let ret_ty = match f.returns.len() {
            0 => "()".to_string(),
            1 => "u256".to_string(),
            n => format!("({})", vec!["u256"; n].join(", ")),
        };
        let mut sig = format!("pub fn {}(ref ctx: Ctx", mangle_fn(&f.name.name));
        for p in &params {
            sig.push_str(", ");
            sig.push_str(p);
        }
        if self.in_result {
            let _ = write!(sig, ") -> Result<{ret_ty}, Halt> {{");
        } else {
            let _ = write!(sig, ") -> {ret_ty} {{");
        }
        self.line(&sig);
        self.indent += 1;
        for r in f.returns.clone() {
            let m = if self.mutated.contains(&r.name) { "mut " } else { "" };
            self.line(&format!("let {m}{}: u256 = 0;", mangle_var(&r.name)));
        }
        self.block_stmts(&f.body)?;
        let ok = self.ok_returns();
        self.line(&ok);
        self.indent -= 1;
        self.line("}");
        Ok(std::mem::take(&mut self.out))
    }

    fn block_stmts(&mut self, b: &Block) -> Result<()> {
        for s in &b.stmts {
            self.stmt(s)?;
        }
        Ok(())
    }

    fn nested(&mut self, open: &str, b: &Block) -> Result<()> {
        self.line(open);
        self.indent += 1;
        // A `@src` comment applies to the rest of its block only.
        let src = self.src;
        self.block_stmts(b)?;
        self.src = src;
        self.indent -= 1;
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        // Carry solc's `@src` (as a comment, so the compiled code is the
        // same): revert locations map Cairo lines back to Solidity. solc
        // attributes code it generates (checks, ABI coding) to an enclosing
        // range such as the whole contract; such a wider range keeps the
        // narrower one in force. An `if` takes its condition's range when
        // narrower (`require(a >= b, ..)` is `if lt(a, b) { revert }`).
        let src = match s {
            Stmt::If { cond, loc, .. } => narrower_src(cond, loc.src).or(loc.src),
            _ => s.loc().src,
        };
        if let Some(r) = src
            && self.src != Some(r)
            && !self.src.is_some_and(|c| contains(r, c))
            && !matches!(s, Stmt::Function(_))
        {
            self.src = Some(r);
            self.line(&format!("// @src {}:{}:{}", r.source, r.start, r.end));
        }
        match s {
            Stmt::Function(_) => Ok(()), // hoisted
            Stmt::Block(b) => {
                self.nested("{", b)?;
                self.line("}");
                Ok(())
            }
            Stmt::Let { vars, value, .. } => {
                let names: Vec<String> = vars
                    .iter()
                    .map(|v| {
                        let m = if self.mutated.contains(&v.name) { "mut " } else { "" };
                        format!("{m}{}", mangle_var(&v.name))
                    })
                    .collect();
                match value {
                    None => {
                        for n in names {
                            self.line(&format!("let {n}: u256 = 0;"));
                        }
                    }
                    Some(e) => {
                        let rhs = self.expr(e, vars.len())?;
                        if names.len() == 1 {
                            self.line(&format!("let {} = {rhs};", names[0]));
                        } else {
                            self.line(&format!("let ({}) = {rhs};", names.join(", ")));
                        }
                    }
                }
                Ok(())
            }
            Stmt::Assign { vars, value, .. } => {
                let rhs = self.expr(value, vars.len())?;
                if vars.len() == 1 {
                    self.line(&format!("{} = {rhs};", mangle_var(&vars[0].name)));
                } else {
                    let tmps: Vec<String> = vars.iter().map(|_| self.fresh("t")).collect();
                    self.line(&format!("let ({}) = {rhs};", tmps.join(", ")));
                    for (v, t) in vars.iter().zip(tmps) {
                        self.line(&format!("{} = {t};", mangle_var(&v.name)));
                    }
                }
                Ok(())
            }
            Stmt::If { cond, body, .. } => {
                let c = self.cond(cond)?;
                self.nested(&format!("if {c} {{"), body)?;
                self.line("}");
                Ok(())
            }
            Stmt::Switch { expr, cases, default, .. } => {
                let v = self.expr(expr, 1)?;
                let sw = self.fresh("sw");
                self.line(&format!("let {sw} = {v};"));
                let mut first = true;
                for c in cases {
                    let kw = if first { "if" } else { "} else if" };
                    first = false;
                    self.nested(&format!("{kw} {sw} == {} {{", literal(&c.value)), &c.body)?;
                }
                match default {
                    Some(d) if cases.is_empty() => {
                        self.nested("{", d)?;
                    }
                    Some(d) => {
                        self.nested("} else {", d)?;
                    }
                    None if cases.is_empty() => return Ok(()),
                    None => {}
                }
                self.line("}");
                Ok(())
            }
            Stmt::For { init, cond, post, body, .. } => self.for_loop(init, cond, post, body),
            Stmt::Break(_) => {
                if self.loops.last().is_some_and(|f| f.wrapped) {
                    self.line("break true;");
                } else {
                    self.line("break;");
                }
                Ok(())
            }
            Stmt::Continue(_) => {
                // With a wrapper, leaving the inner loop runs the post block.
                if self.loops.last().is_some_and(|f| f.wrapped) {
                    self.line("break false;");
                } else {
                    self.line("continue;");
                }
                Ok(())
            }
            Stmt::Leave(_) => {
                let ok = self.ok_returns();
                if ok == "()" {
                    self.line("return;");
                } else {
                    self.line(&format!("return {ok};"));
                }
                Ok(())
            }
            Stmt::Expr(e) => self.expr_stmt(e),
        }
    }

    fn for_loop(&mut self, init: &Block, cond: &Expr, post: &Block, body: &Block) -> Result<()> {
        self.line("{");
        self.indent += 1;
        self.block_stmts(init)?;
        self.line("loop {");
        self.indent += 1;
        let c = self.cond(cond)?;
        self.line(&format!("if !({c}) {{ break; }}"));
        if contains_continue(body) {
            // `continue` must still run `post`: run the body in an inner
            // loop whose value says whether the outer loop stops
            // (`break` -> `break true`, `continue` and the end -> `break false`).
            let stop = self.fresh("stop");
            self.loops.push(LoopFrame { wrapped: true });
            self.line(&format!("let {stop}: bool = loop {{"));
            self.indent += 1;
            self.block_stmts(body)?;
            self.line("break false;");
            self.indent -= 1;
            self.line("};");
            self.loops.pop();
            self.line(&format!("if {stop} {{ break; }}"));
        } else {
            self.loops.push(LoopFrame { wrapped: false });
            self.block_stmts(body)?;
            self.loops.pop();
        }
        // `post` cannot contain break/continue; lower it under a plain frame.
        self.loops.push(LoopFrame { wrapped: false });
        self.block_stmts(post)?;
        self.loops.pop();
        self.indent -= 1;
        self.line("};");
        self.indent -= 1;
        self.line("}");
        Ok(())
    }

    /// Lower a condition (`if`, `for`) to a Cairo `bool` meaning `c != 0`.
    ///
    /// The comparison builtins return 0 or 1 (`lt(a, b) = 1` exactly when
    /// a < b, and so on), so `lt(a, b) != 0` is `a < b`, `eq(a, b) != 0`
    /// is `a == b`, and `iszero(x) != 0` is `x == 0`, which for a
    /// comparison x is the negated comparison. This skips building the
    /// 0/1 word and testing it. Arguments are evaluated as for the call.
    fn cond(&mut self, e: &Expr) -> Result<String> {
        if let Expr::Call { name, args, .. } = e {
            let n = name.name.as_str();
            if !self.arity.contains_key(n) {
                match (n, args.len()) {
                    ("lt" | "gt" | "eq", 2) => {
                        let a = self.args(args)?;
                        let op = match n {
                            "lt" => "<",
                            "gt" => ">",
                            _ => "==",
                        };
                        return Ok(format!("({} {op} {})", a[0], a[1]));
                    }
                    ("iszero", 1) => {
                        if let Expr::Call { name: inner, args: ia, .. } = &args[0] {
                            if !self.arity.contains_key(&inner.name)
                                && matches!((inner.name.as_str(), ia.len()), ("lt" | "gt" | "eq", 2) | ("iszero", 1))
                            {
                                let c = self.cond(&args[0])?;
                                return Ok(format!("!{c}"));
                            }
                        }
                        let a = self.args(args)?;
                        return Ok(format!("rt::word::is_zero({})", a[0]));
                    }
                    _ => {}
                }
            }
        }
        let c = self.expr(e, 1)?;
        Ok(format!("!rt::word::is_zero({c})"))
    }

    /// Lower an expression whose value is used, emitting temporaries for
    /// nested calls in Yul's right-to-left argument order. Returns Cairo
    /// source for the value.
    fn expr(&mut self, e: &Expr, want: usize) -> Result<String> {
        match e {
            Expr::Lit(l) if l.kind == hd_yul::LitKind::LongString => {
                bail!("string literal longer than 32 bytes used as a value: {}", l.text)
            }
            Expr::Lit(l) => Ok(literal(l)),
            Expr::Ident(i) => Ok(mangle_var(&i.name)),
            Expr::Call { name, args, .. } => {
                let (_, rets) = self.call_arity(name, args.len())?;
                if rets != want {
                    bail!("`{}` returns {rets} value(s), {want} expected", name.name);
                }
                self.call(name, args)
            }
        }
    }

    /// Lower call arguments to atoms, right to left.
    fn args(&mut self, args: &[Expr]) -> Result<Vec<String>> {
        let mut atoms = vec![String::new(); args.len()];
        for (i, a) in args.iter().enumerate().rev() {
            atoms[i] = match a {
                Expr::Lit(_) | Expr::Ident(_) => self.expr(a, 1)?,
                Expr::Call { .. } => {
                    let v = self.expr(a, 1)?;
                    let t = self.fresh("t");
                    self.line(&format!("let {t} = {v};"));
                    t
                }
            };
        }
        Ok(atoms)
    }

    fn call_arity(&self, name: &Ident, nargs: usize) -> Result<(usize, usize)> {
        let (a, r) = match self.arity.get(&name.name) {
            Some(&ar) => ar,
            None if name.name == crate::slots::SLOT_HASH || name.name == crate::slots::SLOT_HASH_WORDS => (2, 1),
            None if name.name == crate::slots::SLOT_HASH_WORD => (1, 1),
            None => hd_yul::builtins::arity(&name.name)
                .ok_or_else(|| anyhow::anyhow!("unknown function `{}`", name.name))?,
        };
        if a != nargs {
            bail!("`{}` takes {a} argument(s), got {nargs}", name.name);
        }
        Ok((a, r))
    }

    fn expr_stmt(&mut self, e: &Expr) -> Result<()> {
        let Expr::Call { name, args, .. } = e else {
            bail!("expression statement must be a call");
        };
        let (_, rets) = self.call_arity(name, args.len())?;
        if rets != 0 {
            bail!("result of `{}` is unused (Yul requires `pop`)", name.name);
        }
        let s = self.call(name, args)?;
        if !s.is_empty() {
            self.line(&format!("{s};"));
        }
        Ok(())
    }

    /// Lower a call. Returns the call expression; statement-like builtins
    /// emit their code directly and return an empty string.
    fn call(&mut self, name: &Ident, args: &[Expr]) -> Result<String> {
        let n = name.name.as_str();
        if self.arity.contains_key(n) {
            let a = self.args(args)?;
            let mut s = format!("{}(ref ctx", mangle_fn(n));
            for x in a {
                s.push_str(", ");
                s.push_str(&x);
            }
            s.push_str(if self.results.contains(n) { ")?" } else { ")" });
            return Ok(s);
        }
        // Builtins whose arguments are names, not values.
        match n {
            // Of a nested creation object: its embedded EVM creation code
            // (offsets are relative to that code, so dataoffset is 0).
            "datasize" => {
                if let Some(Expr::Lit(l)) = args.first() {
                    if let Some(child) = self.children.contains(l.text.trim_matches('"')).then(|| child_name(&l.text)).flatten() {
                        return Ok(format!("super::children::code(selector!(\"{child}\")).len.into()"));
                    }
                }
                return Ok(format!("rt::ctx::{n}()"));
            }
            "dataoffset" => return Ok(format!("rt::ctx::{n}()")),
            "setimmutable" => {
                let Expr::Lit(key) = &args[1] else { bail!("setimmutable needs a literal name") };
                let key = literal_felt(key)?;
                let mut a = self.args(&args[2..])?;
                return Ok(format!("rt::env::setimmutable({key}, {})", a.remove(0)));
            }
            "loadimmutable" => {
                let Expr::Lit(key) = &args[0] else { bail!("loadimmutable needs a literal name") };
                return Ok(format!("rt::env::loadimmutable(ref ctx, {})", literal_felt(key)?));
            }
            // A library's address: registered in the alias registry under
            // the library name (HD0171).
            "linkersymbol" => {
                let Expr::Lit(l) = &args[0] else { bail!("linkersymbol needs a literal name") };
                let path = l.text.trim_matches('"');
                let lib = path.rsplit(':').next().unwrap_or(path);
                return Ok(format!("rt::env::linkersymbol(selector!(\"{lib}\"))"));
            }
            // Copying a nested creation object (`new Child(...)`): copy its
            // EVM creation code and remember which contract the next
            // `create` deploys (rt::create).
            "datacopy" => {
                if let Some(child) = creation_object(&args[1], self.children) {
                    let a = self.args(args)?;
                    return Ok(format!(
                        "rt::create::prepare(ref ctx, selector!(\"{child}\"), super::children::code(selector!(\"{child}\")), {}, {}, {})",
                        a[0], a[1], a[2]
                    ));
                }
            }
            _ => {}
        }
        let a = self.args(args)?;
        let a = |i: usize| a[i].clone();
        let pure = |f: &str, n: usize| format!("rt::word::{f}({})", (0..n).map(a).collect::<Vec<_>>().join(", "));
        let ctxf = |f: &str, n: usize| {
            let mut s = format!("rt::ctx::{f}(ref ctx");
            for i in 0..n {
                s.push_str(", ");
                s.push_str(&a(i));
            }
            s.push(')');
            s
        };
        let env = |f: &str, n: usize| format!("rt::env::{f}({})", (0..n).map(a).collect::<Vec<_>>().join(", "));
        Ok(match n {
            "add" | "sub" | "mul" | "div" | "sdiv" | "smod" | "exp" | "lt" | "gt" | "slt" | "sgt" | "eq" | "and"
            | "or" | "xor" | "byte" | "shl" | "shr" | "sar" | "signextend" => pure(n, 2),
            "mod" => pure("mod_", 2),
            "not" | "iszero" | "clz" => pure(n, 1),
            "addmod" | "mulmod" => pure(n, 3),
            "pop" => {
                self.line(&format!("let _ = {};", a(0)));
                String::new()
            }
            // At a literal offset the inlined runtime function folds to a
            // couple of dictionary accesses; at a computed one the shared,
            // never-inlined copy (`*_at`, same function) is smaller.
            "mload" if !matches!(&args[0], Expr::Lit(_)) => ctxf("mload_at", 1),
            "mstore" if !matches!(&args[0], Expr::Lit(_)) => ctxf("mstore_at", 2),
            "mload" | "calldataload" => ctxf(n, 1),
            "mstore" | "mstore8" => ctxf(n, 2),
            "msize" | "calldatasize" | "returndatasize" | "codesize" => ctxf(n, 0),
            "mcopy" | "calldatacopy" | "codecopy" => ctxf(n, 3),
            "datacopy" => ctxf("codecopy", 3),
            "returndatacopy" => ctxf(n, 3),
            "keccak256" => ctxf(n, 2),
            // Introduced by the slot hashing pass (crate::slots), not by solc.
            crate::slots::SLOT_HASH => ctxf("slot_hash", 2),
            // Introduced by memory forwarding (crate::memfwd, M6).
            crate::slots::SLOT_HASH_WORDS => format!("rt::ctx::slot_hash_words({}, {})", a(0), a(1)),
            crate::slots::SLOT_HASH_WORD => format!("rt::ctx::slot_hash_word({})", a(0)),
            "memoryguard" => format!("rt::ctx::memoryguard({})", a(0)),
            "sload" | "tload" => env(n, 1),
            "sstore" | "tstore" => format!("rt::env::{n}(ref ctx, {}, {})", a(0), a(1)),
            "create" => format!("rt::create::create(ref ctx, {}, {}, {})", a(0), a(1), a(2)),
            "create2" => format!("rt::create::create2(ref ctx, {}, {}, {}, {})", a(0), a(1), a(2), a(3)),
            "delegatecall" => format!("rt::call::delegatecall(ref ctx, {})", (0..6).map(a).collect::<Vec<_>>().join(", ")),
            "call" => format!("rt::call::call(ref ctx, {})", (0..7).map(a).collect::<Vec<_>>().join(", ")),
            "staticcall" => format!("rt::call::staticcall(ref ctx, {})", (0..6).map(a).collect::<Vec<_>>().join(", ")),
            "extcodesize" | "extcodehash" | "balance" => env(n, 1),
            // HD0142: zero bytes (no hyperdrive contract has EVM bytecode).
            "extcodecopy" => format!("rt::ctx::extcodecopy(ref ctx, {}, {}, {}, {})", a(0), a(1), a(2), a(3)),
            // HD0155: the block hash BLOCKHASH_LAG blocks back.
            "prevrandao" | "difficulty" => "rt::env::prevrandao()".into(),
            "selfbalance" => env(n, 0),
            "callvalue" => ctxf(n, 0),
            // The frame remembers its caller's alias (rt::env::caller).
            "caller" => "rt::env::caller(ref ctx)".into(),
            "address" | "origin" | "timestamp" | "number" | "chainid" | "coinbase" | "gas" => {
                env(n, 0)
            }
            // HD0153: Starknet serves block hashes from 10 blocks back.
            "blockhash" => env(n, 1),
            "gaslimit" | "basefee" | "gasprice" | "blobbasefee" => "rt::env::zero()".into(),
            "blobhash" => {
                self.line(&format!("let _ = {};", a(0)));
                "rt::env::zero()".into()
            }
            "log0" | "log1" | "log2" | "log3" | "log4" => {
                let topics: Vec<String> = (2..args.len()).map(a).collect();
                format!("rt::env::log(ref ctx, {}, {}, array![{}].span())", a(0), a(1), topics.join(", "))
            }
            "return" => {
                self.line(&format!("return Err(rt::ctx::halt_return(ref ctx, {}, {}));", a(0), a(1)));
                String::new()
            }
            // Failing halts panic with the revert data at once (crate::halts).
            "revert" => {
                self.line(&format!("rt::ctx::revert(ref ctx, {}, {});", a(0), a(1)));
                String::new()
            }
            "selfdestruct" => {
                self.line(&format!("rt::env::selfdestruct(ref ctx, {});", a(0)));
                self.line("return Err(Halt::Stop);");
                String::new()
            }
            "stop" => {
                self.line("return Err(Halt::Stop);");
                String::new()
            }
            "invalid" => {
                self.line("rt::ctx::invalid();");
                String::new()
            }
            other => bail!("`{other}` is not supported by the lowering yet; see `hyperdrive check`"),
        })
    }
}

fn contains_continue(b: &Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Continue(_) => true,
        Stmt::Block(b) | Stmt::If { body: b, .. } => contains_continue(b),
        Stmt::Switch { cases, default, .. } => {
            cases.iter().any(|c| contains_continue(&c.body)) || default.as_ref().is_some_and(contains_continue)
        }
        // A nested loop owns its continues.
        _ => false,
    })
}

/// `outer` strictly contains `inner` (same source).
fn contains(outer: hd_yul::SrcRange, inner: hd_yul::SrcRange) -> bool {
    outer != inner && outer.source == inner.source && outer.start <= inner.start && inner.end <= outer.end
}

/// The widest `@src` range in `e` strictly inside `within` (any range
/// when `within` is unknown): for a condition, the whole Solidity
/// expression rather than one operand. Ties go to the first in pre-order.
fn narrower_src(e: &Expr, within: Option<hd_yul::SrcRange>) -> Option<hd_yul::SrcRange> {
    let mut best: Option<hd_yul::SrcRange> = e.loc().src.filter(|r| within.is_none_or(|w| contains(w, *r)));
    if let Expr::Call { args, .. } = e {
        for r in args.iter().filter_map(|a| narrower_src(a, within)) {
            if best.is_none_or(|b| r.end - r.start > b.end - b.start) {
                best = Some(r);
            }
        }
    }
    best
}
