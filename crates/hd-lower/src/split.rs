//! Class splitting: a Yul -> Yul pass, separate from the lowering.
//!
//! Starknet refuses classes over 81,920 CASM felts, and a contract's whole
//! runtime object lowers into one class. When it does not fit, `build`
//! splits it by function selector. solc's runtime object dispatches with a
//! single `switch shr(224, calldataload(0))` (the selector is recognised
//! by value, not by spelling, see [`Defs::is_selector`]: solc versions
//! write `let _2 := 0 ... calldataload(_2)`, a selector variable,
//! `shift_right_224_unsigned(..)` or `div(.., 2^224)`); each class gets a copy of the
//! runtime object in which the bodies of the cases it does not serve are
//! replaced by `invalid()`, and the main class's entry points send a call
//! whose selector belongs to a part class to that class by library call
//! (same storage, same caller, same contract address).
//!
//! Why the behaviour is unchanged: a case body runs only when the switch
//! value equals its selector, and the router computes that same value,
//! `shr(224, calldataload(0))` of the (zero-padded) calldata, before running
//! any code. A call routed to part k therefore can only reach case k's
//! bodies or code outside the switch, both kept in part k verbatim; every
//! `invalid()` the pass introduced is unreachable in the class that holds it.
//! The constructor (creation object) can move to its own part class too:
//! it runs once, at deployment.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, Ident, Object, Stmt};

/// How a contract is split. Stored by `build` as `out/<Contract>/split.json`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Plan {
    /// The constructor runs in another class than the main one: its own
    /// (`<C>_Ctor`), or part `ctor_part` when that is not 0.
    pub ctor: bool,
    /// With `ctor`: the part class (1-based) that also holds the
    /// constructor, or 0 for a class of its own.
    pub ctor_part: usize,
    /// Selectors served by each part class (the main class serves the rest).
    pub parts: Vec<Vec<U256>>,
    /// Yul functions of the runtime object run in outline classes (see
    /// crate::outline): the functions of each outline class.
    pub outline: Vec<Vec<String>>,
    /// Deployed class hashes (hex), in `class_names` order. Empty until the
    /// parts are compiled; the local runner uses Cairo's test class hashes
    /// instead.
    pub hashes: Vec<String>,
}

impl Plan {
    pub fn is_split(&self) -> bool {
        self.ctor || !self.parts.is_empty() || !self.outline.is_empty()
    }

    /// The constructor has a class of its own.
    pub fn ctor_class(&self) -> bool {
        self.ctor && self.ctor_part == 0
    }

    /// Names of the split classes in `hashes` order: `<ident>_Ctor` (if the
    /// constructor has its own class), `<ident>_P1`, ..., then the outline
    /// classes `<ident>_O1`, ....
    pub fn class_names(&self, ident: &str) -> Vec<String> {
        let mut names = Vec::new();
        if self.ctor_class() {
            names.push(format!("{ident}_Ctor"));
        }
        names.extend((1..=self.parts.len()).map(|i| format!("{ident}_P{i}")));
        names.extend((1..=self.outline.len()).map(|i| format!("{ident}_O{i}")));
        names
    }

    /// Index in `class_names` of the class running the constructor (with `ctor`).
    pub fn ctor_index(&self) -> usize {
        if self.ctor_part == 0 { 0 } else { self.part_index(self.ctor_part) }
    }

    /// Index in `class_names` of part `k` (1-based).
    pub fn part_index(&self, k: usize) -> usize {
        usize::from(self.ctor_class()) + k - 1
    }

    /// Index in `class_names` of outline class `k` (1-based).
    pub fn outline_index(&self, k: usize) -> usize {
        usize::from(self.ctor_class()) + self.parts.len() + k - 1
    }

    /// The outline class (1-based) running Yul function `f`, if any.
    pub fn outlined(&self, f: &str) -> Option<usize> {
        self.outline.iter().position(|o| o.iter().any(|n| n == f)).map(|i| i + 1)
    }

    pub fn to_json(&self) -> String {
        let parts: Vec<Vec<String>> = self.parts.iter().map(|p| p.iter().map(|s| format!("{s:#010x}")).collect()).collect();
        let parts = parts.iter().map(|p| format!("[{}]", p.iter().map(|s| format!("\"{s}\"")).collect::<Vec<_>>().join(", ")));
        let ctor_part = if self.ctor_part != 0 { format!("\n  \"ctor_part\": {},", self.ctor_part) } else { String::new() };
        let outline = if self.outline.is_empty() {
            String::new()
        } else {
            let o: Vec<String> =
                self.outline.iter().map(|o| format!("[{}]", o.iter().map(|f| format!("\"{f}\"")).collect::<Vec<_>>().join(", "))).collect();
            format!("\n  \"outline\": [{}],", o.join(", "))
        };
        format!(
            "{{\n  \"ctor\": {},{ctor_part}\n  \"parts\": [{}],{outline}\n  \"hashes\": [{}]\n}}\n",
            self.ctor,
            parts.collect::<Vec<_>>().join(", "),
            self.hashes.iter().map(|h| format!("\"{h}\"")).collect::<Vec<_>>().join(", ")
        )
    }

    /// Parse `to_json`'s output (a tiny fixed format).
    pub fn from_json(s: &str) -> Option<Plan> {
        let field = |name: &str| -> Option<&str> {
            let i = s.find(&format!("\"{name}\""))?;
            let rest = &s[i + name.len() + 2..];
            let rest = &rest[rest.find(':')? + 1..];
            Some(rest)
        };
        let ctor = field("ctor")?.trim_start().starts_with("true");
        let ctor_part = field("ctor_part")
            .map(|t| t.trim_start().chars().take_while(|c| c.is_ascii_digit()).collect::<String>())
            .and_then(|t| t.parse().ok())
            .unwrap_or(0);
        let list = |text: &str| -> Vec<String> {
            text.split('"').skip(1).step_by(2).map(str::to_string).collect()
        };
        // The groups of a list of lists: `[[..], [..]]`, up to the next field.
        let groups = |name: &str| -> Option<Vec<Vec<String>>> {
            let Some(text) = field(name) else { return Some(Vec::new()) };
            let end = text.find("\n  \"").unwrap_or(text.len());
            let mut out = Vec::new();
            for group in text[..end].split('[').skip(2) {
                out.push(list(&group[..group.find(']')?]));
            }
            Some(out)
        };
        let parts = groups("parts")?
            .iter()
            .map(|g| g.iter().filter_map(|h| U256::from_str_radix(h.trim_start_matches("0x"), 16).ok()).collect())
            .collect();
        let outline = groups("outline")?;
        let hashes_text = field("hashes")?;
        let hashes = list(&hashes_text[..hashes_text.find(']')?]);
        Some(Plan { ctor, ctor_part, parts, outline, hashes })
    }
}

/// What the selector recognition may substitute: variables of the object's
/// code outside functions that are declared exactly once, by a
/// single-variable `let`, and never assigned (their value at every use is
/// the one the `let` computed; solc never shadows, and a use outside a
/// function can only see declarations outside functions), and the object's
/// one-line functions `function f(p) -> r { r := e }`.
#[derive(Default)]
pub struct Defs {
    vars: HashMap<String, Option<Expr>>,
    fns: HashMap<String, (String, Expr)>,
}

type Decls = HashMap<String, (usize, Option<Expr>, bool)>;

fn collect_defs(b: &Block, decl: &mut Decls, assigned: &mut BTreeSet<String>, fns: &mut HashMap<String, (String, Expr)>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { vars, value, .. } => {
                for v in vars {
                    let e = decl.entry(v.name.clone()).or_insert((0, None, true));
                    e.0 += 1;
                    e.1 = value.clone();
                    e.2 &= vars.len() == 1;
                }
            }
            // `x := x` (solc emits it, e.g. Morpho Blue with 0.8.19) leaves x unchanged.
            Stmt::Assign { vars, value: Expr::Ident(i), .. } if vars.len() == 1 && vars[0].name == i.name => {}
            Stmt::Assign { vars, .. } => assigned.extend(vars.iter().map(|v| v.name.clone())),
            Stmt::Block(b) | Stmt::If { body: b, .. } => collect_defs(b, decl, assigned, fns),
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    collect_defs(&c.body, decl, assigned, fns);
                }
                if let Some(d) = default {
                    collect_defs(d, decl, assigned, fns);
                }
            }
            Stmt::For { init, post, body, .. } => {
                collect_defs(init, decl, assigned, fns);
                collect_defs(post, decl, assigned, fns);
                collect_defs(body, decl, assigned, fns);
            }
            Stmt::Function(f) => {
                if let ([p], [r], [Stmt::Assign { vars, value, .. }]) = (&f.params[..], &f.returns[..], &f.body.stmts[..])
                    && vars.len() == 1
                    && vars[0].name == r.name
                    && only_ident(value, &p.name)
                {
                    fns.insert(f.name.name.clone(), (p.name.clone(), value.clone()));
                }
            }
            _ => {}
        }
    }
}

/// `e` mentions no identifier but `p`. A one-line function body that reads
/// its return variable or anything else would not mean the same after
/// substitution (solc's one-line functions read only their parameter).
fn only_ident(e: &Expr, p: &str) -> bool {
    match e {
        Expr::Ident(i) => i.name == p,
        Expr::Call { args, .. } => args.iter().all(|a| only_ident(a, p)),
        _ => true,
    }
}

impl Defs {
    pub fn of(code: &Block) -> Defs {
        let mut decl = Decls::new();
        let mut assigned = BTreeSet::new();
        let mut fns = HashMap::new();
        collect_defs(code, &mut decl, &mut assigned, &mut fns);
        let vars = decl
            .into_iter()
            .filter(|(n, (k, _, single))| *k == 1 && *single && !assigned.contains(n))
            .map(|(n, (_, v, _))| (n, v))
            .collect();
        Defs { vars, fns }
    }

    /// The expression `e` stands for: a substitutable variable's value
    /// (a `let` without value is 0), a one-line function applied to its
    /// argument, or `e` itself.
    pub fn resolve(&self, e: &Expr, depth: usize) -> Option<Expr> {
        if depth > 16 {
            return None;
        }
        match e {
            Expr::Ident(i) => match self.vars.get(&i.name)? {
                Some(v) => self.resolve(v, depth + 1),
                None => Some(Expr::Lit(hd_yul::Literal { value: U256::ZERO, kind: hd_yul::LitKind::Number, text: "0".into(), loc: i.loc })),
            },
            Expr::Call { name, args, .. } if args.len() == 1 && self.fns.contains_key(&name.name) => {
                let (p, body) = &self.fns[&name.name];
                let arg = self.resolve(&args[0], depth + 1)?;
                self.resolve(&subst(body, p, &arg), depth + 1)
            }
            _ => Some(e.clone()),
        }
    }

    /// `e`'s value if it is a compile-time constant: literals, constant
    /// variables and pure builtins of constants (fold::eval, the EVM's
    /// definitions).
    pub fn konst(&self, e: &Expr, depth: usize) -> Option<U256> {
        if depth > 16 {
            return None;
        }
        match self.resolve(e, depth)? {
            Expr::Lit(l) if l.kind != hd_yul::LitKind::LongString => Some(l.value),
            Expr::Call { name, args, .. } => {
                let a = args.iter().map(|a| self.konst(a, depth + 1)).collect::<Option<Vec<_>>>()?;
                crate::fold::eval(&name.name, &a)
            }
            _ => None,
        }
    }

    /// `e` is `calldataload(z)` with z the constant 0: the first calldata word.
    pub fn word0(&self, e: &Expr, depth: usize) -> bool {
        matches!(self.resolve(e, depth), Some(Expr::Call { name, args, .. })
            if name.name == "calldataload" && args.len() == 1 && self.konst(&args[0], depth + 1) == Some(U256::ZERO))
    }

    /// `e` always equals the dispatcher value `shr(224, calldataload(0))`:
    /// that expression, `div(calldataload(0), 2^224)` (the same word), or
    /// either masked with `and(.., m)` where m keeps the low 32 bits (the
    /// value is below 2^32), through substitutable variables, constants and
    /// one-line functions (shift_right_224_unsigned).
    pub fn is_selector(&self, e: &Expr) -> bool {
        self.selector_at(e, 0)
    }

    fn selector_at(&self, e: &Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        let Some(Expr::Call { name, args, .. }) = self.resolve(e, depth) else { return false };
        if args.len() != 2 {
            return false;
        }
        let low32 = U256::from(0xffff_ffffu64);
        let mask = |a: &Expr| self.konst(a, depth + 1).is_some_and(|m| m & low32 == low32);
        match name.name.as_str() {
            "shr" => self.konst(&args[0], depth + 1) == Some(U256::from(224)) && self.word0(&args[1], depth + 1),
            "div" => self.konst(&args[1], depth + 1) == Some(U256::from(1) << 224) && self.word0(&args[0], depth + 1),
            "and" => (mask(&args[1]) && self.selector_at(&args[0], depth + 1)) || (mask(&args[0]) && self.selector_at(&args[1], depth + 1)),
            _ => false,
        }
    }
}

/// `e` with the identifier `p` replaced by `v`.
fn subst(e: &Expr, p: &str, v: &Expr) -> Expr {
    match e {
        Expr::Ident(i) if i.name == p => v.clone(),
        Expr::Call { name, args, loc } => Expr::Call { name: name.clone(), args: args.iter().map(|a| subst(a, p, v)).collect(), loc: *loc },
        _ => e.clone(),
    }
}

/// Visit every block of `b` (not entering function bodies when `fns` is false).
fn blocks_mut(b: &mut Block, f: &mut dyn FnMut(&mut Stmt)) {
    for s in &mut b.stmts {
        f(s);
        match s {
            Stmt::Block(b) => blocks_mut(b, f),
            Stmt::If { body, .. } => blocks_mut(body, f),
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    blocks_mut(&mut c.body, f);
                }
                if let Some(d) = default {
                    blocks_mut(d, f);
                }
            }
            Stmt::For { init, post, body, .. } => {
                blocks_mut(init, f);
                blocks_mut(post, f);
                blocks_mut(body, f);
            }
            Stmt::Function(_) => {}
            _ => {}
        }
    }
}

fn count_dispatch(b: &Block, d: &Defs) -> usize {
    let mut b = b.clone();
    let mut n = 0;
    blocks_mut(&mut b, &mut |s| {
        if let Stmt::Switch { expr, .. } = s
            && d.is_selector(expr)
        {
            n += 1;
        }
    });
    n
}

/// Nodes of a block (statements and expressions), as a size proxy.
fn weight_block(b: &Block, calls: &mut BTreeSet<String>) -> usize {
    b.stmts.iter().map(|s| weight_stmt(s, calls)).sum::<usize>() + 1
}

fn weight_expr(e: &Expr, calls: &mut BTreeSet<String>) -> usize {
    match e {
        Expr::Call { name, args, .. } => {
            calls.insert(name.name.clone());
            1 + args.iter().map(|a| weight_expr(a, calls)).sum::<usize>()
        }
        _ => 1,
    }
}

fn weight_stmt(s: &Stmt, calls: &mut BTreeSet<String>) -> usize {
    1 + match s {
        Stmt::Block(b) => weight_block(b, calls),
        Stmt::Function(_) => 0,
        Stmt::Let { value, vars, .. } => vars.len() + value.as_ref().map(|v| weight_expr(v, calls)).unwrap_or(0),
        Stmt::Assign { value, vars, .. } => vars.len() + weight_expr(value, calls),
        Stmt::If { cond, body, .. } => weight_expr(cond, calls) + weight_block(body, calls),
        Stmt::Switch { expr, cases, default, .. } => {
            weight_expr(expr, calls)
                + cases.iter().map(|c| 1 + weight_block(&c.body, calls)).sum::<usize>()
                + default.as_ref().map(|d| weight_block(d, calls)).unwrap_or(0)
        }
        Stmt::For { init, cond, post, body, .. } => {
            weight_block(init, calls) + weight_expr(cond, calls) + weight_block(post, calls) + weight_block(body, calls)
        }
        Stmt::Expr(e) => weight_expr(e, calls),
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => 0,
    }
}

fn functions(b: &Block, out: &mut HashMap<String, FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.insert(f.name.name.clone(), f.clone());
                functions(&f.body, out);
            }
            Stmt::Block(b) => functions(b, out),
            Stmt::If { body, .. } => functions(body, out),
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    functions(&c.body, out);
                }
                if let Some(d) = default {
                    functions(d, out);
                }
            }
            Stmt::For { init, post, body, .. } => {
                functions(init, out);
                functions(post, out);
                functions(body, out);
            }
            _ => {}
        }
    }
}

/// Weight of `b` (nodes, a size proxy), adding the names it calls to `calls`.
pub fn weight_of(b: &Block, calls: &mut BTreeSet<String>) -> usize {
    weight_block(b, calls)
}

/// Call `f(selector, body)` for each case of the object's dispatcher.
pub fn visit_cases(code: &Block, d: &Defs, f: &mut dyn FnMut(U256, &Block)) {
    let mut code = code.clone();
    blocks_mut(&mut code, &mut |s| {
        if let Stmt::Switch { expr, cases, .. } = s
            && d.is_selector(expr)
        {
            for c in cases.iter() {
                f(c.value.value, &c.body);
            }
        }
    });
}

/// Weight of `b` plus every user function it reaches (each counted once).
fn closure_weight(b: &Block, fns: &HashMap<String, FunctionDef>) -> usize {
    let mut calls = BTreeSet::new();
    let mut w = weight_block(b, &mut calls);
    let mut done = BTreeSet::new();
    let mut todo: Vec<String> = calls.into_iter().collect();
    while let Some(n) = todo.pop() {
        if !done.insert(n.clone()) {
            continue;
        }
        if let Some(f) = fns.get(&n) {
            let mut c = BTreeSet::new();
            w += weight_block(&f.body, &mut c);
            todo.extend(c);
        }
    }
    w
}

/// The dispatcher's cases with their weights (body plus reachable
/// functions), and the weight of the whole runtime object. None if the
/// runtime object has no single selector switch.
pub fn cases(runtime: &Object) -> Option<(Vec<(U256, usize)>, usize)> {
    let d = Defs::of(&runtime.code);
    if count_dispatch(&runtime.code, &d) != 1 {
        return None;
    }
    let mut fns = HashMap::new();
    functions(&runtime.code, &mut fns);
    let mut out = Vec::new();
    let mut code = runtime.code.clone();
    blocks_mut(&mut code, &mut |s| {
        if let Stmt::Switch { expr, cases, .. } = s
            && d.is_selector(expr)
        {
            for c in cases.iter() {
                out.push((c.value.value, closure_weight(&c.body, &fns)));
            }
        }
    });
    let mut all = BTreeSet::new();
    let total = weight_block(&runtime.code, &mut all) + fns.values().map(|f| weight_block(&f.body, &mut BTreeSet::new())).sum::<usize>();
    Some((out, total))
}

/// The dispatcher for packing by shared code: each case's own weight and
/// the user functions it reaches, every function's weight, the weight of
/// the code outside the cases (top level and what it reaches, which every
/// class carries) and the functions in it. None without a single selector
/// switch.
pub struct Shared {
    pub cases: Vec<(U256, usize, BTreeSet<String>)>,
    pub fn_weight: HashMap<String, usize>,
    pub base: usize,
    pub base_fns: BTreeSet<String>,
}

impl Shared {
    /// Weight of a class holding `sel`'s cases: the base, the cases' own
    /// code and the union of the functions they reach beyond the base's.
    pub fn load(&self, sel: &[U256]) -> usize {
        let mut fns = BTreeSet::new();
        let mut w = self.base;
        for (s, own, f) in &self.cases {
            if sel.contains(s) {
                w += own;
                fns.extend(f.iter().filter(|n| !self.base_fns.contains(*n)).cloned());
            }
        }
        w + fns.iter().map(|n| self.fn_weight.get(n).copied().unwrap_or(0)).sum::<usize>()
    }

    /// Weight of the whole runtime object, every function counted once.
    pub fn total(&self) -> usize {
        let all: Vec<U256> = self.cases.iter().map(|c| c.0).collect();
        self.load(&all)
    }
}

fn reach(calls: BTreeSet<String>, fns: &HashMap<String, FunctionDef>) -> BTreeSet<String> {
    let mut done = BTreeSet::new();
    let mut todo: Vec<String> = calls.into_iter().collect();
    while let Some(n) = todo.pop() {
        if let Some(f) = fns.get(&n) {
            if done.insert(n.clone()) {
                let mut c = BTreeSet::new();
                weight_block(&f.body, &mut c);
                todo.extend(c);
            }
        }
    }
    done
}

pub fn shared(runtime: &Object) -> Option<Shared> {
    let d = Defs::of(&runtime.code);
    if count_dispatch(&runtime.code, &d) != 1 {
        return None;
    }
    let mut fns = HashMap::new();
    functions(&runtime.code, &mut fns);
    let fn_weight = fns.iter().map(|(n, f)| (n.clone(), weight_block(&f.body, &mut BTreeSet::new()))).collect();
    let mut cases = Vec::new();
    let mut code = runtime.code.clone();
    blocks_mut(&mut code, &mut |s| {
        if let Stmt::Switch { expr, cases: cs, .. } = s
            && d.is_selector(expr)
        {
            for c in cs.iter_mut() {
                let mut calls = BTreeSet::new();
                let own = weight_block(&c.body, &mut calls);
                cases.push((c.value.value, own, reach(calls, &fns)));
                // What is left is the code outside the cases.
                c.body = Block { stmts: Vec::new(), loc: c.body.loc };
            }
        }
    });
    let mut calls = BTreeSet::new();
    let top = weight_block(&code, &mut calls);
    let base_fns = reach(calls, &fns);
    let base = top + base_fns.iter().map(|n| fn_weight_of(&fns, n)).sum::<usize>();
    Some(Shared { cases, fn_weight, base, base_fns })
}

fn fn_weight_of(fns: &HashMap<String, FunctionDef>, n: &str) -> usize {
    fns.get(n).map(|f| weight_block(&f.body, &mut BTreeSet::new())).unwrap_or(0)
}

/// `assign` with loads that count shared functions once per class
/// (`Shared::load`): the main class keeps the preferred cases, then those
/// adding least; the rest go to the part where they add least (most shared
/// code), heaviest first, or to a new part. `main_extra` is charged to the
/// main class only (the typed ABI entry points). The main class holds at
/// most `main_capacity`, each part at most `capacity`: they are estimates
/// that `build` tightens separately, for the class that came out too large.
pub fn assign_shared(sh: &Shared, main_extra: usize, main_capacity: usize, capacity: usize, prefer: &[U256]) -> Option<Vec<Vec<U256>>> {
    let alone = |s: U256| sh.load(&[s]);
    let mut order: Vec<U256> = sh.cases.iter().map(|c| c.0).collect();
    order.sort_by_key(|s| (!prefer.contains(s), alone(*s), *s));
    let mut main: Vec<U256> = Vec::new();
    let mut rest = Vec::new();
    for s in order {
        let mut with = main.clone();
        with.push(s);
        if sh.load(&with) + main_extra <= main_capacity {
            main = with;
        } else {
            rest.push(s);
        }
    }
    rest.sort_by_key(|s| (std::cmp::Reverse(alone(*s)), *s));
    let mut parts: Vec<Vec<U256>> = Vec::new();
    for s in rest {
        // Over the estimate alone: its own part, and the compiler, not the
        // estimate, decides whether it fits.
        if alone(s) > capacity {
            parts.push(vec![s]);
            continue;
        }
        let best = parts
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let mut with = p.clone();
                with.push(s);
                let l = sh.load(&with);
                (l <= capacity).then(|| (l - sh.load(p), i))
            })
            .min();
        match best {
            Some((_, i)) => parts[i].push(s),
            None => parts.push(vec![s]),
        }
    }
    for p in &mut parts {
        p.sort();
    }
    parts.sort();
    Some(parts)
}

fn invalid(loc: hd_yul::Loc) -> Block {
    Block { stmts: vec![Stmt::Expr(Expr::Call { name: Ident { name: "invalid".into(), loc }, args: vec![], loc })], loc }
}

/// The runtime object with the bodies of dispatcher cases `keep` rejects
/// replaced by `invalid()` (`None` stands for the default case).
pub fn prune(runtime: &Object, keep: &dyn Fn(Option<U256>) -> bool) -> Object {
    let d = Defs::of(&runtime.code);
    let mut o = runtime.clone();
    blocks_mut(&mut o.code, &mut |s| {
        if let Stmt::Switch { expr, cases, default, .. } = s
            && d.is_selector(expr)
        {
            for c in cases.iter_mut() {
                if !keep(Some(c.value.value)) {
                    c.body = invalid(c.body.loc);
                }
            }
            if let Some(d) = default
                && !keep(None)
            {
                *d = invalid(d.loc);
            }
        }
    });
    o
}

/// Assign cases to classes so that each holds at most `capacity` weight on
/// top of `base` (the weight outside the dispatcher). The main class keeps
/// the preferred cases, then the lightest; the rest go to parts, heaviest
/// first, first fit.
/// Selectors in `prefer` go to the main class first.
pub fn assign(cases: &[(U256, usize)], base: usize, capacity: usize, prefer: &[U256]) -> Option<Vec<Vec<U256>>> {
    assign_with(cases, base, 0, capacity, prefer)
}

/// `assign`, with `main_extra` weight that only the main class carries
/// (its typed entry points).
pub fn assign_with(cases: &[(U256, usize)], base: usize, main_extra: usize, capacity: usize, prefer: &[U256]) -> Option<Vec<Vec<U256>>> {
    let mut sorted: Vec<(U256, usize)> = cases.to_vec();
    sorted.sort_by_key(|(s, w)| (!prefer.contains(s), *w, *s));
    let mut main = base + main_extra;
    let mut rest = Vec::new();
    for (s, w) in sorted {
        if main + w <= capacity {
            main += w;
        } else {
            rest.push((s, w));
        }
    }
    rest.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    let mut parts: Vec<(usize, Vec<U256>)> = Vec::new();
    for (s, w) in rest {
        if base + w > capacity {
            return None;
        }
        match parts.iter_mut().find(|(load, _)| *load + w <= capacity) {
            Some((load, sel)) => {
                *load += w;
                sel.push(s);
            }
            None => parts.push((base + w, vec![s])),
        }
    }
    let mut parts: Vec<Vec<U256>> = parts.into_iter().map(|(_, mut s)| {
        s.sort();
        s
    }).collect();
    parts.sort();
    Some(parts)
}

/// Selector -> part index (1-based) for routing.
pub fn routes(plan: &Plan) -> BTreeMap<U256, usize> {
    let mut m = BTreeMap::new();
    for (i, p) in plan.parts.iter().enumerate() {
        for s in p {
            m.insert(*s, i + 1);
        }
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plan_json_roundtrip() {
        let p = Plan {
            ctor: true,
            ctor_part: 0,
            parts: vec![vec![U256::from(0xa9059cbbu64), U256::from(0x18160dddu64)], vec![U256::from(0x06fdde03u64)]],
            outline: Vec::new(),
            hashes: vec!["0x1".into(), "0x2".into(), "0x3".into()],
        };
        assert_eq!(Plan::from_json(&p.to_json()), Some(p.clone()));
        let q = Plan { ctor_part: 2, outline: vec![vec!["fun_a".into(), "fun_b".into()]], hashes: vec!["0x2".into(), "0x3".into(), "0x4".into()], ..p };
        assert_eq!(Plan::from_json(&q.to_json()), Some(q.clone()));
        assert_eq!(q.class_names("C"), ["C_P1", "C_P2", "C_O1"]);
        assert_eq!((q.ctor_index(), q.part_index(1), q.outline_index(1)), (1, 0, 2));
        assert_eq!(q.outlined("fun_b"), Some(1));
        let e = Plan::default();
        assert_eq!(Plan::from_json(&e.to_json()), Some(e));
    }

    fn obj(code: &str) -> Object {
        hd_yul::parse_object(&format!("object \"t\" {{ code {{ {code} }} }}")).unwrap()
    }

    fn sels(code: &str) -> Option<Vec<u64>> {
        cases(&obj(code)).map(|(c, _)| c.into_iter().map(|(s, _)| s.to::<u64>()).collect())
    }

    #[test]
    fn dispatcher_shapes() {
        let body = "case 0x11 { sstore(0, 1) } case 0x22 { sstore(0, 2) } default { revert(0, 0) }";
        // solc 0.8.38: the literal.
        assert_eq!(sels(&format!("switch shr(224, calldataload(0)) {body}")), Some(vec![0x11, 0x22]));
        // Older solc: the zero in a variable (repros/dispatcher-zero-variable).
        assert_eq!(sels(&format!("let _2 := 0 if iszero(lt(calldatasize(), 4)) {{ switch shr(224, calldataload(_2)) {body} }}")), Some(vec![0x11, 0x22]));
        // `let _1` without a value is 0; the shift and the selector in variables.
        assert_eq!(sels(&format!("let _1 let k := 224 let s := shr(k, calldataload(_1)) switch s {body}")), Some(vec![0x11, 0x22]));
        // Unoptimized IR: a one-line shift function; div and a mask.
        assert_eq!(
            sels(&format!("function shift_right_224_unsigned(value) -> newValue {{ newValue := shr(224, value) }} let selector := shift_right_224_unsigned(calldataload(0)) switch selector {body}")),
            Some(vec![0x11, 0x22])
        );
        assert_eq!(sels(&format!("switch and(div(calldataload(0), 0x100000000000000000000000000000000000000000000000000000000), 0xffffffff) {body}")), Some(vec![0x11, 0x22]));
        // A self-assignment leaves the zero (Morpho Blue, solc 0.8.19).
        assert_eq!(sels(&format!("let _1 := 0 if 1 {{ _1 := _1 }} switch shr(224, calldataload(_1)) {body}")), Some(vec![0x11, 0x22]));
        // Not the selector: a reassigned zero, another word, another shift, a narrow mask.
        assert_eq!(sels(&format!("let z := 0 z := 4 switch shr(224, calldataload(z)) {body}")), None);
        assert_eq!(sels(&format!("let z := 0 let z := 4 switch shr(224, calldataload(z)) {body}")), None);
        assert_eq!(sels(&format!("switch shr(224, calldataload(4)) {body}")), None);
        assert_eq!(sels(&format!("switch shr(225, calldataload(0)) {body}")), None);
        assert_eq!(sels(&format!("switch and(shr(224, calldataload(0)), 0xffff) {body}")), None);
        assert_eq!(sels(&format!("switch shr(224, calldataload(calldatasize())) {body}")), None);
    }

    #[test]
    fn one_line_functions_read_only_their_parameter() {
        let body = "case 0x11 { sstore(0, 1) } case 0x22 { sstore(0, 2) } default { revert(0, 0) }";
        // The body reads its return variable (0 at entry, not the caller's r).
        assert_eq!(sels(&format!("let r := 224 function f(v) -> r {{ r := shr(r, v) }} switch f(calldataload(0)) {body}")), None);
        // The body reads an outer name (in the function, not the caller's k).
        assert_eq!(sels(&format!("let k := 224 function f(v) -> r {{ r := shr(k, v) }} switch f(calldataload(0)) {body}")), None);
        // Only the parameter: substitutable.
        assert_eq!(sels(&format!("function f(v) -> r {{ r := shr(224, v) }} switch f(calldataload(0)) {body}")), Some(vec![0x11, 0x22]));
    }

    #[test]
    fn prune_with_zero_variable() {
        let o = obj("let _2 := 0 switch shr(224, calldataload(_2)) case 0x11 { sstore(0, 1) } case 0x22 { sstore(0, 2) } default { revert(0, 0) }");
        let p = prune(&o, &|s| s == Some(U256::from(0x22)));
        let text = format!("{:?}", p.code);
        assert!(text.contains("invalid"));
        assert_eq!(sels("let _2 := 0 switch shr(224, calldataload(_2)) case 0x11 { } case 0x22 { }"), Some(vec![0x11, 0x22]));
        let Stmt::Switch { cases, default, .. } = &p.code.stmts[1] else { panic!() };
        assert!(matches!(&cases[0].body.stmts[0], Stmt::Expr(Expr::Call { name, .. }) if name.name == "invalid"));
        assert!(matches!(&cases[1].body.stmts[0], Stmt::Expr(Expr::Call { name, .. }) if name.name == "sstore"));
        assert!(matches!(&default.as_ref().unwrap().stmts[0], Stmt::Expr(Expr::Call { name, .. }) if name.name == "invalid"));
    }

    #[test]
    fn assign_respects_capacity() {
        let cases: Vec<(U256, usize)> = (0..10u64).map(|i| (U256::from(i), 10 + i as usize)).collect();
        let parts = assign(&cases, 20, 60, &[U256::from(9)]).unwrap();
        assert!(parts.iter().all(|p| !p.contains(&U256::from(9))));
        for p in &parts {
            let w: usize = p.iter().map(|s| 10 + s.to::<u64>() as usize).sum();
            assert!(20 + w <= 60);
        }
        assert!(assign(&cases, 20, 25, &[]).is_none());
    }
}
