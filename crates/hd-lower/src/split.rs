//! Class splitting: a Yul -> Yul pass, separate from the lowering.
//!
//! Starknet refuses classes over 81,920 CASM felts, and a contract's whole
//! runtime object lowers into one class. When it does not fit, `build`
//! splits it by function selector. solc's runtime object dispatches with a
//! single `switch shr(224, calldataload(0))`; each class gets a copy of the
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
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Plan {
    /// The constructor runs in its own class.
    pub ctor: bool,
    /// Selectors served by each part class (the main class serves the rest).
    pub parts: Vec<Vec<U256>>,
    /// Deployed class hashes (hex): the constructor part (if `ctor`), then
    /// each part. Empty until the parts are compiled; the local runner uses
    /// Cairo's test class hashes instead.
    pub hashes: Vec<String>,
}

impl Plan {
    pub fn is_split(&self) -> bool {
        self.ctor || !self.parts.is_empty()
    }

    pub fn to_json(&self) -> String {
        let parts: Vec<Vec<String>> = self.parts.iter().map(|p| p.iter().map(|s| format!("{s:#010x}")).collect()).collect();
        let parts = parts.iter().map(|p| format!("[{}]", p.iter().map(|s| format!("\"{s}\"")).collect::<Vec<_>>().join(", ")));
        format!(
            "{{\n  \"ctor\": {},\n  \"parts\": [{}],\n  \"hashes\": [{}]\n}}\n",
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
        let list = |text: &str| -> Vec<String> {
            text.split('"').skip(1).step_by(2).map(str::to_string).collect()
        };
        let parts_text = field("parts")?;
        let parts_text = &parts_text[..parts_text.find("\"hashes\"").unwrap_or(parts_text.len())];
        let mut parts = Vec::new();
        for group in parts_text.split('[').skip(2) {
            let g = &group[..group.find(']')?];
            parts.push(list(g).iter().filter_map(|h| U256::from_str_radix(h.trim_start_matches("0x"), 16).ok()).collect());
        }
        let hashes_text = field("hashes")?;
        let hashes = list(&hashes_text[..hashes_text.find(']')?]);
        Some(Plan { ctor, parts, hashes })
    }
}

fn is_dispatch(e: &Expr) -> bool {
    // shr(224, calldataload(0))
    let Expr::Call { name, args, .. } = e else { return false };
    if name.name != "shr" || args.len() != 2 {
        return false;
    }
    let shift = matches!(&args[0], Expr::Lit(l) if l.value == U256::from(224));
    let load = matches!(&args[1], Expr::Call { name, args, .. }
        if name.name == "calldataload" && args.len() == 1 && matches!(&args[0], Expr::Lit(l) if l.value.is_zero()));
    shift && load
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

fn count_dispatch(b: &Block) -> usize {
    let mut b = b.clone();
    let mut n = 0;
    blocks_mut(&mut b, &mut |s| {
        if let Stmt::Switch { expr, .. } = s
            && is_dispatch(expr)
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
    if count_dispatch(&runtime.code) != 1 {
        return None;
    }
    let mut fns = HashMap::new();
    functions(&runtime.code, &mut fns);
    let mut out = Vec::new();
    let mut code = runtime.code.clone();
    blocks_mut(&mut code, &mut |s| {
        if let Stmt::Switch { expr, cases, .. } = s
            && is_dispatch(expr)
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
    if count_dispatch(&runtime.code) != 1 {
        return None;
    }
    let mut fns = HashMap::new();
    functions(&runtime.code, &mut fns);
    let fn_weight = fns.iter().map(|(n, f)| (n.clone(), weight_block(&f.body, &mut BTreeSet::new()))).collect();
    let mut cases = Vec::new();
    let mut code = runtime.code.clone();
    blocks_mut(&mut code, &mut |s| {
        if let Stmt::Switch { expr, cases: cs, .. } = s
            && is_dispatch(expr)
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
/// main class only (the typed ABI entry points).
pub fn assign_shared(sh: &Shared, main_extra: usize, capacity: usize, prefer: &[U256]) -> Option<Vec<Vec<U256>>> {
    let alone = |s: U256| sh.load(&[s]);
    let mut order: Vec<U256> = sh.cases.iter().map(|c| c.0).collect();
    order.sort_by_key(|s| (!prefer.contains(s), alone(*s), *s));
    let mut main: Vec<U256> = Vec::new();
    let mut rest = Vec::new();
    for s in order {
        let mut with = main.clone();
        with.push(s);
        if sh.load(&with) + main_extra <= capacity {
            main = with;
        } else {
            rest.push(s);
        }
    }
    rest.sort_by_key(|s| (std::cmp::Reverse(alone(*s)), *s));
    let mut parts: Vec<Vec<U256>> = Vec::new();
    for s in rest {
        if alone(s) > capacity {
            return None;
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
    let mut o = runtime.clone();
    blocks_mut(&mut o.code, &mut |s| {
        if let Stmt::Switch { expr, cases, default, .. } = s
            && is_dispatch(expr)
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
            parts: vec![vec![U256::from(0xa9059cbbu64), U256::from(0x18160dddu64)], vec![U256::from(0x06fdde03u64)]],
            hashes: vec!["0x1".into(), "0x2".into(), "0x3".into()],
        };
        assert_eq!(Plan::from_json(&p.to_json()), Some(p));
        let e = Plan::default();
        assert_eq!(Plan::from_json(&e.to_json()), Some(e));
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
