//! Which Yul functions can end the frame successfully (`return`, `stop`,
//! `selfdestruct`), directly or through a call.
//!
//! The lowering realises a halt of the frame in two ways (SPEC §3,
//! "Halts"). A successful halt (`return`, `stop`) commits the frame's
//! state, so it must reach the entry point as a value: it is
//! `Err(Halt::..)`, propagated with `?`. A failing halt (`revert`,
//! `invalid`, `returndatacopy` out of bounds) undoes the frame anyway: the
//! entry point (`rt::entry::finish_call` / `finish_constructor`) turns it
//! into a Cairo panic with the revert data, and nothing between the halt
//! and the entry point can observe it. So the runtime panics with that same
//! data at the halt itself (`rt::ctx::revert`, `rt::ctx::invalid`), and a
//! function that can only halt by failing needs no `Result`: its Cairo
//! signature returns its values directly and its call sites have no `?`.
//!
//! This analysis finds the functions that still need `Result`: those whose
//! body contains `return`, `stop` or `selfdestruct`, or calls such a
//! function (least fixed point over the call graph). It is conservative: a
//! function in the set may never actually halt.

use std::collections::{BTreeMap, HashSet};

use hd_yul::{Block, Expr, FunctionDef, Stmt};

/// Builtins that end the frame successfully.
fn is_success_halt(name: &str) -> bool {
    matches!(name, "return" | "stop" | "selfdestruct")
}

fn calls_in_expr(e: &Expr, out: &mut Vec<String>) {
    if let Expr::Call { name, args, .. } = e {
        out.push(name.name.clone());
        for a in args {
            calls_in_expr(a, out);
        }
    }
}

/// Names called anywhere in `b`, excluding nested function definitions.
fn calls_in_block(b: &Block, out: &mut Vec<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(_) => {}
            Stmt::Block(b) => calls_in_block(b, out),
            Stmt::Let { value, .. } => {
                if let Some(e) = value {
                    calls_in_expr(e, out);
                }
            }
            Stmt::Assign { value, .. } | Stmt::Expr(value) => calls_in_expr(value, out),
            Stmt::If { cond, body, .. } => {
                calls_in_expr(cond, out);
                calls_in_block(body, out);
            }
            Stmt::Switch { expr, cases, default, .. } => {
                calls_in_expr(expr, out);
                for c in cases {
                    calls_in_block(&c.body, out);
                }
                if let Some(d) = default {
                    calls_in_block(d, out);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                calls_in_block(init, out);
                calls_in_expr(cond, out);
                calls_in_block(post, out);
                calls_in_block(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
        }
    }
}

/// The user functions (by name) whose lowering must return `Result`.
pub fn result_functions(fns: &[&FunctionDef]) -> HashSet<String> {
    let mut calls: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for f in fns {
        let mut v = Vec::new();
        calls_in_block(&f.body, &mut v);
        calls.insert(f.name.name.as_str(), v);
    }
    let mut set: HashSet<String> = HashSet::new();
    // Every round but the last adds a function, so `calls.len() + 1` rounds
    // reach the fixed point (Lean: `PipelineProof.result_functions_eq`).
    for _ in 0..=calls.len() {
        let mut changed = false;
        for (f, cs) in &calls {
            if !set.contains(*f) && cs.iter().any(|c| is_success_halt(c) || set.contains(c)) {
                set.insert(f.to_string());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    set
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transitive() {
        let o = hd_yul::parse_object(
            "object \"t\" { code { function a() { revert(0, 0) } function b() { a() return(0, 0) } function c() -> r { b() } function d() -> r { r := 1 } } }",
        )
        .unwrap();
        let fns: Vec<&FunctionDef> = o.code.stmts.iter().filter_map(|s| if let Stmt::Function(f) = s { Some(f) } else { None }).collect();
        let s = result_functions(&fns);
        assert!(!s.contains("a") && s.contains("b") && s.contains("c") && !s.contains("d"), "{s:?}");
    }

    /// The worst case for the round bound: a chain whose callers sort before
    /// their callees, so each round adds one function.
    #[test]
    fn chain_reaches_fixed_point() {
        let n = 40;
        let mut src = String::from("object \"t\" { code { ");
        for i in 0..n {
            let body = if i + 1 == n { "return(0, 0)".to_string() } else { format!("f{:02}()", i + 1) };
            src.push_str(&format!("function f{i:02}() {{ {body} }} "));
        }
        src.push_str("function g() { revert(0, 0) } } }");
        let o = hd_yul::parse_object(&src).unwrap();
        let fns: Vec<&FunctionDef> =
            o.code.stmts.iter().filter_map(|s| if let Stmt::Function(f) = s { Some(f) } else { None }).collect();
        let s = result_functions(&fns);
        assert_eq!(s.len(), n, "{s:?}");
        assert!(!s.contains("g"));
    }
}
