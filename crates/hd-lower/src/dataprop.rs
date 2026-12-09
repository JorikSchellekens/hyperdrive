//! Child-object offset propagation: a Yul -> Yul pass, separate from the
//! lowering, that makes every `new Child` visible to it.
//!
//! The lowering recognises the copy of a nested creation object by syntax:
//! `datacopy(t, dataoffset("Child_12"), s)` becomes `rt::create::prepare`
//! (crate::lower `creation_object`), any other `datacopy` a `codecopy`.
//! solc's optimizer may bind the offset to a variable and reuse it
//! (ConduitController's constructor: `let _4 := dataoffset("Conduit_1036")`
//! then `datacopy(_5, _4, _2)` for `type(Conduit).creationCode` and
//! `datacopy(_6, _4, _2)` for `new Conduit{salt: 0}()`), which hides the
//! child from that syntactic rule. This pass puts the call back at each use.
//!
//! Rule D1: `let x := dataoffset(L)` with `L` a literal and `x` never
//! assigned in the enclosing function body (or top-level code): every read
//! of `x` in its scope becomes `dataoffset(L)`. The declaration stays.
//!
//! Soundness. `dataoffset(L)` of a literal name is a constant: on the EVM
//! the assembler replaces it by the object's offset in the bytecode, and
//! hyperdrive's `rt::ctx::dataoffset()` returns 0 (offsets are relative to
//! the embedded child code). It reads no state, changes none and cannot
//! halt, so evaluating it at a use gives the value it gave at the `let`.
//! Since `x` is never assigned, and Yul scoping is lexical with no
//! shadowing (crate::wf checks it), every read of `x` in the rest of the
//! block (nested blocks included; function bodies excluded, they see no
//! outer variables) reads that value. So the rewritten program evaluates
//! every expression to the same value in the same state. Lean:
//! Pipeline/DataProp.lean (`dataprop_correct`), with `dataoffset` assumed
//! to be that constant (`DataConst`, rt/ctx.cairo `dataoffset`).
//!
//! `datasize` needs no propagation: its argument must be a literal in Yul,
//! and its lowering depends only on that argument, so a variable bound to
//! `datasize("Child")` already holds the child code's length.
//!
//! The pass is not an optimisation and `HD_NO_OPT=all` leaves it on (only
//! `HD_NO_OPT=dataprop` switches it off, for the Lean printer comparison):
//! which runtime call a `datacopy` lowers to depends on it. hd-check runs
//! it too, so `check` reports a child creation it cannot resolve (HD0165)
//! exactly where the lowering would emit a plain `codecopy`.

use std::collections::{HashMap, HashSet};

use hd_yul::{Block, Expr, FunctionDef, Literal, Object, Stmt};

/// The pass runs when the input is well scoped (crate::wf) and no user
/// function is named `dataoffset` (Yul reserves builtin names, so solc's
/// output always passes). Lean: `dpB`.
pub fn applies(o: &Object) -> bool {
    crate::wf::pass_ok(o) && !defines(&o.code, "dataoffset")
}

fn defines(b: &Block, name: &str) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Function(f) => f.name.name == name || defines(&f.body, name),
        Stmt::Block(b) | Stmt::If { body: b, .. } => defines(b, name),
        Stmt::For { init, post, body, .. } => defines(init, name) || defines(post, name) || defines(body, name),
        Stmt::Switch { cases, default, .. } => {
            cases.iter().any(|c| defines(&c.body, name)) || default.as_ref().is_some_and(|d| defines(d, name))
        }
        _ => false,
    })
}

/// D1 on every function and the top-level code of `o` (not nested
/// objects), when [`applies`]; otherwise `o` unchanged. Lean: `dataG`.
pub fn propagate_object(o: &Object) -> Object {
    if !applies(o) {
        return o.clone();
    }
    let mut o = o.clone();
    o.code = scope(&o.code);
    o
}

/// `dataoffset(L)` with `L` a literal: `L`.
pub fn offset_of(e: &Expr) -> Option<&Literal> {
    match e {
        Expr::Call { name, args, .. } if name.name == "dataoffset" => match args.as_slice() {
            [Expr::Lit(l)] => Some(l),
            _ => None,
        },
        _ => None,
    }
}

/// A function body or the object code: its own assigned set, no bindings.
fn scope(b: &Block) -> Block {
    let mut assigned = HashSet::new();
    collect_assigned(b, &mut assigned);
    let mut p = Prop { assigned, offsets: HashMap::new() };
    p.block(b)
}

fn collect_assigned(b: &Block, out: &mut HashSet<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Assign { vars, .. } => out.extend(vars.iter().map(|v| v.name.clone())),
            Stmt::Block(b) | Stmt::If { body: b, .. } => collect_assigned(b, out),
            Stmt::For { init, post, body, .. } => {
                collect_assigned(init, out);
                collect_assigned(post, out);
                collect_assigned(body, out);
            }
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    collect_assigned(&c.body, out);
                }
                if let Some(d) = default {
                    collect_assigned(d, out);
                }
            }
            _ => {}
        }
    }
}

struct Prop {
    assigned: HashSet<String>,
    /// Variables in scope bound to `dataoffset(L)`: `L`.
    offsets: HashMap<String, Literal>,
}

impl Prop {
    fn block(&mut self, b: &Block) -> Block {
        // Bindings declared in this block go out of scope at its end.
        let saved = self.offsets.clone();
        let stmts = b.stmts.iter().map(|s| self.stmt(s)).collect();
        self.offsets = saved;
        Block { stmts, loc: b.loc }
    }

    fn stmt(&mut self, s: &Stmt) -> Stmt {
        match s {
            Stmt::Function(f) => Stmt::Function(FunctionDef { body: scope(&f.body), ..f.clone() }),
            Stmt::Block(b) => Stmt::Block(self.block(b)),
            Stmt::Let { vars, value, loc } => {
                let value = value.as_ref().map(|e| self.expr(e));
                if let ([v], Some(e)) = (vars.as_slice(), &value) {
                    if let Some(l) = offset_of(e) {
                        if !self.assigned.contains(&v.name) {
                            self.offsets.insert(v.name.clone(), l.clone());
                        }
                    }
                }
                Stmt::Let { vars: vars.clone(), value, loc: *loc }
            }
            Stmt::Assign { vars, value, loc } => Stmt::Assign { vars: vars.clone(), value: self.expr(value), loc: *loc },
            Stmt::If { cond, body, loc } => Stmt::If { cond: self.expr(cond), body: self.block(body), loc: *loc },
            Stmt::Switch { expr, cases, default, loc } => Stmt::Switch {
                expr: self.expr(expr),
                cases: cases.iter().map(|c| hd_yul::Case { value: c.value.clone(), body: self.block(&c.body) }).collect(),
                default: default.as_ref().map(|d| self.block(d)),
                loc: *loc,
            },
            Stmt::For { init, cond, post, body, loc } => {
                // The init block's scope covers cond, post and body.
                let saved = self.offsets.clone();
                let init_stmts = init.stmts.iter().map(|s| self.stmt(s)).collect();
                let cond = self.expr(cond);
                let post = self.block(post);
                let body = self.block(body);
                self.offsets = saved;
                Stmt::For { init: Block { stmts: init_stmts, loc: init.loc }, cond, post, body, loc: *loc }
            }
            Stmt::Expr(e) => Stmt::Expr(self.expr(e)),
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => s.clone(),
        }
    }

    fn expr(&self, e: &Expr) -> Expr {
        match e {
            Expr::Lit(_) => e.clone(),
            Expr::Ident(i) => match self.offsets.get(&i.name) {
                Some(l) => Expr::Call {
                    name: hd_yul::Ident { name: "dataoffset".into(), loc: i.loc },
                    args: vec![Expr::Lit(Literal { loc: i.loc, ..l.clone() })],
                    loc: i.loc,
                },
                None => e.clone(),
            },
            Expr::Call { name, args, loc } => {
                Expr::Call { name: name.clone(), args: args.iter().map(|a| self.expr(a)).collect(), loc: *loc }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> String {
        let o = hd_yul::parse_object(&format!("object \"t\" {{ code {{ {src} }} object \"C_1\" {{ code {{ }} }} }}")).unwrap();
        hd_yul::print_block(&propagate_object(&o).code)
    }

    /// ConduitController's constructor, reduced: the offset is bound once
    /// and copied twice.
    #[test]
    fn substitutes_let_bound_offset() {
        let s = run("let _2 := datasize(\"C_1\") let _4 := dataoffset(\"C_1\") datacopy(0, _4, _2) datacopy(64, _4, _2) pop(create2(0, 64, _2, 0))");
        assert_eq!(s.matches("datacopy(0, dataoffset(\"C_1\"), _2)").count(), 1, "{s}");
        assert_eq!(s.matches("datacopy(64, dataoffset(\"C_1\"), _2)").count(), 1, "{s}");
        assert!(s.contains("let _4 := dataoffset(\"C_1\")"), "{s}");
    }

    /// The lowering then prepares the child at both copies, and the
    /// `create2` finds it (before this pass: two codecopy calls, and
    /// 'hd: create of unknown object' at run time).
    #[test]
    fn lowering_prepares_the_child() {
        let o = hd_yul::parse_object(
            "object \"t\" { code { let _2 := datasize(\"C_1\") let _4 := dataoffset(\"C_1\") datacopy(0, _4, _2) datacopy(64, _4, _2) sstore(0, create2(0, 64, _2, 0)) } object \"C_1\" { code { } } }",
        )
        .unwrap();
        let cairo = crate::lower::lower_object(&o).unwrap();
        assert_eq!(cairo.matches("rt::create::prepare(ref ctx, selector!(\"C\")").count(), 2, "{cairo}");
        assert!(!cairo.contains("rt::ctx::codecopy"), "{cairo}");
    }

    #[test]
    fn keeps_assigned_and_respects_scope() {
        // Assigned somewhere in the body: not a constant.
        let s = run("let a := dataoffset(\"C_1\") a := 5 datacopy(0, a, 1)");
        assert!(s.contains("datacopy(0, a, 1)"), "{s}");
        // A function body is its own scope: outer bindings are not visible.
        let s = run("let b := dataoffset(\"C_1\") function f(b2) { datacopy(0, b2, 1) } f(b)");
        assert!(s.contains("datacopy(0, b2, 1)") && s.contains("f(dataoffset(\"C_1\"))"), "{s}");
        // Inside a nested block and a loop.
        let s = run("let c := dataoffset(\"C_1\") { datacopy(0, c, 1) } for { } 1 { } { datacopy(1, c, 1) break }");
        assert!(s.contains("datacopy(0, dataoffset(\"C_1\"), 1)") && s.contains("datacopy(1, dataoffset(\"C_1\"), 1)"), "{s}");
    }
}
