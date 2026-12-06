//! Constant folding: a Yul -> Yul pass, separate from the lowering.
//!
//! solc's optimized Yul still computes constants at run time
//! (`shl(160, 1)`, `sub(.., 1)`, `not(31)`, `shl(224, selector)` for error
//! selectors), and each of those is a runtime call on 256-bit words (a
//! `shl` by a constant costs tens of Cairo steps). This pass evaluates them
//! at compile time.
//!
//! Rules, each an equality of Yul programs:
//!
//! - F1 `b(l1, .., ln)` -> `l`, for a builtin `b` in [`eval`] and literals
//!   `li`, where `l` is `b`'s EVM definition applied to the `li`. These
//!   builtins are pure: their result depends only on their arguments, they
//!   do not read or change the state and they cannot halt, so the call and
//!   the literal evaluate to the same value in every state. [`eval`] follows
//!   the Yellow Paper (appendix H) and is tested against revm's
//!   interpreter in `tests` below.
//! - F2 `let x := l` where `x` is never assigned afterwards: uses of `x` in
//!   its scope are replaced by `l` and the declaration is dropped. Yul
//!   scoping is lexical and solc never shadows, so every use in the rest of
//!   the block (nested blocks included, function definitions excluded: they
//!   cannot see outer variables) reads that same value.
//! - F3 `if c {..}` with `c` an `iszero(iszero(e))`: `e` (Yul's `if` only
//!   tests c != 0, and iszero(iszero(e)) != 0 exactly when e != 0). Same for
//!   a `for` condition.
//! - F4 `if l {B}` -> `{B}` when l != 0 and is dropped when l = 0;
//!   `switch l` -> the block of the selected case (or the default). Both
//!   evaluate the condition first in Yul too, and a literal does nothing.
//!   A `{B}` keeps B's scope.
//!
//! `memoryguard` is not folded: later passes read it as solc's promise that
//! the code is memory-safe.

use std::collections::{HashMap, HashSet};

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, LitKind, Literal, Object, Stmt};

/// The EVM definition of a pure builtin on concrete words, or `None` when
/// the builtin is not one the pass folds.
pub fn eval(name: &str, a: &[U256]) -> Option<U256> {
    let b = |c: bool| if c { U256::from(1u8) } else { U256::ZERO };
    let s = |i: usize| a[i].saturating_to::<usize>();
    Some(match (name, a.len()) {
        ("add", 2) => a[0].wrapping_add(a[1]),
        ("sub", 2) => a[0].wrapping_sub(a[1]),
        ("mul", 2) => a[0].wrapping_mul(a[1]),
        ("div", 2) => a[0].checked_div(a[1]).unwrap_or_default(),
        ("mod", 2) => a[0].checked_rem(a[1]).unwrap_or_default(),
        ("exp", 2) => a[0].wrapping_pow(a[1]),
        ("not", 1) => !a[0],
        ("iszero", 1) => b(a[0].is_zero()),
        ("lt", 2) => b(a[0] < a[1]),
        ("gt", 2) => b(a[0] > a[1]),
        ("eq", 2) => b(a[0] == a[1]),
        ("and", 2) => a[0] & a[1],
        ("or", 2) => a[0] | a[1],
        ("xor", 2) => a[0] ^ a[1],
        ("shl", 2) => {
            if a[0] >= U256::from(256) { U256::ZERO } else { a[1] << s(0) }
        }
        ("shr", 2) => {
            if a[0] >= U256::from(256) { U256::ZERO } else { a[1] >> s(0) }
        }
        ("byte", 2) => {
            if a[0] >= U256::from(32) { U256::ZERO } else { (a[1] >> (8 * (31 - s(0)))) & U256::from(0xff) }
        }
        _ => return None,
    })
}

fn lit_of(v: U256, like: &hd_yul::Loc) -> Expr {
    Expr::Lit(Literal { value: v, kind: LitKind::Number, text: v.to_string(), loc: *like })
}

fn as_lit(e: &Expr) -> Option<U256> {
    match e {
        Expr::Lit(l) if l.kind != LitKind::LongString => Some(l.value),
        _ => None,
    }
}

/// Fold every function and the top-level code of `o` (not nested objects).
pub fn fold_object(o: &Object) -> Object {
    let mut o = o.clone();
    o.code = fold_scope(&o.code);
    o
}

/// Fold a function body or object code: a fresh scope with its own
/// assigned-variable set.
fn fold_scope(b: &Block) -> Block {
    let mut f = Folder { assigned: HashSet::new(), consts: HashMap::new() };
    collect_assigned(b, &mut f.assigned);
    f.block(b)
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

struct Folder {
    assigned: HashSet<String>,
    /// Constant variables in scope (F2).
    consts: HashMap<String, U256>,
}

impl Folder {
    fn block(&mut self, b: &Block) -> Block {
        // Constants declared in this block go out of scope at its end.
        let saved = self.consts.clone();
        let mut stmts = Vec::with_capacity(b.stmts.len());
        for s in &b.stmts {
            self.stmt(s, &mut stmts);
        }
        self.consts = saved;
        Block { stmts, loc: b.loc }
    }

    fn stmt(&mut self, s: &Stmt, out: &mut Vec<Stmt>) {
        match s {
            Stmt::Function(f) => out.push(Stmt::Function(FunctionDef { body: fold_scope(&f.body), ..f.clone() })),
            Stmt::Block(b) => out.push(Stmt::Block(self.block(b))),
            Stmt::Let { vars, value, loc } => {
                let value = value.as_ref().map(|e| self.expr(e));
                if let ([v], Some(e)) = (vars.as_slice(), &value) {
                    if let Some(c) = as_lit(e) {
                        if !self.assigned.contains(&v.name) {
                            self.consts.insert(v.name.clone(), c);
                            return;
                        }
                    }
                }
                out.push(Stmt::Let { vars: vars.clone(), value, loc: *loc });
            }
            Stmt::Assign { vars, value, loc } => {
                out.push(Stmt::Assign { vars: vars.clone(), value: self.expr(value), loc: *loc })
            }
            Stmt::If { cond, body, loc } => {
                let cond = self.cond(cond);
                match as_lit(&cond) {
                    Some(c) if c.is_zero() => {}
                    Some(_) => out.push(Stmt::Block(self.block(body))),
                    None => out.push(Stmt::If { cond, body: self.block(body), loc: *loc }),
                }
            }
            Stmt::Switch { expr, cases, default, loc } => {
                let expr = self.expr(expr);
                if let Some(v) = as_lit(&expr) {
                    match cases.iter().find(|c| c.value.value == v) {
                        Some(c) => out.push(Stmt::Block(self.block(&c.body))),
                        None => {
                            if let Some(d) = default {
                                out.push(Stmt::Block(self.block(d)));
                            }
                        }
                    }
                    return;
                }
                let cases = cases.iter().map(|c| hd_yul::Case { value: c.value.clone(), body: self.block(&c.body) }).collect();
                let default = default.as_ref().map(|d| self.block(d));
                out.push(Stmt::Switch { expr, cases, default, loc: *loc });
            }
            Stmt::For { init, cond, post, body, loc } => {
                // The init block's scope covers cond, post and body.
                let saved = self.consts.clone();
                let mut init_stmts = Vec::new();
                for s in &init.stmts {
                    self.stmt(s, &mut init_stmts);
                }
                let cond = self.cond(cond);
                let post = self.block(post);
                let body = self.block(body);
                self.consts = saved;
                out.push(Stmt::For { init: Block { stmts: init_stmts, loc: init.loc }, cond, post, body, loc: *loc });
            }
            Stmt::Expr(e) => out.push(Stmt::Expr(self.expr(e))),
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => out.push(s.clone()),
        }
    }

    /// A condition, tested only for != 0 (F3).
    fn cond(&mut self, e: &Expr) -> Expr {
        let mut e = self.expr(e);
        loop {
            match &e {
                Expr::Call { name, args, .. } if name.name == "iszero" && args.len() == 1 => match &args[0] {
                    Expr::Call { name: n2, args: a2, .. } if n2.name == "iszero" && a2.len() == 1 => {
                        e = a2[0].clone();
                    }
                    _ => return e,
                },
                _ => return e,
            }
        }
    }

    fn expr(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Lit(_) => e.clone(),
            Expr::Ident(i) => match self.consts.get(&i.name) {
                Some(v) => lit_of(*v, &i.loc),
                None => e.clone(),
            },
            Expr::Call { name, args, loc } => {
                let args: Vec<Expr> = args.iter().map(|a| self.expr(a)).collect();
                let vals: Option<Vec<U256>> = args.iter().map(as_lit).collect();
                if let Some(v) = vals.and_then(|vals| eval(&name.name, &vals)) {
                    return lit_of(v, loc);
                }
                Expr::Call { name: name.clone(), args, loc: *loc }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fold_src(src: &str) -> String {
        let o = hd_yul::parse_object(&format!("object \"t\" {{ code {{ {src} }} }}")).unwrap();
        hd_yul::print_block(&fold_object(&o).code)
    }

    #[test]
    fn folds_constants_and_propagates() {
        let s = fold_src("let m := sub(shl(160, 1), 1) let x := and(calldataload(4), m) sstore(0, x)");
        assert!(s.contains("1461501637330902918203684832716283019655932542975"), "{s}");
        assert!(!s.contains("shl"), "{s}");
    }

    #[test]
    fn keeps_assigned_and_effects() {
        let s = fold_src("let i := 0 i := add(i, 1) sstore(i, memoryguard(128))");
        assert!(s.contains("let i := 0"), "{s}");
        assert!(s.contains("memoryguard(128)"), "{s}");
    }

    #[test]
    fn literal_conditions() {
        let s = fold_src("if iszero(1) { sstore(1, 1) } if gt(2, 1) { sstore(2, 2) } switch add(1, 1) case 2 { sstore(3, 3) } default { sstore(4, 4) }");
        assert!(!s.contains("sstore(1, 1)") && s.contains("sstore(2, 2)") && s.contains("sstore(3, 3)") && !s.contains("sstore(4, 4)"), "{s}");
    }

    /// `eval` agrees with revm's interpreter on every folded builtin, over
    /// edge-case operands.
    #[test]
    fn eval_matches_revm() {
        let vals: Vec<U256> = [
            U256::ZERO,
            U256::from(1),
            U256::from(31),
            U256::from(32),
            U256::from(160),
            U256::from(255),
            U256::from(256),
            U256::from(0xdeadbeefu64),
            U256::MAX,
            U256::MAX - U256::from(1),
            U256::from(1) << 255,
            U256::from(1) << 128,
        ]
        .into();
        let ops: &[(&str, usize, u8)] = &[
            ("add", 2, 0x01),
            ("mul", 2, 0x02),
            ("sub", 2, 0x03),
            ("div", 2, 0x04),
            ("mod", 2, 0x06),
            ("exp", 2, 0x0a),
            ("lt", 2, 0x10),
            ("gt", 2, 0x11),
            ("eq", 2, 0x14),
            ("iszero", 1, 0x15),
            ("and", 2, 0x16),
            ("or", 2, 0x17),
            ("xor", 2, 0x18),
            ("not", 1, 0x19),
            ("byte", 2, 0x1a),
            ("shl", 2, 0x1b),
            ("shr", 2, 0x1c),
        ];
        for &(name, n, op) in ops {
            for &x in &vals {
                for &y in &vals {
                    let args: Vec<U256> = if n == 1 { vec![x] } else { vec![x, y] };
                    let want = crate::fold::tests::revm_eval(op, &args);
                    assert_eq!(eval(name, &args), Some(want), "{name}{args:?}");
                }
            }
        }
    }

    /// Run one opcode in revm on `args` (first argument on top of the
    /// stack) and return the word it leaves.
    pub fn revm_eval(op: u8, args: &[U256]) -> U256 {
        use std::cell::RefCell;
        thread_local!(static EVM: RefCell<hd_evm::Evm> = RefCell::new(hd_evm::Evm::new()));
        // Runtime: a := calldata[0..32], b := calldata[32..64]; op(a, b); return it.
        let mut rt = vec![0x60, 0x20, 0x35, 0x60, 0x00, 0x35, op, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3];
        if args.len() == 1 {
            rt.drain(0..3);
        }
        // Init code: copy the runtime after the 12-byte prefix and return it.
        let mut init = vec![0x60, rt.len() as u8, 0x80, 0x60, 12, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3, 0x00];
        init.extend_from_slice(&rt);
        let mut data = Vec::new();
        for a in args {
            data.extend_from_slice(&a.to_be_bytes::<32>());
        }
        data.resize(64, 0);
        EVM.with(|e| {
            let mut e = e.borrow_mut();
            let me = hd_evm::address(1);
            let addr = e.deploy(me, &init, &[]).unwrap().unwrap().0;
            match e.call(me, addr, &data, Default::default()).unwrap().outcome {
                hd_evm::Outcome::Success(out) => U256::from_be_slice(&out),
                o => panic!("{o:?}"),
            }
        })
    }
}
