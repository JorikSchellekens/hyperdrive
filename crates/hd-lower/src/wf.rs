//! Well-formedness of a Yul object, as the passes need it.
//!
//! Folding and forwarding are proved correct on well-scoped Yul (reads and
//! assignments of variables in scope, no `let` of a variable already in
//! scope) none of whose functions is named like a builtin they treat
//! specially; dead scratch store elimination needs the names and a free
//! memory pointer setup that calls no user function. This module checks
//! exactly that, transcribing proofs/Hyperdrive/Pipeline/WF.lean (`scopedB`,
//! `namesB`, `ScratchProof.fpOK`), where the checks are proved to imply each
//! pass's hypothesis.
//!
//! `check_input` runs on the parsed Yul of every object and fails the build
//! (solc's output is well scoped and Yul reserves builtin names, so this
//! never happens on solc's output); `passes::run` runs `pass_ok` /
//! `scratch_ok` again before each pass and skips a pass whose input fails,
//! as the Lean pipeline does (`foldG`, `memfwdG`, `scratchG`).
//!
//! Function definitions are hoisted, as in Lean's `Program`: a block's
//! `Function` statements are skipped, and each body is checked from its
//! parameters and return variables (Yul functions see no outer variables).

use std::collections::{HashMap, HashSet};

use hd_yul::{Block, Expr, FunctionDef, Object, Stmt};

/// `builtinNames`: the folded builtins, those forwarding reads or rewrites,
/// and `pop`.
const BUILTIN_NAMES: &[&str] = &[
    "add", "sub", "mul", "div", "mod", "exp", "not", "iszero", "lt", "gt", "eq", "and", "or", "xor", "shl", "shr",
    "byte", "mload", "mstore", "memoryguard", "hd.slot_hash", "hd.slot_hash_words", "hd.slot_hash_word", "return",
    "revert", "stop", "invalid", "selfdestruct", "pop",
];

/// Variables in scope, as a multiset (Lean's list `Γ` with appends).
#[derive(Default)]
struct Scope {
    count: HashMap<String, usize>,
    stack: Vec<String>,
}

impl Scope {
    fn contains(&self, x: &str) -> bool {
        self.count.get(x).is_some_and(|&n| n > 0)
    }
    fn push(&mut self, x: &str) {
        *self.count.entry(x.to_string()).or_default() += 1;
        self.stack.push(x.to_string());
    }
    fn truncate(&mut self, len: usize) {
        while self.stack.len() > len {
            let x = self.stack.pop().unwrap();
            *self.count.get_mut(&x).unwrap() -= 1;
        }
    }
}

/// `scE`: every variable read is in scope.
fn sc_expr(g: &Scope, e: &Expr) -> Result<(), String> {
    match e {
        Expr::Lit(_) => Ok(()),
        Expr::Ident(i) => {
            if g.contains(&i.name) { Ok(()) } else { Err(format!("variable `{}` is read out of its scope", i.name)) }
        }
        Expr::Call { args, .. } => args.iter().try_for_each(|a| sc_expr(g, a)),
    }
}

/// `scL`: statements in order, each `let` extending the scope for the rest
/// of the block; the block's variables leave the scope at its end.
fn sc_block(g: &mut Scope, b: &Block) -> Result<(), String> {
    let len = g.stack.len();
    let r = b.stmts.iter().try_for_each(|s| sc_stmt(g, s));
    g.truncate(len);
    r
}

/// `scS`, followed by `Γ ++ declS s` (a `let` adds its variables to `g`).
fn sc_stmt(g: &mut Scope, s: &Stmt) -> Result<(), String> {
    match s {
        Stmt::Function(_) => Ok(()),
        Stmt::Block(b) => sc_block(g, b),
        Stmt::Let { vars, value, .. } => {
            if let Some(x) = vars.iter().find(|x| g.contains(&x.name)) {
                return Err(format!("`let {}` shadows a variable in scope", x.name));
            }
            if let Some(e) = value {
                sc_expr(g, e)?;
            }
            for x in vars {
                g.push(&x.name);
            }
            Ok(())
        }
        Stmt::Assign { vars, value, .. } => {
            if let Some(x) = vars.iter().find(|x| !g.contains(&x.name)) {
                return Err(format!("variable `{}` is assigned out of its scope", x.name));
            }
            sc_expr(g, value)
        }
        Stmt::Expr(e) => sc_expr(g, e),
        Stmt::If { cond, body, .. } => {
            sc_expr(g, cond)?;
            sc_block(g, body)
        }
        Stmt::Switch { expr, cases, default, .. } => {
            sc_expr(g, expr)?;
            for c in cases {
                sc_block(g, &c.body)?;
            }
            match default {
                Some(d) => sc_block(g, d),
                None => Ok(()),
            }
        }
        Stmt::For { init, cond, post, body, .. } => {
            // init in Γ; cond, post and body in Γ ++ declL init.
            let len = g.stack.len();
            let r = (|| {
                init.stmts.iter().try_for_each(|s| sc_stmt(g, s))?;
                // `scL Γ init` checks init's statements with its own lets in
                // scope; `declL init` is exactly those lets (nested blocks'
                // lets left the scope at their end).
                sc_expr(g, cond)?;
                sc_block(g, post)?;
                sc_block(g, body)
            })();
            g.truncate(len);
            r
        }
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => Ok(()),
    }
}

/// Every function definition, nested ones included (`collect_functions`).
fn functions(o: &Object) -> Vec<&FunctionDef> {
    let mut fns = Vec::new();
    crate::memfwd::collect_functions(&o.code, &mut fns);
    fns
}

/// `scopedB`: the code from no variables, every body from its parameters
/// and return variables.
pub fn scoped(o: &Object) -> Result<(), String> {
    sc_block(&mut Scope::default(), &o.code).map_err(|e| format!("{e} (top-level code)"))?;
    for f in functions(o) {
        let mut g = Scope::default();
        for x in f.params.iter().chain(&f.returns) {
            g.push(&x.name);
        }
        sc_block(&mut g, &f.body).map_err(|e| format!("{e} (function `{}`)", f.name.name))?;
    }
    Ok(())
}

/// `namesB`: no function is named like a builtin the passes treat specially.
pub fn names(o: &Object) -> Result<(), String> {
    match functions(o).into_iter().find(|f| BUILTIN_NAMES.contains(&f.name.name.as_str())) {
        Some(f) => Err(format!("function `{}` has the name of a builtin", f.name.name)),
        None => Ok(()),
    }
}

/// `wfB`: what folding and forwarding check before they run.
pub fn pass_ok(o: &Object) -> bool {
    scoped(o).is_ok() && names(o).is_ok()
}

/// `noUser`: `e` calls no user function.
fn no_user(user: &HashSet<&str>, e: &Expr) -> bool {
    match e {
        Expr::Call { name, args, .. } => !user.contains(name.name.as_str()) && args.iter().all(|a| no_user(user, a)),
        _ => true,
    }
}

/// `fpOK`: the first statement executed, if it is a call of two arguments
/// (solc's `mstore(64, memoryguard(0x80))`), stores a value that calls no
/// user function.
fn fp_ok(user: &HashSet<&str>, b: &Block) -> bool {
    for s in &b.stmts {
        match s {
            Stmt::Function(_) => continue,
            Stmt::Block(b) => return fp_ok(user, b),
            Stmt::Expr(Expr::Call { args, .. }) if args.len() == 2 => return no_user(user, &args[1]),
            _ => return true,
        }
    }
    true
}

/// `scratchB`: what dead scratch store elimination checks before it runs.
pub fn scratch_ok(o: &Object) -> bool {
    let fns = functions(o);
    let user: HashSet<&str> = fns.iter().map(|f| f.name.name.as_str()).collect();
    names(o).is_ok() && fp_ok(&user, &o.code)
}

/// The input check: `wfB` and distinct function names (Lean's `Program`
/// looks functions up by name). Fails the build otherwise.
pub fn check_input(o: &Object) -> anyhow::Result<()> {
    let mut seen = HashSet::new();
    for f in functions(o) {
        if !seen.insert(f.name.name.as_str()) {
            anyhow::bail!("Yul function `{}` is defined twice in object `{}`", f.name.name, o.name);
        }
    }
    if let Err(e) = scoped(o).and_then(|_| names(o)) {
        anyhow::bail!("Yul object `{}` is not well formed: {e}", o.name);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obj(src: &str) -> Object {
        hd_yul::parse_object(&format!("object \"t\" {{ code {{ {src} }} }}")).unwrap()
    }

    #[test]
    fn scoping() {
        assert!(scoped(&obj("let x := 1 { let y := x } let y := 2 x := y")).is_ok());
        assert!(scoped(&obj("for { let i := 0 } lt(i, 3) { i := add(i, 1) } { let j := i } let j := 0")).is_ok());
        assert!(scoped(&obj("function f(a) -> r { r := a let b := r }")).is_ok());
        // Read before its let, after its block, in a nested function.
        assert!(scoped(&obj("let y := x let x := 1")).is_err());
        assert!(scoped(&obj("{ let x := 1 } let y := x")).is_err());
        assert!(scoped(&obj("let x := 1 function f() -> r { r := x }")).is_err());
        // Shadowing.
        assert!(scoped(&obj("let x := 1 { let x := 2 }")).is_err());
        assert!(scoped(&obj("function f(a) { let a := 1 }")).is_err());
        // A for loop's body variables are not in scope in its post block.
        assert!(scoped(&obj("for { } 1 { pop(j) } { let j := 1 }")).is_err());
    }

    #[test]
    fn names_and_input() {
        assert!(names(&obj("function mload(a) -> r { }")).is_err());
        assert!(names(&obj("function f() { }")).is_ok());
        assert!(check_input(&obj("function f() { } { function f() { } }")).is_err());
        assert!(check_input(&obj("let x := 1 x := add(x, 1)")).is_ok());
    }

    #[test]
    fn free_pointer() {
        assert!(scratch_ok(&obj("mstore(64, memoryguard(0x80)) function f() -> r { }")));
        assert!(!scratch_ok(&obj("mstore(64, f()) function f() -> r { }")));
        assert!(scratch_ok(&obj("let x := 1")));
    }
}
