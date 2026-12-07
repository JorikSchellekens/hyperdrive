//! Memory word forwarding: a Yul -> Yul pass, separate from the lowering.
//!
//! solc keeps its free memory pointer at 0x40 and uses 0x00-0x3f as
//! scratch; every `mload(0x40)` then reads the memory dictionary (two
//! dictionary reads, each also paid again when the dictionary is squashed
//! at the end of the call). This pass replaces an `mload(o)` at a literal
//! offset by the value last stored there when that value is known: a
//! literal, or a variable that is never reassigned and still in scope.
//! Every memory write stays where it is, so memory contents and `msize` are
//! exactly as before; only reads are removed. Folding (`fold.rs`) then turns
//! `add(0x80, 32)` and the allocation's overflow checks into literals.
//!
//! The pass tracks facts "the 32 bytes at [o, o+32) are the value of e",
//! created by `mstore(o, e)` (and by `let x := mload(o)`), along Yul's
//! control flow:
//!
//! - M1 `mload(o)` with a fact for o is replaced by e. By MemoryProof
//!   (`load_eq`, `store_eq`), an mload right after mstore(o, v) returns v,
//!   and writes to bytes outside [o, o+32) do not change what it returns.
//!   mload also expands msize to cover [o, o+32); the write that created
//!   the fact already did, and msize never shrinks, so that is a no-op.
//! - M2 a fact is dropped by every write that may touch [o, o+32): a write
//!   at literal offset and length that overlaps it, any write at a
//!   non-literal offset or length, a call to a user function that may
//!   write there (a summary over the call graph), and any builtin not known
//!   to leave memory alone.
//! - M3 at a join (after `if`, `switch`) only the facts that hold on every
//!   incoming path remain; a branch that ends in a halt, `leave`, `break`
//!   or `continue` does not reach the join. A loop keeps only the facts
//!   about words no part of the loop may write; those hold at every
//!   iteration and after the loop.
//! - M4 a fact about a variable is dropped when the variable's block ends
//!   (it is then out of scope), and only variables never assigned after
//!   their declaration are used, so the variable still holds the stored
//!   value wherever the fact is used.
//! - M5 a function that is not recursive starts with the literal facts
//!   that hold at every one of its call sites, after the arguments are
//!   evaluated (its callers are rewritten first); a recursive function, or
//!   one with a call site the pass did not reach, starts with none.
//! - M6 `hd.slot_hash(p, 64)` (crate::slots) at a literal p with facts
//!   for p and p + 32 becomes `hd.slot_hash_words(a, b)`, and
//!   `hd.slot_hash(p, 32)` with a fact for p becomes `hd.slot_hash_word(a)`.
//!   By M1's argument memory[p..p+64] is then the 64 big-endian bytes of
//!   a and b, whose 16-byte chunks are a.high, a.low, b.high, b.low, so
//!   rt::ctx::slot_hash_words(a, b) = 2^255 + Poseidon(64, a.high, a.low,
//!   b.high, b.low) is slot_hash's value (its spec hashes the length and
//!   the chunks); memory expansion is again a no-op. The hash then needs no
//!   memory reads, and the stores that fed it may become dead (crate::scratch).

use std::collections::{BTreeMap, HashMap, HashSet};

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, Object, Stmt};

/// Memory a statement or call may write: nothing, literal ranges
/// `[start, end)`, or anything (`None`).
type Writes = Option<Vec<(U256, U256)>>;

fn join(a: &mut Writes, b: &Writes) {
    match (a.as_mut(), b) {
        (_, None) => *a = None,
        (None, _) => {}
        (Some(x), Some(y)) => {
            for r in y {
                if !x.contains(r) {
                    x.push(*r);
                }
            }
            if x.len() > 32 {
                *a = None;
            }
        }
    }
}

fn lit(e: &Expr) -> Option<U256> {
    match e {
        Expr::Lit(l) if l.kind != hd_yul::LitKind::LongString => Some(l.value),
        _ => None,
    }
}

/// `[p, p + n)` when both are literals and n > 0; `Some(None)` when n = 0
/// (nothing written); `None` when unknown.
fn range(p: &Expr, n: &Expr) -> Option<Option<(U256, U256)>> {
    let (p, n) = (lit(p)?, lit(n)?);
    if n.is_zero() {
        return Some(None);
    }
    let end = p.checked_add(n)?;
    Some(Some((p, end)))
}

/// Builtins that never write memory (they may read it).
fn no_mem_write(name: &str) -> bool {
    matches!(
        name,
        "add" | "sub" | "mul" | "div" | "sdiv" | "mod" | "smod" | "exp" | "not" | "lt" | "gt" | "slt" | "sgt" | "eq"
            | "iszero" | "and" | "or" | "xor" | "byte" | "shl" | "shr" | "sar" | "addmod" | "mulmod" | "signextend"
            | "clz" | "keccak256" | "pop" | "mload" | "msize" | "sload" | "sstore" | "tload" | "tstore"
            | "calldataload" | "calldatasize" | "returndatasize" | "codesize" | "callvalue" | "caller" | "address"
            | "origin" | "timestamp" | "number" | "chainid" | "coinbase" | "gas" | "gaslimit" | "basefee"
            | "gasprice" | "blobbasefee" | "blobhash" | "blockhash" | "prevrandao" | "difficulty" | "selfbalance" | "balance"
            | "extcodesize" | "extcodehash" | "log0" | "log1"
            | "log2" | "log3" | "log4" | "return" | "revert" | "stop" | "invalid" | "selfdestruct" | "memoryguard"
            | "datasize" | "dataoffset" | "loadimmutable" | "setimmutable" | "linkersymbol" | "create" | "create2"
    ) || matches!(name, crate::slots::SLOT_HASH | crate::slots::SLOT_HASH_WORDS | crate::slots::SLOT_HASH_WORD)
}

/// What a builtin call writes, from its (already rewritten) arguments.
fn builtin_writes(name: &str, a: &[Expr]) -> Writes {
    let r = |p: usize, n: Option<usize>| -> Writes {
        let w = match n {
            Some(n) => range(&a[p], &a[n]),
            None => lit(&a[p]).and_then(|p| Some(Some((p, p.checked_add(U256::from(32))?)))),
        };
        w.map(|w| w.into_iter().collect())
    };
    match (name, a.len()) {
        ("mstore", 2) => r(0, None),
        ("mstore8", 2) => lit(&a[0]).and_then(|p| Some(vec![(p, p.checked_add(U256::from(1))?)])),
        ("calldatacopy" | "codecopy" | "datacopy" | "returndatacopy" | "mcopy", 3) => r(0, Some(2)),
        ("extcodecopy", 4) => r(1, Some(3)),
        ("call", 7) => r(5, Some(6)),
        ("staticcall" | "delegatecall", 6) => r(4, Some(5)),
        _ if no_mem_write(name) => Some(Vec::new()),
        _ => None,
    }
}

fn overlaps(o: U256, (s, e): (U256, U256)) -> bool {
    // [o, o + 32) meets [s, e)
    o < e && s < o.saturating_add(U256::from(32))
}

/// Facts: literal offset -> the stored value (a literal or a variable).
#[derive(Clone, Default, PartialEq)]
struct Facts(BTreeMap<U256, Expr>);

impl Facts {
    fn kill(&mut self, w: &Writes) {
        match w {
            None => self.0.clear(),
            Some(rs) => self.0.retain(|o, _| !rs.iter().any(|r| overlaps(*o, *r))),
        }
    }
    fn meet(&mut self, other: &Facts) {
        self.0.retain(|o, e| other.0.get(o) == Some(e));
    }
    fn literals(&self) -> Facts {
        Facts(self.0.iter().filter(|(_, e)| lit(e).is_some()).map(|(o, e)| (*o, e.clone())).collect())
    }
}

/// Run the pass on one object's code (not its nested objects).
pub fn forward_object(o: &Object) -> Object {
    let mut fns: Vec<&FunctionDef> = Vec::new();
    collect_functions(&o.code, &mut fns);
    let defs: HashMap<String, &FunctionDef> = fns.iter().map(|f| (f.name.name.clone(), *f)).collect();
    // Call sites per function, and the function (None: top level) holding them.
    let mut sites: HashMap<String, Vec<Option<String>>> = HashMap::new();
    let tally = |b: &Block, owner: Option<String>, sites: &mut HashMap<String, Vec<Option<String>>>| {
        let mut calls = Vec::new();
        calls_in_block(b, &mut calls);
        for c in calls {
            if defs.contains_key(&c) {
                sites.entry(c).or_default().push(owner.clone());
            }
        }
    };
    tally(&o.code, None, &mut sites);
    for f in &fns {
        tally(&f.body, Some(f.name.name.clone()), &mut sites);
    }
    let writes = summaries(&fns);
    // Functions whose entry facts come from their call sites: not directly
    // recursive.
    let unique: HashSet<String> = sites
        .iter()
        .filter(|(f, s)| !s.iter().any(|o| o.as_deref() == Some(f.as_str())))
        .map(|(f, _)| f.clone())
        .collect();

    // Fresh names continue after those of earlier rounds (`freshStart`: past
    // every identifier `_hd_w<digits>..`).
    let mut names = Vec::new();
    names_in_block(&o.code, &mut names);
    let fresh = names
        .iter()
        .filter_map(|n| n.strip_prefix(FRESH)?.split(|c: char| !c.is_ascii_digit()).next()?.parse::<usize>().ok())
        .max()
        .map_or(0, |m| m + 1);

    // One rewrite of the code, then of every function in order, from entry
    // facts `e` (Lean `memfwdWith`): the code, the bodies, and the literal
    // facts recorded at each call of a unique function.
    type Run = (Block, HashMap<String, Block>, HashMap<String, Vec<Facts>>);
    let run = |e: &HashMap<String, Facts>| -> Run {
        let mut entry: HashMap<String, Vec<Facts>> = HashMap::new();
        let mut fw = Fw { writes: &writes, unique: &unique, entry: &mut entry, assigned: assigned_vars(&o.code), scopes: Vec::new(), fresh };
        let code = fw.block(&o.code, Facts::default()).0;
        let mut done: HashMap<String, Block> = HashMap::new();
        for f in &fns {
            fw.assigned = assigned_vars(&f.body);
            fw.scopes.clear();
            let start = e.get(&f.name.name).cloned().unwrap_or_default();
            let (body, _) = fw.block(&f.body, start);
            done.insert(f.name.name.clone(), body);
        }
        (code, done, entry)
    };
    // M5 (`entryStep`): a unique function whose every call site was reached
    // starts with the literal facts common to all of them. Absent: none.
    let step = |at: &HashMap<String, Vec<Facts>>| -> HashMap<String, Facts> {
        let mut e = HashMap::new();
        for f in &fns {
            let n = &f.name.name;
            if let Some(v) = at.get(n) {
                if unique.contains(n) && v.len() == sites[n].len() && !v.is_empty() {
                    let mut m = v[0].clone();
                    for x in &v[1..] {
                        m.meet(x);
                    }
                    let m = m.literals();
                    if !m.0.is_empty() {
                        e.insert(n.clone(), m);
                    }
                }
            }
        }
        e
    };
    // Entry facts: `entryStep` from none, `fns + 1` times or until a fixed
    // point (`entries`); every later round would repeat it.
    let mut e: HashMap<String, Facts> = HashMap::new();
    let mut out = run(&e);
    for _ in 0..=fns.len() {
        let e2 = step(&out.2);
        if e2 == e {
            break;
        }
        e = e2;
        out = run(&e);
    }
    // `entryOK`: the facts hold at every recorded call (always so at a fixed
    // point, `entryOK_of_fix`); otherwise none.
    let ok = out.2.iter().all(|(g, at)| match e.get(g) {
        Some(eg) => at.iter().all(|fa| eg.0.iter().all(|(o, x)| fa.0.get(o) == Some(x))),
        None => true,
    }) && e.iter().all(|(g, eg)| unique.contains(g) && eg.0.values().all(|x| lit(x).is_some()));
    if !ok {
        out = run(&HashMap::new());
    }
    let mut o = o.clone();
    o.code = replace_bodies(&out.0, &out.1);
    o
}

/// Every identifier of a block (`namesL`): variables, called functions,
/// function names, parameters and return variables.
fn names_in_block(b: &Block, out: &mut Vec<String>) {
    fn expr(e: &Expr, out: &mut Vec<String>) {
        match e {
            Expr::Ident(i) => out.push(i.name.clone()),
            Expr::Call { name, args, .. } => {
                out.push(name.name.clone());
                for a in args {
                    expr(a, out);
                }
            }
            Expr::Lit(_) => {}
        }
    }
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.push(f.name.name.clone());
                out.extend(f.params.iter().chain(&f.returns).map(|x| x.name.clone()));
                names_in_block(&f.body, out);
            }
            Stmt::Block(b) => names_in_block(b, out),
            Stmt::Let { vars, value, .. } => {
                out.extend(vars.iter().map(|x| x.name.clone()));
                if let Some(e) = value {
                    expr(e, out);
                }
            }
            Stmt::Assign { vars, value, .. } => {
                out.extend(vars.iter().map(|x| x.name.clone()));
                expr(value, out);
            }
            Stmt::Expr(e) => expr(e, out),
            Stmt::If { cond, body, .. } => {
                expr(cond, out);
                names_in_block(body, out);
            }
            Stmt::Switch { expr: e, cases, default, .. } => {
                expr(e, out);
                for c in cases {
                    names_in_block(&c.body, out);
                }
                if let Some(d) = default {
                    names_in_block(d, out);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                names_in_block(init, out);
                expr(cond, out);
                names_in_block(post, out);
                names_in_block(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
        }
    }
}

fn replace_bodies(b: &Block, done: &HashMap<String, Block>) -> Block {
    let stmts = b
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::Function(f) => {
                let body = done.get(&f.name.name).cloned().unwrap_or_else(|| f.body.clone());
                Stmt::Function(FunctionDef { body: replace_bodies(&body, done), ..f.clone() })
            }
            Stmt::Block(b) => Stmt::Block(replace_bodies(b, done)),
            Stmt::If { cond, body, loc } => Stmt::If { cond: cond.clone(), body: replace_bodies(body, done), loc: *loc },
            Stmt::Switch { expr, cases, default, loc } => Stmt::Switch {
                expr: expr.clone(),
                cases: cases.iter().map(|c| hd_yul::Case { value: c.value.clone(), body: replace_bodies(&c.body, done) }).collect(),
                default: default.as_ref().map(|d| replace_bodies(d, done)),
                loc: *loc,
            },
            Stmt::For { init, cond, post, body, loc } => Stmt::For {
                init: replace_bodies(init, done),
                cond: cond.clone(),
                post: replace_bodies(post, done),
                body: replace_bodies(body, done),
                loc: *loc,
            },
            other => other.clone(),
        })
        .collect();
    Block { stmts, loc: b.loc }
}

pub(crate) fn collect_functions<'a>(b: &'a Block, out: &mut Vec<&'a FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.push(f);
                collect_functions(&f.body, out);
            }
            Stmt::Block(b) | Stmt::If { body: b, .. } => collect_functions(b, out),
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

fn assigned_vars(b: &Block) -> HashSet<String> {
    let mut out = HashSet::new();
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
                _ => {}
            }
        }
    }
    walk(b, &mut out);
    out
}

fn calls_in_expr(e: &Expr, out: &mut Vec<String>) {
    if let Expr::Call { name, args, .. } = e {
        out.push(name.name.clone());
        for a in args {
            calls_in_expr(a, out);
        }
    }
}

fn calls_in_block(b: &Block, out: &mut Vec<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(_) => {}
            Stmt::Block(b) => calls_in_block(b, out),
            Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } | Stmt::Expr(e) => calls_in_expr(e, out),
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
            _ => {}
        }
    }
}

/// What each user function may write (fixed point over the call graph).
fn summaries(fns: &[&FunctionDef]) -> HashMap<String, Writes> {
    let mut w: HashMap<String, Writes> = fns.iter().map(|f| (f.name.name.clone(), Some(Vec::new()))).collect();
    // A summary grows at most 33 times (up to 32 ranges, then None), so a
    // round that changes nothing comes within 33 * fns + 1 rounds; Lean runs
    // this many (`MemFwd.summaries_eq`, `summaries_rust`).
    for _ in 0..34 * (fns.len() + 1) {
        let mut changed = false;
        for f in fns {
            let mut acc: Writes = Some(Vec::new());
            block_writes(&f.body, &w, &mut acc);
            if acc != w[&f.name.name] {
                // Only grows: ranges are added, or it becomes None.
                let mut j = w[&f.name.name].clone();
                join(&mut j, &acc);
                if j != w[&f.name.name] {
                    w.insert(f.name.name.clone(), j);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    w
}

fn expr_writes(e: &Expr, w: &HashMap<String, Writes>, acc: &mut Writes) {
    if let Expr::Call { name, args, .. } = e {
        for a in args {
            expr_writes(a, w, acc);
        }
        match w.get(&name.name) {
            Some(fw) => join(acc, fw),
            None => join(acc, &builtin_writes(&name.name, args)),
        }
    }
}

/// Does this block surely end the call frame once entered: a halt at its
/// top level, and no `break`, `continue` or `leave` anywhere in it that
/// could leave it first?
fn surely_halts(b: &Block) -> bool {
    fn escapes(b: &Block) -> bool {
        b.stmts.iter().any(|s| match s {
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => true,
            Stmt::Block(b) | Stmt::If { body: b, .. } => escapes(b),
            Stmt::Switch { cases, default, .. } => cases.iter().any(|c| escapes(&c.body)) || default.as_ref().is_some_and(escapes),
            Stmt::For { init, post, body, .. } => escapes(init) || escapes(post) || escapes(body),
            _ => false,
        })
    }
    let halt = b.stmts.iter().any(|s| matches!(s, Stmt::Expr(Expr::Call { name, .. }) if matches!(name.name.as_str(), "return" | "revert" | "stop" | "invalid" | "selfdestruct")));
    halt && !escapes(b)
}

/// Writes that a continuation can observe: a branch that surely halts
/// (`if c { mstore(0, sel) revert(0, 4) }`) ends the frame, so its writes
/// are never read by code after the call or the loop (M2).
fn block_writes(b: &Block, w: &HashMap<String, Writes>, acc: &mut Writes) {
    if surely_halts(b) {
        // Only the condition-free prefix up to the halt runs; none of it
        // reaches a continuation.
        return;
    }
    for s in &b.stmts {
        match s {
            Stmt::Function(_) | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
            Stmt::Block(b) => block_writes(b, w, acc),
            Stmt::Let { value, .. } => {
                if let Some(e) = value {
                    expr_writes(e, w, acc)
                }
            }
            Stmt::Assign { value: e, .. } | Stmt::Expr(e) => expr_writes(e, w, acc),
            Stmt::If { cond, body, .. } => {
                expr_writes(cond, w, acc);
                block_writes(body, w, acc);
            }
            Stmt::Switch { expr, cases, default, .. } => {
                expr_writes(expr, w, acc);
                for c in cases {
                    block_writes(&c.body, w, acc);
                }
                if let Some(d) = default {
                    block_writes(d, w, acc);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                block_writes(init, w, acc);
                expr_writes(cond, w, acc);
                block_writes(post, w, acc);
                block_writes(body, w, acc);
            }
        }
    }
}

struct Fw<'a> {
    writes: &'a HashMap<String, Writes>,
    unique: &'a HashSet<String>,
    /// Literal facts at each call site reached so far, by callee.
    entry: &'a mut HashMap<String, Vec<Facts>>,
    assigned: HashSet<String>,
    /// Variables declared in each open block (M4).
    scopes: Vec<Vec<String>>,
    /// Next fresh variable number for M7.
    fresh: usize,
}

/// M7: the name of the n-th variable this pass introduces.
const FRESH: &str = "_hd_w";

/// Does executing this statement never fall through to the next one?
fn diverges(s: &Stmt) -> bool {
    match s {
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => true,
        Stmt::Expr(Expr::Call { name, .. }) => matches!(name.name.as_str(), "return" | "revert" | "stop" | "invalid" | "selfdestruct"),
        Stmt::Block(b) => b.stmts.iter().any(diverges),
        _ => false,
    }
}

impl Fw<'_> {
    /// Rewrite a block; returns it and the facts at its end (None when the
    /// end is unreachable).
    fn block(&mut self, b: &Block, mut f: Facts) -> (Block, Option<Facts>) {
        self.scopes.push(Vec::new());
        let mut stmts = Vec::with_capacity(b.stmts.len());
        let mut live = true;
        for (si, s) in b.stmts.iter().enumerate() {
            // M7: `mstore(o, e)` with o a scratch word and e a call becomes
            // `let t := e  mstore(o, t)` (t fresh): Yul evaluates e before
            // the literal o, so the order of effects is unchanged, and the
            // stored word now has a never-reassigned name a fact can hold.
            if let Stmt::Expr(Expr::Call { name, args, loc }) = s {
                if name.name == "mstore" && args.len() == 2 && matches!(args[1], Expr::Call { .. }) && lit(&args[0]).is_some_and(|o| o == U256::ZERO || o == U256::from(32)) {
                    let t = hd_yul::Ident { name: format!("{FRESH}{}", self.fresh), loc: name.loc };
                    self.fresh += 1;
                    let let_t = Stmt::Let { vars: vec![t.clone()], value: Some(args[1].clone()), loc: *loc };
                    stmts.push(self.stmt(&let_t, &mut f));
                    let store = Stmt::Expr(Expr::Call { name: name.clone(), args: vec![args[0].clone(), Expr::Ident(t)], loc: *loc });
                    stmts.push(self.stmt(&store, &mut f));
                    continue;
                }
            }
            let s2 = self.stmt(s, &mut f);
            if diverges(&s2) {
                live = false;
            }
            stmts.push(s2);
            if !live {
                // Code after a divergent statement is unreachable: keep it as is.
                for rest in &b.stmts[si + 1..] {
                    stmts.push(rest.clone());
                }
                break;
            }
        }
        let declared = self.scopes.pop().unwrap_or_default();
        f.0.retain(|_, e| !matches!(e, Expr::Ident(i) if declared.contains(&i.name)));
        (Block { stmts, loc: b.loc }, live.then_some(f))
    }

    fn declare(&mut self, name: &str) {
        if let Some(s) = self.scopes.last_mut() {
            s.push(name.to_string());
        }
    }

    fn stmt(&mut self, s: &Stmt, f: &mut Facts) -> Stmt {
        match s {
            Stmt::Function(_) => s.clone(),
            Stmt::Block(b) => {
                let (b, out) = self.block(b, f.clone());
                *f = out.unwrap_or_default();
                Stmt::Block(b)
            }
            Stmt::Let { vars, value, loc } => {
                let value = value.as_ref().map(|e| self.expr(e, f));
                for v in vars {
                    self.declare(&v.name);
                }
                // M1 for later loads: `let x := mload(o)` records o -> x.
                if let ([v], Some(Expr::Call { name, args, .. })) = (vars.as_slice(), &value) {
                    if name.name == "mload" && !self.assigned.contains(&v.name) {
                        if let Some(o) = lit(&args[0]) {
                            f.0.insert(o, Expr::Ident(v.clone()));
                        }
                    }
                }
                Stmt::Let { vars: vars.clone(), value, loc: *loc }
            }
            Stmt::Assign { vars, value, loc } => {
                let value = self.expr(value, f);
                // Assigned variables never appear in facts (M4); nothing to drop.
                Stmt::Assign { vars: vars.clone(), value, loc: *loc }
            }
            Stmt::Expr(e) => Stmt::Expr(self.expr(e, f)),
            Stmt::If { cond, body, loc } => {
                let cond = self.expr(cond, f);
                let (body, out) = self.block(body, f.clone());
                if let Some(out) = out {
                    f.meet(&out);
                }
                Stmt::If { cond, body, loc: *loc }
            }
            Stmt::Switch { expr, cases, default, loc } => {
                let expr = self.expr(expr, f);
                let before = f.clone();
                let mut after: Option<Facts> = if default.is_none() { Some(before.clone()) } else { None };
                let mut meet = |out: Option<Facts>| {
                    if let Some(o) = out {
                        match &mut after {
                            Some(a) => a.meet(&o),
                            None => after = Some(o),
                        }
                    }
                };
                let mut new_cases = Vec::new();
                for c in cases {
                    let (b, out) = self.block(&c.body, before.clone());
                    meet(out);
                    new_cases.push(hd_yul::Case { value: c.value.clone(), body: b });
                }
                let default = default.as_ref().map(|d| {
                    let (b, out) = self.block(d, before.clone());
                    meet(out);
                    b
                });
                *f = after.unwrap_or_default();
                Stmt::Switch { expr, cases: new_cases, default, loc: *loc }
            }
            Stmt::For { init, cond, post, body, loc } => {
                // The init block's scope covers the whole loop.
                self.scopes.push(Vec::new());
                let mut init_stmts = Vec::new();
                for s in &init.stmts {
                    init_stmts.push(self.stmt(s, f));
                }
                let mut w: Writes = Some(Vec::new());
                expr_writes(cond, self.writes, &mut w);
                block_writes(body, self.writes, &mut w);
                block_writes(post, self.writes, &mut w);
                f.kill(&w);
                let head = f.clone();
                let mut fc = head.clone();
                let cond = self.expr(cond, &mut fc);
                let (body, _) = self.block(body, head.clone());
                let (post, _) = self.block(post, head.clone());
                let declared = self.scopes.pop().unwrap_or_default();
                f.0.retain(|_, e| !matches!(e, Expr::Ident(i) if declared.contains(&i.name)));
                Stmt::For { init: Block { stmts: init_stmts, loc: init.loc }, cond, post, body, loc: *loc }
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => s.clone(),
        }
    }

    /// Rewrite an expression, updating the facts with its effects in Yul's
    /// evaluation order (arguments right to left, then the call).
    fn expr(&mut self, e: &Expr, f: &mut Facts) -> Expr {
        let Expr::Call { name, args, loc } = e else { return e.clone() };
        let mut new_args: Vec<Expr> = args.clone();
        for i in (0..args.len()).rev() {
            new_args[i] = self.expr(&args[i], f);
        }
        let n = name.name.as_str();
        if let Some(w) = self.writes.get(n) {
            if self.unique.contains(n) {
                // M5: the callee starts with the literal facts at this call.
                self.entry.entry(n.to_string()).or_default().push(f.literals());
            }
            f.kill(w);
            return Expr::Call { name: name.clone(), args: new_args, loc: *loc };
        }
        // M6: a slot hash of known words reads no memory.
        if n == crate::slots::SLOT_HASH && new_args.len() == 2 {
            if let (Some(p), Some(len)) = (lit(&new_args[0]), lit(&new_args[1])) {
                let word = |o: Option<U256>| o.and_then(|o| f.0.get(&o).cloned());
                let call = |n: &str, args: Vec<Expr>| Expr::Call { name: hd_yul::Ident { name: n.into(), loc: name.loc }, args, loc: *loc };
                if len == U256::from(64) {
                    if let (Some(a), Some(b)) = (word(Some(p)), word(p.checked_add(U256::from(32)))) {
                        return call(crate::slots::SLOT_HASH_WORDS, vec![a, b]);
                    }
                } else if len == U256::from(32) {
                    if let Some(a) = word(Some(p)) {
                        return call(crate::slots::SLOT_HASH_WORD, vec![a]);
                    }
                }
            }
        }
        if n == "mload" && new_args.len() == 1 {
            if let Some(o) = lit(&new_args[0]) {
                if let Some(v) = f.0.get(&o) {
                    return v.clone();
                }
            }
        }
        f.kill(&builtin_writes(n, &new_args));
        if n == "mstore" && new_args.len() == 2 {
            if let Some(o) = lit(&new_args[0]) {
                // memoryguard(x) = x (solc's free memory pointer start).
                let v = match &new_args[1] {
                    Expr::Call { name, args, .. }
                        if name.name == "memoryguard" && args.len() == 1 && lit(&args[0]).is_some() =>
                    {
                        &args[0]
                    }
                    v => v,
                };
                let usable = match v {
                    Expr::Lit(_) => lit(v).is_some(),
                    Expr::Ident(i) => !self.assigned.contains(&i.name),
                    _ => false,
                };
                if usable {
                    f.0.insert(o, v.clone());
                }
            }
        }
        Expr::Call { name: name.clone(), args: new_args, loc: *loc }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> String {
        let o = hd_yul::parse_object(&format!("object \"t\" {{ code {{ {src} }} }}")).unwrap();
        hd_yul::print_block(&forward_object(&o).code)
    }

    #[test]
    fn forwards_free_pointer() {
        let s = run("mstore(64, 128) let p := mload(64) mstore(0, 1) sstore(0, mload(64))");
        assert!(s.contains("let p := 128") && s.contains("sstore(0, 128)"), "{s}");
    }

    #[test]
    fn kills_on_overlap_and_unknown() {
        let s = run("mstore(64, 128) mstore(68, 1) sstore(0, mload(64))");
        assert!(s.contains("mload(64)"), "{s}");
        let s = run("mstore(64, 128) mstore(calldataload(0), 1) sstore(0, mload(64))");
        assert!(s.contains("mload(64)"), "{s}");
        let s = run("mstore(64, 128) calldatacopy(0, 0, 96) sstore(0, mload(64))");
        assert!(s.contains("mload(64)"), "{s}");
    }

    #[test]
    fn joins_and_functions() {
        // A branch that reverts does not reach the join; one that writes does.
        let s = run("mstore(64, 128) if calldataload(0) { revert(0, 0) } sstore(0, mload(64))");
        assert!(s.contains("sstore(0, 128)"), "{s}");
        let s = run("mstore(64, 128) if calldataload(0) { mstore(64, 1) } sstore(0, mload(64))");
        assert!(s.contains("mload(64)"), "{s}");
        // A function called once starts with the caller's facts; a writer kills.
        let s = run("function f() -> r { r := mload(64) } function g() { mstore(64, 7) } mstore(64, 128) sstore(0, f()) g() sstore(1, mload(64))");
        assert!(s.contains("r := 128") && s.contains("sstore(1, mload(64))"), "{s}");
        // A loop that writes the word keeps no fact about it.
        let s = run("mstore(64, 128) for { let i := 0 } lt(i, 2) { i := add(i, 1) } { sstore(i, mload(64)) mstore(64, i) }");
        assert!(s.contains("sstore(i, mload(64))"), "{s}");
    }

    #[test]
    fn variable_facts_respect_scope() {
        let s = run("{ let x := calldataload(0) mstore(64, x) } sstore(0, mload(64))");
        assert!(s.contains("sstore(0, mload(64))"), "{s}");
    }
}
