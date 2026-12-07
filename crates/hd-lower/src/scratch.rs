//! Dead scratch stores: a Yul -> Yul pass, separate from the lowering.
//!
//! solc hashes a mapping key by storing the key and the slot in its
//! scratch words (bytes 0x00-0x1f and 0x20-0x3f) and hashing those 64
//! bytes. Once memory forwarding (crate::memfwd, M6) has turned such a
//! hash into `hd.slot_hash_words(key, slot)`, which reads no memory, the
//! two stores are often never read: the next mapping access overwrites
//! them. Each costs two dictionary writes, paid again when the memory
//! dictionary is squashed at the end of the call. This pass removes
//! `mstore(p, v)` statements (literal p <= 32, so inside the scratch words)
//! whose bytes are all dead.
//!
//! Liveness is the textbook backward analysis, for the 64 scratch bytes
//! only (a bit each), over Yul's structured control flow:
//!
//! - S1 a word is read by every builtin whose memory input may overlap it:
//!   `mload`, `keccak256`, `hd.slot_hash`, `return`, `revert`, `log0`-`log4`,
//!   `create`, `create2`, the input of `call`, `staticcall` and
//!   `delegatecall`, the source of `mcopy`. A non-literal range reads every
//!   byte, and so does any builtin not listed as reading no memory.
//! - S2 `mstore(p, v)` and `mstore8(p, v)` at a literal p write their bytes,
//!   which are dead before them unless `v` reads them. No other write kills.
//! - S3 a halt (`return`, `revert`, `stop`, `invalid`, `selfdestruct`) ends
//!   the call frame: nothing is live after it (EVM memory does not outlive
//!   the frame), and the top level falls off its end into `stop`.
//! - S4 a user function call: the bytes live before it are those its body
//!   reads before writing (gen) plus those live after it that some path
//!   through the body leaves unwritten (thru), from summaries that are a
//!   least fixed point over the call graph, recursion included. A body is
//!   rewritten with the bytes live after any of its call sites at its exits
//!   (`leave` and the end of the body).
//! - S5 loops: the words live at the loop head are a least fixed point of
//!   cond, body (`continue` to the post block, `break` to the exit) and post.
//!
//! A store to a dead word changes no later read of memory, so every
//! `mload`, hash, return, revert and log sees the same bytes. Its only
//! other effect is memory expansion: the pass applies only when the
//! object's code starts with `mstore(64, ..)`, solc's free memory pointer
//! setup, after which memory is at least 96 bytes and a store below 64
//! leaves `msize` unchanged. The stored value is still evaluated (as
//! `pop(v)` when it is a call), so its effects stay.

use std::collections::HashMap;

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, Object, Stmt};

/// Scratch bytes that may be read later: bit i is byte i (0 <= i < 64).
type Live = u64;
const ALL: Live = u64::MAX;

/// The scratch bytes [p, end) (p <= end, clipped to 64).
fn span(p: U256, end: U256) -> Live {
    let sixty_four = U256::from(64);
    if p >= sixty_four {
        return 0;
    }
    let lo = p.to::<u64>();
    let hi = if end >= sixty_four { 64 } else { end.to::<u64>() };
    if hi <= lo {
        return 0;
    }
    let ones = if hi - lo == 64 { u64::MAX } else { (1u64 << (hi - lo)) - 1 };
    ones << lo
}

fn lit(e: &Expr) -> Option<U256> {
    match e {
        Expr::Lit(l) if l.kind != hd_yul::LitKind::LongString => Some(l.value),
        _ => None,
    }
}

/// The scratch words [p, p + n) overlaps (all when not literal).
fn words(p: &Expr, n: &Expr) -> Live {
    words_at(lit(p), lit(n))
}

fn words_at(p: Option<U256>, n: Option<U256>) -> Live {
    let (Some(p), Some(n)) = (p, n) else { return ALL };
    if n.is_zero() {
        return 0;
    }
    let Some(end) = p.checked_add(n) else { return ALL };
    span(p, end)
}

/// Builtins that read no memory.
fn no_mem_read(name: &str) -> bool {
    matches!(
        name,
        "add" | "sub" | "mul" | "div" | "sdiv" | "mod" | "smod" | "exp" | "not" | "lt" | "gt" | "slt" | "sgt" | "eq"
            | "iszero" | "and" | "or" | "xor" | "byte" | "shl" | "shr" | "sar" | "addmod" | "mulmod" | "signextend"
            | "clz" | "pop" | "msize" | "sload" | "sstore" | "tload" | "tstore" | "mstore" | "mstore8"
            | "calldataload" | "calldatasize" | "calldatacopy" | "codecopy" | "datacopy" | "returndatacopy"
            | "returndatasize" | "codesize" | "callvalue" | "caller" | "address" | "origin" | "timestamp" | "number"
            | "chainid" | "coinbase" | "gas" | "gaslimit" | "basefee" | "gasprice" | "blobbasefee" | "blobhash" | "blockhash"
            | "prevrandao" | "difficulty" | "extcodehash" | "extcodecopy"
            | "selfbalance" | "balance" | "extcodesize" | "stop" | "invalid" | "selfdestruct" | "memoryguard"
            | "datasize" | "dataoffset" | "loadimmutable" | "setimmutable" | "linkersymbol"
    ) || matches!(name, crate::slots::SLOT_HASH_WORDS | crate::slots::SLOT_HASH_WORD)
}

/// S1: the words a builtin call may read.
fn reads(name: &str, a: &[Expr]) -> Live {
    let w = |p: usize, n: usize| if a.len() > p.max(n) { words(&a[p], &a[n]) } else { ALL };
    match name {
        "mload" if a.len() == 1 => words_at(lit(&a[0]), Some(U256::from(32))),
        "keccak256" | "return" | "revert" | "log0" | "log1" | "log2" | "log3" | "log4" => w(0, 1),
        n if n == crate::slots::SLOT_HASH => w(0, 1),
        "create" | "create2" => w(1, 2),
        "call" => w(3, 4),
        "staticcall" | "delegatecall" => w(2, 3),
        "mcopy" => w(1, 2),
        n if no_mem_read(n) => 0,
        _ => ALL,
    }
}

/// S2: the scratch bytes an `mstore` or `mstore8` at a literal offset writes.
fn kills(name: &str, a: &[Expr]) -> Live {
    let n = match name {
        "mstore" => 32u64,
        "mstore8" => 1,
        _ => return 0,
    };
    match (a.len(), a.first().and_then(lit)) {
        (2, Some(p)) => p.checked_add(U256::from(n)).map_or(0, |end| span(p, end)),
        _ => 0,
    }
}

/// The bytes of a removable store: `mstore(p, v)` at a literal p <= 32,
/// which writes inside the scratch words only.
fn removable(a: &[Expr]) -> Live {
    match a.first().and_then(lit) {
        Some(p) if p <= U256::from(32) => kills("mstore", a),
        _ => 0,
    }
}

fn halts(name: &str) -> bool {
    matches!(name, "return" | "revert" | "stop" | "invalid" | "selfdestruct")
}

/// Run the pass on one object's code (not its nested objects).
pub fn eliminate_object(o: &Object) -> Object {
    if !starts_with_free_pointer(&o.code) {
        return o.clone();
    }
    let mut fns: Vec<&FunctionDef> = Vec::new();
    crate::memfwd::collect_functions(&o.code, &mut fns);
    let mut a = An { gen_: HashMap::new(), thru: HashMap::new(), exit: HashMap::new(), track_exit: false, cur_exit: 0, brk: Vec::new(), changed: false };
    for f in &fns {
        a.gen_.insert(f.name.name.clone(), 0);
        a.thru.insert(f.name.name.clone(), 0);
        a.exit.insert(f.name.name.clone(), 0);
    }
    // S4, summaries: live before a call is gen | (live after & thru), with
    // gen the body analysed with nothing live at its exits and thru (a
    // superset of gen) with everything live there. The analysis is a
    // gen/kill one, so this is exact; both are least fixed points (they
    // only grow, 64 bits per function). A round that changes nothing comes
    // within 128 * fns + 1 rounds (Lean: `ScratchProof.genRust_eq`).
    for _ in 0..=128 * fns.len() {
        a.changed = false;
        for f in &fns {
            let n = &f.name.name;
            a.cur_exit = 0;
            let g = a.block(&f.body, 0);
            a.cur_exit = ALL;
            let t = a.block(&f.body, ALL);
            for (m, v) in [(&mut a.gen_, g), (&mut a.thru, t)] {
                let e = m.get_mut(n).unwrap();
                if *e | v != *e {
                    *e |= v;
                    a.changed = true;
                }
            }
        }
        if !a.changed {
            break;
        }
    }
    // Then what is live after each function's call sites (its exits), for
    // rewriting its body.
    a.track_exit = true;
    // Within 64 * fns + 1 rounds (`ScratchProof.exitRust_eq`).
    for _ in 0..=64 * fns.len() {
        a.changed = false;
        a.cur_exit = 0;
        a.block(&o.code, 0);
        for f in &fns {
            a.cur_exit = a.exit[&f.name.name];
            a.block(&f.body, a.cur_exit);
        }
        if !a.changed {
            break;
        }
    }
    a.track_exit = false;
    let mut o = o.clone();
    o.code = a.rewrite_block(&o.code, 0, None);
    o
}

/// S-setup: the first statement executed is `mstore(64, ..)`.
fn starts_with_free_pointer(b: &Block) -> bool {
    for s in &b.stmts {
        match s {
            Stmt::Function(_) => continue,
            Stmt::Block(b) => return starts_with_free_pointer(b),
            Stmt::Expr(Expr::Call { name, args, .. }) => {
                return name.name == "mstore" && args.len() == 2 && lit(&args[0]) == Some(U256::from(64));
            }
            _ => return false,
        }
    }
    false
}

struct An {
    /// Bytes live at each function's entry with none live at its exits.
    gen_: HashMap<String, Live>,
    /// Bytes live at each function's entry with all live at its exits.
    thru: HashMap<String, Live>,
    /// Bytes live after any call of each function.
    exit: HashMap<String, Live>,
    /// Record call sites into `exit`.
    track_exit: bool,
    /// Words live at the exits of the function being analysed.
    cur_exit: Live,
    /// (break, continue) targets of the enclosing loops.
    brk: Vec<(Live, Live)>,
    changed: bool,
}

impl An {
    /// Words live before `e` is evaluated, given those live after.
    fn expr(&mut self, e: &Expr, mut live: Live) -> Live {
        let Expr::Call { name, args, .. } = e else { return live };
        let n = name.name.as_str();
        if let Some(&g) = self.gen_.get(n) {
            if self.track_exit {
                let x = self.exit.get_mut(n).unwrap();
                if *x | live != *x {
                    *x |= live;
                    self.changed = true;
                }
            }
            live = g | (live & self.thru[n]);
        } else {
            if halts(n) {
                live = 0;
            }
            live = (live & !kills(n, args)) | reads(n, args);
        }
        // Arguments are evaluated right to left: walk them left to right.
        for a in args {
            live = self.expr(a, live);
        }
        live
    }

    fn block(&mut self, b: &Block, live: Live) -> Live {
        let mut live = live;
        for s in b.stmts.iter().rev() {
            live = self.stmt(s, live);
        }
        live
    }

    fn stmt(&mut self, s: &Stmt, live: Live) -> Live {
        match s {
            Stmt::Function(_) => live,
            Stmt::Block(b) => self.block(b, live),
            Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } | Stmt::Expr(e) => self.expr(e, live),
            Stmt::Let { value: None, .. } => live,
            Stmt::If { cond, body, .. } => {
                let b = self.block(body, live);
                self.expr(cond, live | b)
            }
            Stmt::Switch { expr, cases, default, .. } => {
                let mut l = if default.is_some() { 0 } else { live };
                for c in cases {
                    l |= self.block(&c.body, live);
                }
                if let Some(d) = default {
                    l |= self.block(d, live);
                }
                self.expr(expr, l)
            }
            Stmt::For { init, cond, post, body, .. } => {
                let head = self.loop_head(cond, post, body, live);
                self.block(init, head)
            }
            Stmt::Break(_) => self.brk.last().map(|b| b.0).unwrap_or(ALL),
            Stmt::Continue(_) => self.brk.last().map(|b| b.1).unwrap_or(ALL),
            Stmt::Leave(_) => self.cur_exit,
        }
    }

    /// S5: words live at the loop head (before cond), given those live after the loop.
    fn loop_head(&mut self, cond: &Expr, post: &Block, body: &Block, exit: Live) -> Live {
        let mut head = 0;
        loop {
            let p = self.block(post, head);
            self.brk.push((exit, p));
            let b = self.block(body, p);
            self.brk.pop();
            let h = self.expr(cond, exit | b);
            if h | head == head {
                return head;
            }
            head |= h;
        }
    }

    /// Rewrite with the converged summaries: drop dead scratch stores.
    /// `exit` is the function's exit set (None: top level).
    fn rewrite_block(&mut self, b: &Block, live: Live, exit: Option<Live>) -> Block {
        let mut live = live;
        let mut out: Vec<Stmt> = Vec::with_capacity(b.stmts.len());
        for s in b.stmts.iter().rev() {
            let before = self.stmt(s, live);
            if let Some(s2) = self.rewrite_stmt(s, live, exit) {
                out.push(s2);
            }
            live = before;
        }
        out.reverse();
        Block { stmts: out, loc: b.loc }
    }

    /// The statement rewritten, given the words live after it (None: removed).
    fn rewrite_stmt(&mut self, s: &Stmt, live: Live, exit: Option<Live>) -> Option<Stmt> {
        Some(match s {
            Stmt::Function(f) => {
                let x = self.exit[&f.name.name];
                let saved = (self.cur_exit, std::mem::take(&mut self.brk));
                self.cur_exit = x;
                let body = self.rewrite_block(&f.body, x, Some(x));
                (self.cur_exit, self.brk) = saved;
                Stmt::Function(FunctionDef { body, ..f.clone() })
            }
            Stmt::Expr(Expr::Call { name, args, loc }) if name.name == "mstore" && args.len() == 2 => {
                let k = removable(args);
                if k != 0 && live & k == 0 {
                    return match &args[1] {
                        Expr::Lit(_) | Expr::Ident(_) => None,
                        v => Some(Stmt::Expr(Expr::Call {
                            name: hd_yul::Ident { name: "pop".into(), loc: name.loc },
                            args: vec![v.clone()],
                            loc: *loc,
                        })),
                    };
                }
                s.clone()
            }
            Stmt::Block(b) => Stmt::Block(self.rewrite_block(b, live, exit)),
            Stmt::If { cond, body, loc } => Stmt::If { cond: cond.clone(), body: self.rewrite_block(body, live, exit), loc: *loc },
            Stmt::Switch { expr, cases, default, loc } => Stmt::Switch {
                expr: expr.clone(),
                cases: cases.iter().map(|c| hd_yul::Case { value: c.value.clone(), body: self.rewrite_block(&c.body, live, exit) }).collect(),
                default: default.as_ref().map(|d| self.rewrite_block(d, live, exit)),
                loc: *loc,
            },
            Stmt::For { init, cond, post, body, loc } => {
                let head = self.loop_head(cond, post, body, live);
                let p = self.block(post, head);
                let post2 = self.rewrite_block(post, head, exit);
                self.brk.push((live, p));
                let body2 = self.rewrite_block(body, p, exit);
                self.brk.pop();
                let init2 = self.rewrite_block(init, head, exit);
                Stmt::For { init: init2, cond: cond.clone(), post: post2, body: body2, loc: *loc }
            }
            other => other.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> String {
        let o = hd_yul::parse_object(&format!("object \"t\" {{ code {{ mstore(64, 128) {src} }} }}")).unwrap();
        hd_yul::print_block(&eliminate_object(&o).code)
    }

    #[test]
    fn removes_overwritten_scratch() {
        let s = run("mstore(0, 1) mstore(32, 2) sstore(0, hd.slot_hash_words(1, 2)) mstore(0, 3) mstore(32, 4) sstore(1, hd.slot_hash_words(3, 4))");
        assert!(!s.contains("mstore(0,") && !s.contains("mstore(32,"), "{s}");
    }

    #[test]
    fn byte_precise_kills() {
        // The revert path overwrites every byte of word 32 it reads before reading it.
        let s = run("mstore(32, 3) if calldataload(0) { mstore(0, 9) mstore(4, 1) mstore(36, 2) mstore(68, 3) revert(0, 100) } sstore(0, hd.slot_hash_words(1, 3))");
        assert!(!s.contains("mstore(32, 3)"), "{s}");
        // Bytes 32..36 survive mstore(36, ..) alone: still read.
        let s = run("mstore(32, 3) if calldataload(0) { mstore(36, 2) revert(0, 100) } sstore(0, 1)");
        assert!(s.contains("mstore(32, 3)"), "{s}");
    }

    #[test]
    fn keeps_read_scratch() {
        let s = run("mstore(0, 1) mstore(32, 2) sstore(0, keccak256(0, 64))");
        assert!(s.contains("mstore(0, 1)") && s.contains("mstore(32, 2)"), "{s}");
        let s = run("mstore(0, 1) mstore(4, 2) revert(0, 36)");
        assert!(s.contains("mstore(0, 1)"), "{s}");
        // A store whose word a later return reads.
        let s = run("mstore(32, 5) return(32, 32)");
        assert!(s.contains("mstore(32, 5)"), "{s}");
        // Unknown memory reader.
        let s = run("mstore(0, 1) pop(mload(calldataload(0)))");
        assert!(s.contains("mstore(0, 1)"), "{s}");
    }

    #[test]
    fn functions_and_loops() {
        // The callee reads word 0 after the call site's store.
        let s = run("function f() -> r { r := mload(0) } mstore(0, 1) sstore(0, f())");
        assert!(s.contains("mstore(0, 1)"), "{s}");
        // A store in a function whose word a caller reads after the call.
        let s = run("function g() { mstore(32, 7) } g() sstore(0, mload(32))");
        assert!(s.contains("mstore(32, 7)"), "{s}");
        // ... and one no caller reads.
        let s = run("function g() { mstore(32, 7) } g() sstore(0, 1)");
        assert!(!s.contains("mstore(32, 7)"), "{s}");
        // A loop reading word 0 at the next iteration keeps the store.
        let s = run("for { let i := 0 } lt(i, 2) { i := add(i, 1) } { sstore(i, mload(0)) mstore(0, i) }");
        assert!(s.contains("mstore(0, i)"), "{s}");
        // A store before `leave` that the caller reads.
        let s = run("function h(x) { mstore(0, x) if x { leave } mstore(0, 2) } h(1) sstore(0, mload(0))");
        assert!(s.contains("mstore(0, x)"), "{s}");
    }

    #[test]
    fn needs_free_pointer_first() {
        let o = hd_yul::parse_object("object \"t\" { code { mstore(0, 1) mstore(64, 128) } }").unwrap();
        let s = hd_yul::print_block(&eliminate_object(&o).code);
        assert!(s.contains("mstore(0, 1)"), "{s}");
    }

    #[test]
    fn call_values_with_effects_stay() {
        let s = run("mstore(0, sload(3)) stop()");
        assert!(s.contains("pop(sload(3))"), "{s}");
    }
}
