//! Storage slot hashing (M10b): a Yul -> Yul pass, separate from the lowering.
//!
//! solc places mapping values and dynamic array data at
//! `keccak256(key . slot)` and `keccak256(slot)` (+ an offset for struct
//! members and array elements). On Starknet each Keccak syscall costs about
//! 175k L2 gas of OS work, while the slot only has to be a name for a
//! storage location: nothing compares it with anything. This pass rewrites
//! such `keccak256(p, n)` calls into `hd.slot_hash(p, n)`, which the
//! runtime computes with Poseidon over the same memory bytes
//! (rt::ctx::slot_hash), when the whole contract allows it.
//!
//! # Eligibility (whole contract, conservative)
//!
//! An abstract interpretation over the Yul of the creation and runtime
//! objects (flow-sensitive inside functions, context-insensitive across
//! calls, iterated to a fixpoint) tracks, for every value, whether it may
//! be a constant, a constant plus an offset, a pointer derived from the
//! free memory pointer, a hash from a given `keccak256` call site (plus an
//! offset), or anything else. Memory is tracked for the scratch space
//! (bytes 0..64, where solc builds slot preimages) byte by byte. The pass
//! rewrites the contract only if:
//!
//! - every slot of sload/sstore/tload/tstore is a constant, a constant plus
//!   an offset, or a hash plus an offset (a slot from calldata, memory,
//!   storage, a call or another unknown source disables the pass);
//! - a hash that reaches a slot is used for nothing else: its value only
//!   flows through variables, function arguments and returns, `add` of a
//!   non-hash offset, slot positions, and whole-word `mstore` into the
//!   scratch space that only another rewritten hash reads (nested mappings,
//!   arrays in mappings). Comparisons, other arithmetic, conditions, stored
//!   values, call arguments, return data, events and memory outside the
//!   scratch space are escapes;
//! - the objects use solc's memory-safe layout (`memoryguard`), so pointers
//!   derived from the free memory pointer never address the scratch space.
//!
//! Hashes that never reach a slot (`keccak256(abi.encode(..))` returned or
//! compared) keep keccak and need no condition.
//!
//! # Why the storage behaviour is unchanged
//!
//! Let E(m) = keccak256(m) and P(m) = rt::ctx::slot_hash(m) (Poseidon in a
//! range above 2^255, see there). Under the conditions above, every slot
//! the original contract computes is c + o (c a constant) or E(m) + o, and
//! the rewritten contract computes c + o or P(m') + o at the same point,
//! where m' is m with every embedded hash word E(k) + j replaced by
//! P(k') + j. No hash value is observable, so all other values agree. The
//! map phi(c + o) = c + o, phi(E(m) + o) = P(m') + o is well defined and
//! injective on the slots a run reaches if neither E nor P collides on
//! reachable preimages and offsets stay below 2^64 (A-SLOT-OFFSET: solc's
//! layout, whose array lengths are capped at 2^64 and whose indices are
//! bounds-checked; the EVM's own mapping layout rests on it), so the
//! rewritten storage is the original storage renamed by phi. See SPEC.md 3.

use std::collections::{BTreeSet, HashMap};

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, Loc, Object, Stmt};

/// The builtin the pass introduces (lowered to `rt::ctx::slot_hash`).
pub const SLOT_HASH: &str = "hd.slot_hash";
/// `hd.slot_hash(p, 64)` with memory[p..p+64] known to be the words a, b
/// (crate::memfwd, M6): `hd.slot_hash_words(a, b)`, lowered to
/// `rt::ctx::slot_hash_words`.
pub const SLOT_HASH_WORDS: &str = "hd.slot_hash_words";
/// `hd.slot_hash(p, 32)` with memory[p..p+32] known to be the word a.
pub const SLOT_HASH_WORD: &str = "hd.slot_hash_word";

/// How a contract computes the storage slots of mappings and arrays.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// No hashed slots and no slot from outside: only constant slots
    /// (plus offsets). Shares storage safely with code of either mode.
    Neutral,
    /// solc's keccak256 slots, as on the EVM.
    Keccak,
    /// Poseidon slots (this pass).
    Poseidon,
}

impl Mode {
    /// The value recorded in the storage owner's slot-mode marker (rt::env).
    pub fn marker(self) -> u8 {
        match self {
            Mode::Neutral => 0,
            Mode::Keccak => 1,
            Mode::Poseidon => 2,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Mode::Neutral => "neutral",
            Mode::Keccak => "keccak",
            Mode::Poseidon => "poseidon",
        }
    }
}

/// Why the pass is off for a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Blocker {
    /// A slot comes from outside the contract's storage layout (true), or a
    /// slot hash is used outside storage (false).
    pub external: bool,
    pub loc: Loc,
    /// The Yul function the blocking operation is in.
    pub function: Option<String>,
    pub reason: &'static str,
}

#[derive(Debug, Clone)]
pub struct Analysis {
    pub mode: Mode,
    /// Yul spans of the `keccak256` calls to rewrite.
    pub sites: BTreeSet<(u32, u32)>,
    /// keccak256 calls whose result reaches a storage slot.
    pub slot_keccaks: usize,
    pub blocker: Option<Blocker>,
    /// A keccak256 call whose result reaches a slot (for diagnostics).
    pub site_loc: Option<Loc>,
}

/// Analyse a solc creation object (with its runtime object).
pub fn analyze(creation: &Object) -> Analysis {
    let mut objects = vec![creation];
    if let Some(rt) = creation.runtime() {
        objects.push(rt);
    }
    let mut spans: Vec<(u32, u32)> = Vec::new();
    for o in &objects {
        keccak_spans(&o.code, &mut spans);
    }
    let unique: BTreeSet<_> = spans.iter().copied().collect();
    let mut ev = Events::default();
    if unique.len() != spans.len() {
        // Spans identify call sites; without them the rewrite is unsafe.
        ev.external.push(Event { sites: Sites::new(), loc: Loc::default(), function: None, reason: "keccak256 call sites without distinct source positions" });
    }
    let ids: HashMap<(u32, u32), u32> = spans.iter().enumerate().map(|(i, s)| (*s, i as u32)).collect();
    for o in &objects {
        let mut az = Az::new(o, &ids);
        az.run();
        ev.merge(az.ev);
        if !az.memory_safe {
            ev.unsafe_memory = true;
        }
    }
    decide(ev, &spans)
}

/// The contract's mode when the pass is turned off in hyperdrive.toml.
pub fn analyze_off(creation: &Object) -> Analysis {
    let a = analyze(creation);
    let mode = if a.mode == Mode::Neutral { Mode::Neutral } else { Mode::Keccak };
    Analysis { mode, sites: BTreeSet::new(), blocker: None, ..a }
}

/// Rewrite the analysed `keccak256` calls to `hd.slot_hash`.
pub fn rewrite(creation: &Object, a: &Analysis) -> Object {
    let mut o = creation.clone();
    if a.mode == Mode::Poseidon {
        rewrite_object(&mut o, &a.sites);
    }
    o
}

fn rewrite_object(o: &mut Object, sites: &BTreeSet<(u32, u32)>) {
    rewrite_block(&mut o.code, sites);
    for c in &mut o.objects {
        rewrite_object(c, sites);
    }
}

fn rewrite_block(b: &mut Block, sites: &BTreeSet<(u32, u32)>) {
    for s in &mut b.stmts {
        match s {
            Stmt::Block(b) => rewrite_block(b, sites),
            Stmt::Function(f) => rewrite_block(&mut f.body, sites),
            Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } | Stmt::Expr(e) => rewrite_expr(e, sites),
            Stmt::Let { value: None, .. } => {}
            Stmt::If { cond, body, .. } => {
                rewrite_expr(cond, sites);
                rewrite_block(body, sites);
            }
            Stmt::Switch { expr, cases, default, .. } => {
                rewrite_expr(expr, sites);
                for c in cases {
                    rewrite_block(&mut c.body, sites);
                }
                if let Some(d) = default {
                    rewrite_block(d, sites);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                rewrite_block(init, sites);
                rewrite_expr(cond, sites);
                rewrite_block(post, sites);
                rewrite_block(body, sites);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
        }
    }
}

fn rewrite_expr(e: &mut Expr, sites: &BTreeSet<(u32, u32)>) {
    if let Expr::Call { name, args, loc } = e {
        for a in args.iter_mut() {
            rewrite_expr(a, sites);
        }
        if name.name == "keccak256" && sites.contains(&loc.yul) {
            name.name = SLOT_HASH.to_string();
        }
    }
}

fn keccak_spans(b: &Block, out: &mut Vec<(u32, u32)>) {
    fn expr(e: &Expr, out: &mut Vec<(u32, u32)>) {
        if let Expr::Call { name, args, loc } = e {
            for a in args {
                expr(a, out);
            }
            if name.name == "keccak256" {
                out.push(loc.yul);
            }
        }
    }
    for s in &b.stmts {
        match s {
            Stmt::Block(b) => keccak_spans(b, out),
            Stmt::Function(f) => keccak_spans(&f.body, out),
            Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } | Stmt::Expr(e) => expr(e, out),
            Stmt::Let { value: None, .. } => {}
            Stmt::If { cond, body, .. } => {
                expr(cond, out);
                keccak_spans(body, out);
            }
            Stmt::Switch { expr: e, cases, default, .. } => {
                expr(e, out);
                for c in cases {
                    keccak_spans(&c.body, out);
                }
                if let Some(d) = default {
                    keccak_spans(d, out);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                keccak_spans(init, out);
                expr(cond, out);
                keccak_spans(post, out);
                keccak_spans(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
        }
    }
}

// ---- abstract values ------------------------------------------------------

type Sites = BTreeSet<u32>;

/// The constant part of an abstract value.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
enum Cst {
    /// Not a constant.
    #[default]
    None,
    Known(U256),
    /// Some constant (computed from literals only).
    Any,
}

impl Cst {
    fn join(&mut self, o: &Cst) {
        *self = match (&*self, o) {
            (Cst::None, x) | (x, Cst::None) => x.clone(),
            (Cst::Known(a), Cst::Known(b)) if a == b => Cst::Known(*a),
            _ => Cst::Any,
        };
    }
}

/// The set of things a Yul value may be (the join of what each path gives).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
struct Val {
    cst: Cst,
    /// A constant plus a non-constant offset.
    based: bool,
    /// A pointer derived from the free memory pointer (`mload(0x40)`).
    fmp: bool,
    /// Anything else (calldata, storage values, call results, ...).
    other: bool,
    /// A slot hash from these keccak256 call sites, plus an offset.
    h: Sites,
}

impl Val {
    fn known(v: U256) -> Val {
        Val { cst: Cst::Known(v), ..Val::default() }
    }
    fn any_const() -> Val {
        Val { cst: Cst::Any, ..Val::default() }
    }
    fn other() -> Val {
        Val { other: true, ..Val::default() }
    }
    fn fmp() -> Val {
        Val { fmp: true, ..Val::default() }
    }
    fn is_const(&self) -> bool {
        self.cst != Cst::None && !self.based && !self.fmp && !self.other && self.h.is_empty()
    }
    fn join(&mut self, o: &Val) -> bool {
        let before = self.clone();
        self.cst.join(&o.cst);
        self.based |= o.based;
        self.fmp |= o.fmp;
        self.other |= o.other;
        self.h.extend(o.h.iter().copied());
        *self != before
    }
    /// The value as a list of atoms, for pairwise transfer functions.
    fn atoms(&self) -> Vec<Atom> {
        let mut v = Vec::new();
        if self.cst != Cst::None {
            v.push(Atom::C(self.cst.clone()));
        }
        if self.based {
            v.push(Atom::B);
        }
        if self.fmp {
            v.push(Atom::F);
        }
        if self.other {
            v.push(Atom::X);
        }
        if !self.h.is_empty() {
            v.push(Atom::H);
        }
        v
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Atom {
    C(Cst),
    B,
    F,
    X,
    H,
}

/// One byte of the scratch space.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Byte {
    /// Part of a hash word stored by `mstore(0 | 0x20, h)` from these sites.
    h: Sites,
    /// May hold something other than a hash.
    other: bool,
    /// The hash word this byte belongs to may have been partly overwritten.
    torn: bool,
}

const SCRATCH: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
struct State {
    env: HashMap<String, Val>,
    mem: Vec<Byte>,
}

fn fresh_mem() -> Vec<Byte> {
    vec![Byte { h: Sites::new(), other: true, torn: false }; SCRATCH]
}

fn join_mem(a: &mut Vec<Byte>, b: &[Byte]) -> bool {
    let mut changed = false;
    for (x, y) in a.iter_mut().zip(b) {
        let before = x.clone();
        x.h.extend(y.h.iter().copied());
        x.other |= y.other;
        x.torn |= y.torn;
        changed |= *x != before;
    }
    changed
}

fn join_state(a: &mut Option<State>, b: Option<State>) {
    let Some(b) = b else { return };
    match a {
        None => *a = Some(b),
        Some(a) => {
            for (k, v) in b.env {
                match a.env.get_mut(&k) {
                    Some(x) => {
                        x.join(&v);
                    }
                    None => {
                        a.env.insert(k, v);
                    }
                }
            }
            join_mem(&mut a.mem, &b.mem);
        }
    }
}

/// How a statement can end.
#[derive(Default)]
struct Flow {
    normal: Option<State>,
    brk: Option<State>,
    cont: Option<State>,
    leave: Option<State>,
}

impl Flow {
    fn normal(s: Option<State>) -> Flow {
        Flow { normal: s, ..Flow::default() }
    }
}

// ---- events ---------------------------------------------------------------

#[derive(Debug, Clone)]
struct Event {
    sites: Sites,
    loc: Loc,
    function: Option<String>,
    reason: &'static str,
}

#[derive(Debug, Default)]
struct Events {
    /// Hashes used outside storage.
    escapes: Vec<Event>,
    /// Hashes that reach a slot position.
    reached: Sites,
    /// (outer keccak site, hashes in its input): the inner hashes are only
    /// safe if the outer keccak is rewritten too.
    consumes: Vec<(u32, Sites, Loc, Option<String>)>,
    /// Slots that come from outside the layout.
    external: Vec<Event>,
    /// Some object lacks solc's memory-safe layout.
    unsafe_memory: bool,
    /// Location of each keccak256 site.
    site_locs: HashMap<u32, Loc>,
}

impl Events {
    fn merge(&mut self, o: Events) {
        self.escapes.extend(o.escapes);
        self.reached.extend(o.reached);
        self.consumes.extend(o.consumes);
        self.external.extend(o.external);
        self.unsafe_memory |= o.unsafe_memory;
        self.site_locs.extend(o.site_locs);
    }
}

fn decide(ev: Events, spans: &[(u32, u32)]) -> Analysis {
    // Slot material: hashes that reach a slot, and every hash in the
    // preimage of one (nested mappings, arrays in mappings). All of them
    // must be rewritten: two call sites can compute the same slot, so a
    // slot hash kept as keccak256 at one site and renamed at another would
    // split one EVM slot in two.
    let mut reached = ev.reached.clone();
    loop {
        let before = reached.len();
        for (k, inner, _, _) in &ev.consumes {
            if reached.contains(k) {
                reached.extend(inner.iter().copied());
            }
        }
        if reached.len() == before {
            break;
        }
    }
    let escaped_direct: Sites = ev.escapes.iter().flat_map(|e| e.sites.iter().copied()).collect();
    // A hash in the preimage of a keccak256 that stays keccak256 would be
    // seen through it.
    let mut induced: Vec<Event> = Vec::new();
    for (k, inner, loc, function) in &ev.consumes {
        if !reached.contains(k) || escaped_direct.contains(k) {
            induced.push(Event {
                sites: inner.clone(),
                loc: *loc,
                function: function.clone(),
                reason: "a slot hash is hashed into a value used outside storage",
            });
        }
    }
    let slot_keccaks = reached.len();
    let locs: Vec<Loc> = reached.iter().filter_map(|s| ev.site_locs.get(s).copied()).collect();
    let site_loc = locs.iter().find(|l| l.src.is_some()).or(locs.first()).copied();
    let blocker = if let Some(e) = ev.escapes.iter().chain(&induced).find(|e| e.sites.iter().any(|s| reached.contains(s))) {
        // Point at the narrower Solidity range of the escape and the hash
        // (solc attributes inlined helper code to the whole contract).
        let width = |l: &Loc| l.src.map_or(u32::MAX, |s| s.end.saturating_sub(s.start));
        let site = e.sites.iter().filter(|s| reached.contains(s)).filter_map(|s| ev.site_locs.get(s)).min_by_key(|l| width(l));
        let loc = match site {
            Some(l) if width(l) < width(&e.loc) => *l,
            _ => e.loc,
        };
        Some(Blocker { external: false, loc, function: e.function.clone(), reason: e.reason })
    } else if let Some(e) = ev.external.first() {
        Some(Blocker { external: true, loc: e.loc, function: e.function.clone(), reason: e.reason })
    } else if ev.unsafe_memory && !reached.is_empty() {
        Some(Blocker {
            external: false,
            loc: Loc::default(),
            function: None,
            reason: "inline assembly that is not memory-safe: slot hashes in memory cannot be tracked",
        })
    } else {
        None
    };
    if blocker.is_some() {
        return Analysis { mode: Mode::Keccak, sites: BTreeSet::new(), slot_keccaks, blocker, site_loc };
    }
    if reached.is_empty() {
        return Analysis { mode: Mode::Neutral, sites: BTreeSet::new(), slot_keccaks, blocker: None, site_loc };
    }
    let sites = reached.iter().map(|i| spans[*i as usize]).collect();
    Analysis { mode: Mode::Poseidon, sites, slot_keccaks, blocker: None, site_loc }
}

// ---- the abstract interpreter -------------------------------------------

/// A call context: callee, abstract arguments, scratch memory at entry.
type Key = (String, Vec<Val>, Vec<Byte>);

/// What a call in a context returns: the return values and the scratch
/// memory at return (None: it never returns).
#[derive(Clone, PartialEq)]
struct Res {
    rets: Vec<Val>,
    exit: Option<Vec<Byte>>,
}

/// Distinct contexts per function before its contexts are merged into one.
const MAX_CONTEXTS: usize = 256;

struct Az<'a> {
    object: &'a Object,
    fns: HashMap<&'a str, &'a FunctionDef>,
    /// Results by context, kept across rounds (recursive calls read the
    /// previous round's result).
    memo: HashMap<Key, Res>,
    /// Contexts analysed in this round, and those being analysed.
    done: std::collections::HashSet<Key>,
    active: std::collections::HashSet<Key>,
    /// Contexts seen per function, and the merged context of functions
    /// with too many.
    contexts: HashMap<String, usize>,
    wide: HashMap<String, (Vec<Val>, Vec<Byte>)>,
    ids: &'a HashMap<(u32, u32), u32>,
    changed: bool,
    ev: Events,
    function: Option<String>,
    memory_safe: bool,
}

impl<'a> Az<'a> {
    fn new(object: &'a Object, ids: &'a HashMap<(u32, u32), u32>) -> Az<'a> {
        let mut fns = HashMap::new();
        collect_functions(&object.code, &mut fns);
        Az {
            object,
            fns,
            memo: HashMap::new(),
            done: Default::default(),
            active: Default::default(),
            contexts: HashMap::new(),
            wide: HashMap::new(),
            ids,
            changed: false,
            ev: Events::default(),
            function: None,
            memory_safe: uses_memoryguard(&object.code),
        }
    }

    /// Iterate to a fixpoint; the events of the last round are the result.
    fn run(&mut self) {
        for _ in 0..1000 {
            self.changed = false;
            self.ev = Events::default();
            self.function = None;
            self.done.clear();
            let st = State { env: HashMap::new(), mem: fresh_mem() };
            let code = &self.object.code;
            let _ = self.block(st, code);
            if !self.changed {
                return;
            }
        }
        // No fixpoint (should not happen on a finite lattice): be safe.
        self.ev.external.push(Event { sites: Sites::new(), loc: Loc::default(), function: None, reason: "slot analysis did not converge" });
    }

    /// A call of user function `name` (context-sensitive: each distinct
    /// context is analysed on its own, up to MAX_CONTEXTS per function,
    /// then one merged context).
    fn call_user(&mut self, st: &mut State, name: &str, args: Vec<Val>) -> Option<Vec<Val>> {
        let mut key: Key = (name.to_string(), args, st.mem.clone());
        if let Some((wa, wm)) = self.wide.get_mut(name) {
            for (w, a) in wa.iter_mut().zip(&key.1) {
                w.join(a);
            }
            join_mem(wm, &key.2);
            key = (name.to_string(), wa.clone(), wm.clone());
        } else if !self.memo.contains_key(&key) {
            let n = self.contexts.entry(name.to_string()).or_insert(0);
            *n += 1;
            if *n > MAX_CONTEXTS {
                self.wide.insert(name.to_string(), (key.1.clone(), key.2.clone()));
                self.changed = true;
            }
        }
        if !self.done.contains(&key) && !self.active.contains(&key) {
            self.active.insert(key.clone());
            let res = self.body(&key);
            self.active.remove(&key);
            self.done.insert(key.clone());
            let merged = match self.memo.get(&key) {
                None => res,
                Some(old) => {
                    let mut m = old.clone();
                    for (x, y) in m.rets.iter_mut().zip(&res.rets) {
                        x.join(y);
                    }
                    match (&mut m.exit, res.exit) {
                        (Some(a), Some(b)) => {
                            join_mem(a, &b);
                        }
                        (e @ None, b) => *e = b,
                        _ => {}
                    }
                    m
                }
            };
            if self.memo.get(&key) != Some(&merged) {
                self.memo.insert(key.clone(), merged);
                self.changed = true;
            }
        }
        let r = self.memo.get(&key)?;
        st.mem = r.exit.clone()?;
        Some(r.rets.clone())
    }

    fn body(&mut self, key: &Key) -> Res {
        let f = self.fns[key.0.as_str()];
        let mut env = HashMap::new();
        for (p, v) in f.params.iter().zip(&key.1) {
            env.insert(p.name.clone(), v.clone());
        }
        for r in &f.returns {
            env.insert(r.name.clone(), Val::known(U256::ZERO));
        }
        let outer = self.function.replace(key.0.clone());
        let flow = self.block(State { env, mem: key.2.clone() }, &f.body);
        self.function = outer;
        let mut exit = flow.normal;
        join_state(&mut exit, flow.leave);
        match exit {
            None => Res { rets: vec![Val::default(); f.returns.len()], exit: None },
            Some(e) => Res {
                rets: f.returns.iter().map(|r| e.env.get(&r.name).cloned().unwrap_or_default()).collect(),
                exit: Some(e.mem),
            },
        }
    }

    fn escape(&mut self, sites: &Sites, loc: Loc, reason: &'static str) {
        if !sites.is_empty() {
            self.ev.escapes.push(Event { sites: sites.clone(), loc, function: self.function.clone(), reason });
        }
    }

    fn block(&mut self, st: State, b: &Block) -> Flow {
        let mut out = Flow::default();
        let mut cur = Some(st);
        for s in &b.stmts {
            let Some(c) = cur.take() else { break };
            let f = self.stmt(c, s);
            cur = f.normal;
            join_state(&mut out.brk, f.brk);
            join_state(&mut out.cont, f.cont);
            join_state(&mut out.leave, f.leave);
        }
        out.normal = cur;
        out
    }

    fn assign(&mut self, mut st: State, vars: &[hd_yul::Ident], value: Option<&Expr>) -> Flow {
        let vals = match value {
            None => vec![Val::known(U256::ZERO); vars.len()],
            Some(e) => match self.expr(&mut st, e) {
                Some(v) => v,
                None => return Flow::default(),
            },
        };
        for (v, x) in vars.iter().zip(vals) {
            st.env.insert(v.name.clone(), x);
        }
        Flow::normal(Some(st))
    }

    fn cond(&mut self, st: &mut State, e: &Expr) -> bool {
        match self.expr(st, e) {
            Some(v) => {
                let h = v.into_iter().next().unwrap_or_default().h;
                self.escape(&h, e.loc(), "a slot hash decides a branch");
                true
            }
            None => false,
        }
    }

    fn stmt(&mut self, st: State, s: &Stmt) -> Flow {
        match s {
            Stmt::Block(b) => self.block(st, b),
            Stmt::Function(_) => Flow::normal(Some(st)),
            Stmt::Let { vars, value, .. } => self.assign(st, vars, value.as_ref()),
            Stmt::Assign { vars, value, .. } => self.assign(st, vars, Some(value)),
            Stmt::Expr(e) => {
                let mut st = st;
                match self.expr(&mut st, e) {
                    Some(_) => Flow::normal(Some(st)),
                    None => Flow::default(),
                }
            }
            Stmt::Break(_) => Flow { brk: Some(st), ..Flow::default() },
            Stmt::Continue(_) => Flow { cont: Some(st), ..Flow::default() },
            Stmt::Leave(_) => Flow { leave: Some(st), ..Flow::default() },
            Stmt::If { cond, body, .. } => {
                let mut st = st;
                if !self.cond(&mut st, cond) {
                    return Flow::default();
                }
                let mut f = self.block(st.clone(), body);
                join_state(&mut f.normal, Some(st));
                f
            }
            Stmt::Switch { expr, cases, default, .. } => {
                let mut st = st;
                if !self.cond(&mut st, expr) {
                    return Flow::default();
                }
                let mut out = Flow::default();
                for c in cases {
                    let f = self.block(st.clone(), &c.body);
                    join_state(&mut out.normal, f.normal);
                    join_state(&mut out.brk, f.brk);
                    join_state(&mut out.cont, f.cont);
                    join_state(&mut out.leave, f.leave);
                }
                match default {
                    Some(d) => {
                        let f = self.block(st, d);
                        join_state(&mut out.normal, f.normal);
                        join_state(&mut out.brk, f.brk);
                        join_state(&mut out.cont, f.cont);
                        join_state(&mut out.leave, f.leave);
                    }
                    None => join_state(&mut out.normal, Some(st)),
                }
                out
            }
            Stmt::For { init, cond, post, body, .. } => {
                let fi = self.block(st, init);
                let mut out = Flow { leave: fi.leave, ..Flow::default() };
                let Some(mut head) = fi.normal else { return out };
                loop {
                    let mut c = head.clone();
                    let alive = self.cond(&mut c, cond);
                    let mut exit = None;
                    let mut next = None;
                    let mut leave = None;
                    if alive {
                        let fb = self.block(c.clone(), body);
                        let mut to_post = fb.normal;
                        join_state(&mut to_post, fb.cont);
                        exit = Some(c);
                        join_state(&mut exit, fb.brk);
                        leave = fb.leave;
                        if let Some(p) = to_post {
                            let fp = self.block(p, post);
                            next = fp.normal;
                        }
                    }
                    let mut joined = Some(head.clone());
                    join_state(&mut joined, next);
                    let joined = joined.unwrap();
                    if joined == head {
                        out.normal = exit;
                        join_state(&mut out.leave, leave);
                        return out;
                    }
                    head = joined;
                }
            }
        }
    }

    /// Evaluate an expression; None if it never returns (halts).
    fn expr(&mut self, st: &mut State, e: &Expr) -> Option<Vec<Val>> {
        match e {
            Expr::Lit(l) => Some(vec![Val::known(l.value)]),
            Expr::Ident(i) => Some(vec![st.env.get(&i.name).cloned().unwrap_or_else(Val::other)]),
            Expr::Call { name, args, loc } => {
                // Yul evaluates arguments right to left.
                let mut vals = vec![Val::default(); args.len()];
                for (i, a) in args.iter().enumerate().rev() {
                    let v = self.expr(st, a)?;
                    vals[i] = v.into_iter().next().unwrap_or_default();
                }
                if self.fns.contains_key(name.name.as_str()) {
                    return self.call_user(st, &name.name, vals);
                }
                self.builtin(st, &name.name, &vals, *loc)
            }
        }
    }

    // ---- memory ----

    /// Scratch bytes a pointer/length pair may address. `exact` when both
    /// are known constants.
    fn range(&self, p: &Val, n: Option<&Val>) -> (Vec<usize>, bool) {
        let unknown = p.based || p.other || p.cst == Cst::Any || !p.h.is_empty();
        if unknown {
            return ((0..SCRATCH).collect(), false);
        }
        let Cst::Known(p0) = p.cst else {
            // Only free-memory pointers: never the scratch space.
            return (Vec::new(), !p.fmp);
        };
        if p0 >= U256::from(SCRATCH) {
            return (Vec::new(), !p.fmp);
        }
        let start = p0.to::<usize>();
        match n.map(|n| (&n.cst, n.is_const())) {
            None => ((start..(start + 32).min(SCRATCH)).collect(), !p.fmp),
            Some((Cst::Known(n0), true)) => {
                let end = if *n0 >= U256::from(SCRATCH) { SCRATCH } else { (start + n0.to::<usize>()).min(SCRATCH) };
                ((start..end).collect(), !p.fmp)
            }
            _ => ((start..SCRATCH).collect(), false),
        }
    }

    /// Hash sites in the scratch bytes a read may see.
    fn read_sites(&self, st: &State, bytes: &[usize]) -> Sites {
        bytes.iter().flat_map(|&i| st.mem[i].h.iter().copied()).collect()
    }

    /// A read of memory[p..p+n] by an operation that must not see hashes.
    fn read_plain(&mut self, st: &State, p: &Val, n: Option<&Val>, loc: Loc, reason: &'static str) {
        let (bytes, _) = self.range(p, n);
        let s = self.read_sites(st, &bytes);
        self.escape(&s, loc, reason);
    }

    /// Whole hash words (aligned, untorn, all bytes alike) among `bytes`,
    /// for a read that may consume hashes: Ok(sites) or Err(sites) if some
    /// hash would be read in part.
    fn whole_words(&self, st: &State, bytes: &[usize], exact: bool) -> Result<Sites, Sites> {
        let all = self.read_sites(st, bytes);
        if all.is_empty() {
            return Ok(all);
        }
        if !exact {
            return Err(all);
        }
        for w in [0usize, 32] {
            let covered = bytes.iter().filter(|&&i| i >= w && i < w + 32).count();
            let word = &st.mem[w..w + 32];
            let has_h = word.iter().any(|b| !b.h.is_empty());
            if !has_h {
                continue;
            }
            if covered == 0 {
                continue;
            }
            if covered != 32 || word.iter().any(|b| b.torn || *b != word[0]) {
                return Err(all);
            }
        }
        Ok(all)
    }

    /// A write of a non-hash value to memory[p..p+n] (n None: 32 bytes).
    /// Exact (known pointer and length): the bytes are overwritten, and the
    /// rest of a hash word it cuts into is torn. Otherwise the write may or
    /// may not reach each byte it could address: those bytes may now hold
    /// other data, and any hash word among them is torn (a later use of it
    /// escapes).
    fn write_plain(&mut self, st: &mut State, p: &Val, n: Option<&Val>, _loc: Loc) {
        let (bytes, exact) = self.range(p, n);
        if bytes.is_empty() {
            return;
        }
        for w in [0usize, 32] {
            let covered = bytes.iter().filter(|&&i| i >= w && i < w + 32).count();
            if covered == 0 || (exact && covered == 32) {
                continue;
            }
            for i in w..w + 32 {
                if !st.mem[i].h.is_empty() {
                    st.mem[i].torn = true;
                }
            }
        }
        for i in bytes {
            if exact {
                st.mem[i] = Byte { h: Sites::new(), other: true, torn: false };
            } else {
                st.mem[i].other = true;
            }
        }
    }

    // ---- builtins ----

    fn slot(&mut self, v: &Val, loc: Loc) {
        self.ev.reached.extend(v.h.iter().copied());
        if v.other || v.fmp {
            self.ev.external.push(Event {
                sites: Sites::new(),
                loc,
                function: self.function.clone(),
                reason: "a storage slot comes from outside the contract's storage layout (calldata, memory, storage or a call)",
            });
        }
    }

    fn builtin(&mut self, st: &mut State, name: &str, a: &[Val], loc: Loc) -> Option<Vec<Val>> {
        let one = |v: Val| Some(vec![v]);
        let none = || Some(vec![]);
        match name {
            "add" => one(self.add(&a[0], &a[1], loc)),
            "sub" => one(self.sub(&a[0], &a[1], loc)),
            "memoryguard" => one(a[0].clone()),
            "pop" => none(),
            "sload" | "tload" => {
                self.slot(&a[0], loc);
                one(Val::other())
            }
            "sstore" | "tstore" => {
                self.slot(&a[0], loc);
                self.escape(&a[1].h, loc, "a slot hash is stored as a value");
                none()
            }
            "keccak256" => {
                let site = self.ids.get(&exprs_loc(loc)).copied();
                if let Some(k) = site {
                    self.ev.site_locs.insert(k, loc);
                }
                self.escape_args(a, loc);
                let (bytes, exact) = self.range(&a[0], Some(&a[1]));
                match self.whole_words(st, &bytes, exact) {
                    Ok(inner) => {
                        if let (Some(k), false) = (site, inner.is_empty()) {
                            self.ev.consumes.push((k, inner, loc, self.function.clone()));
                        }
                    }
                    Err(s) => self.escape(&s, loc, "part of a slot hash is hashed"),
                }
                match site {
                    Some(k) => one(Val { h: [k].into(), ..Val::default() }),
                    None => one(Val::other()),
                }
            }
            "mload" => {
                self.escape_args(a, loc);
                if a[0].is_const() && a[0].cst == Cst::Known(U256::from(0x40)) {
                    return one(Val::fmp());
                }
                let (bytes, exact) = self.range(&a[0], None);
                let mut v = Val::other();
                match self.whole_words(st, &bytes, exact) {
                    Ok(s) => {
                        // A whole hash word read back (nested slot pointers).
                        if !s.is_empty() {
                            v.other = bytes.iter().any(|&i| st.mem[i].other);
                            v.h = s;
                        }
                    }
                    Err(s) => self.escape(&s, loc, "part of a slot hash is read from memory"),
                }
                one(v)
            }
            "mstore" => {
                self.escape(&a[0].h, loc, "a slot hash is used as a memory pointer");
                if a[1].h.is_empty() {
                    self.write_plain(st, &a[0], None, loc);
                    return none();
                }
                let at = match a[0].cst {
                    Cst::Known(p) if a[0].is_const() && (p == U256::ZERO || p == U256::from(32)) => Some(p.to::<usize>()),
                    _ => None,
                };
                match at {
                    Some(w) => {
                        // A whole aligned word in the scratch space.
                        let other = a[1].other || a[1].fmp || a[1].based || a[1].cst != Cst::None;
                        for i in w..w + 32 {
                            st.mem[i] = Byte { h: a[1].h.clone(), other, torn: false };
                        }
                        // Bytes of the other word are untouched.
                    }
                    None => {
                        self.escape(&a[1].h, loc, "a slot hash is written to memory outside the scratch space");
                        self.write_plain(st, &a[0], None, loc);
                    }
                }
                none()
            }
            "mstore8" => {
                self.escape_args(a, loc);
                self.write_plain(st, &a[0], Some(&Val::known(U256::from(1))), loc);
                none()
            }
            "return" | "revert" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[0], Some(&a[1]), loc, "a slot hash reaches return or revert data");
                None
            }
            "stop" | "invalid" | "selfdestruct" => {
                self.escape_args(a, loc);
                None
            }
            "log0" | "log1" | "log2" | "log3" | "log4" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[0], Some(&a[1]), loc, "a slot hash reaches event data");
                none()
            }
            "call" | "callcode" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[3], Some(&a[4]), loc, "a slot hash reaches call data");
                self.write_plain(st, &a[5], Some(&a[6]), loc);
                one(Val::other())
            }
            "staticcall" | "delegatecall" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[2], Some(&a[3]), loc, "a slot hash reaches call data");
                self.write_plain(st, &a[4], Some(&a[5]), loc);
                one(Val::other())
            }
            "create" | "create2" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[1], Some(&a[2]), loc, "a slot hash reaches init code");
                one(Val::other())
            }
            "mcopy" => {
                self.escape_args(a, loc);
                self.read_plain(st, &a[1], Some(&a[2]), loc, "a slot hash is copied in memory");
                self.write_plain(st, &a[0], Some(&a[2]), loc);
                none()
            }
            "calldatacopy" | "codecopy" | "returndatacopy" | "datacopy" => {
                self.escape_args(a, loc);
                self.write_plain(st, &a[0], Some(&a[2]), loc);
                none()
            }
            "extcodecopy" => {
                self.escape_args(a, loc);
                self.write_plain(st, &a[1], Some(&a[3]), loc);
                none()
            }
            // Names, not values.
            "datasize" | "dataoffset" | "linkersymbol" | "loadimmutable" => {
                if name == "datasize" || name == "dataoffset" {
                    one(Val::any_const())
                } else {
                    one(Val::other())
                }
            }
            "setimmutable" => {
                self.escape_args(a, loc);
                none()
            }
            _ => {
                self.escape_args(a, loc);
                let rets = hd_yul::builtins::arity(name).map(|(_, r)| r).unwrap_or(1);
                if rets == 0 {
                    return none();
                }
                // Pure functions of constants are constants.
                if PURE.contains(&name) && a.iter().all(Val::is_const) {
                    return one(fold(name, a).map(Val::known).unwrap_or_else(Val::any_const));
                }
                one(Val::other())
            }
        }
    }

    fn escape_args(&mut self, a: &[Val], loc: Loc) {
        let s: Sites = a.iter().flat_map(|v| v.h.iter().copied()).collect();
        self.escape(&s, loc, "a slot hash is used in an operation other than a storage slot");
    }

    fn add(&mut self, x: &Val, y: &Val, loc: Loc) -> Val {
        let mut out = Val::default();
        for p in x.atoms() {
            for q in y.atoms() {
                let r = match (&p, &q) {
                    (Atom::C(a), Atom::C(b)) => match (a, b) {
                        (Cst::Known(a), Cst::Known(b)) => Val::known(a.wrapping_add(*b)),
                        _ => Val::any_const(),
                    },
                    (Atom::H, Atom::H) | (Atom::H, Atom::F) | (Atom::F, Atom::H) => {
                        let s: Sites = x.h.union(&y.h).copied().collect();
                        self.escape(&s, loc, "a slot hash is used in an operation other than a storage slot");
                        Val::other()
                    }
                    (Atom::H, _) => Val { h: x.h.clone(), ..Val::default() },
                    (_, Atom::H) => Val { h: y.h.clone(), ..Val::default() },
                    (Atom::F, Atom::F) => Val::other(),
                    (Atom::F, _) | (_, Atom::F) => Val::fmp(),
                    (Atom::X, Atom::X) => Val::other(),
                    _ => Val { based: true, ..Val::default() },
                };
                out.join(&r);
            }
        }
        out
    }

    fn sub(&mut self, x: &Val, y: &Val, loc: Loc) -> Val {
        let s: Sites = x.h.union(&y.h).copied().collect();
        self.escape(&s, loc, "a slot hash is used in an operation other than a storage slot");
        let mut out = Val::default();
        for p in x.atoms() {
            for q in y.atoms() {
                let r = match (&p, &q) {
                    (Atom::C(Cst::Known(a)), Atom::C(Cst::Known(b))) => Val::known(a.wrapping_sub(*b)),
                    (Atom::C(_), Atom::C(_)) => Val::any_const(),
                    (Atom::F, Atom::F) => Val::other(),
                    (Atom::F, Atom::H) | (_, Atom::H) | (Atom::H, _) => Val::other(),
                    (Atom::F, _) => Val::fmp(),
                    _ => Val::other(),
                };
                out.join(&r);
            }
        }
        out
    }
}

/// The span key of a call (its Yul byte range).
fn exprs_loc(loc: Loc) -> (u32, u32) {
    loc.yul
}

const PURE: &[&str] = &[
    "add", "sub", "mul", "div", "sdiv", "mod", "smod", "exp", "not", "lt", "gt", "slt", "sgt", "eq", "iszero", "and", "or",
    "xor", "byte", "shl", "shr", "sar", "addmod", "mulmod", "signextend", "clz",
];

fn fold(name: &str, a: &[Val]) -> Option<U256> {
    let k = |i: usize| match a.get(i).map(|v| &v.cst) {
        Some(Cst::Known(x)) => Some(*x),
        _ => None,
    };
    let b = |c: bool| if c { U256::from(1) } else { U256::ZERO };
    Some(match name {
        "mul" => k(0)?.wrapping_mul(k(1)?),
        "and" => k(0)? & k(1)?,
        "or" => k(0)? | k(1)?,
        "xor" => k(0)? ^ k(1)?,
        "not" => !k(0)?,
        "iszero" => b(k(0)?.is_zero()),
        "eq" => b(k(0)? == k(1)?),
        "lt" => b(k(0)? < k(1)?),
        "gt" => b(k(0)? > k(1)?),
        "shl" => {
            let s = k(0)?;
            if s >= U256::from(256) { U256::ZERO } else { k(1)? << s.to::<usize>() }
        }
        "shr" => {
            let s = k(0)?;
            if s >= U256::from(256) { U256::ZERO } else { k(1)? >> s.to::<usize>() }
        }
        "div" => {
            let d = k(1)?;
            if d.is_zero() { U256::ZERO } else { k(0)? / d }
        }
        _ => return None,
    })
}

fn collect_functions<'a>(b: &'a Block, out: &mut HashMap<&'a str, &'a FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.insert(f.name.name.as_str(), f);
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

/// solc emits `mstore(64, memoryguard(..))` only when all of the object's
/// code (inline assembly included) is memory-safe.
fn uses_memoryguard(b: &Block) -> bool {
    fn expr(e: &Expr) -> bool {
        match e {
            Expr::Call { name, args, .. } => name.name == "memoryguard" || args.iter().any(expr),
            _ => false,
        }
    }
    b.stmts.iter().any(|s| match s {
        Stmt::Expr(e) => expr(e),
        Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } => expr(e),
        Stmt::Block(b) => uses_memoryguard(b),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obj(creation: &str, runtime: &str) -> Object {
        let text = format!(
            "object \"C\" {{ code {{ mstore(64, memoryguard(0x80)) {creation} }} object \"C_deployed\" {{ code {{ mstore(64, memoryguard(0x80)) {runtime} }} }} }}"
        );
        hd_yul::parse_object(&text).unwrap()
    }

    fn mode(runtime: &str) -> Analysis {
        analyze(&obj("", runtime))
    }

    #[test]
    fn mapping_read_and_write() {
        let a = mode("mstore(0, caller()) mstore(32, 1) let s := keccak256(0, 64) sstore(s, add(sload(s), 1)) return(0, 0)");
        assert_eq!(a.mode, Mode::Poseidon);
        assert_eq!(a.sites.len(), 1);
    }

    #[test]
    fn nested_mapping_and_struct_offsets() {
        let a = mode(
            "function idx(slot, key) -> d { mstore(0, key) mstore(0x20, slot) d := keccak256(0, 0x40) }
             let inner := idx(idx(3, caller()), calldataload(4))
             sstore(add(inner, 2), 7)
             mstore(0, shl(224, 0x4e487b71)) mstore(4, 0x11) revert(0, 0x24)",
        );
        assert_eq!(a.mode, Mode::Poseidon, "{a:?}");
    }

    #[test]
    fn dynamic_array_in_mapping() {
        let a = mode(
            "mstore(0, caller()) mstore(32, 5) let arr := keccak256(0, 64)
             let len := sload(arr)
             mstore(0, arr) let data := keccak256(0, 32)
             sstore(add(data, len), 1) sstore(arr, add(len, 1))
             let p := mload(64) mstore(p, len) return(p, 32)",
        );
        assert_eq!(a.mode, Mode::Poseidon, "{a:?}");
    }

    #[test]
    fn returned_hash_escapes() {
        let a = mode("mstore(0, caller()) mstore(32, 1) let s := keccak256(0, 64) sstore(s, 1) let p := mload(64) mstore(p, s) return(p, 32)");
        assert_eq!(a.mode, Mode::Keccak);
        assert!(!a.blocker.unwrap().external);
    }

    #[test]
    fn compared_hash_escapes() {
        let a = mode("mstore(0, caller()) let s := keccak256(0, 32) if eq(s, 5) { sstore(s, 1) }");
        assert_eq!(a.mode, Mode::Keccak);
    }

    #[test]
    fn stale_scratch_hash_returned() {
        // The inner slot hash stays in scratch word 0x20 and is returned.
        let a = mode(
            "mstore(0, 1) mstore(0x20, 2) let i := keccak256(0, 64) sstore(i, 5)
             mstore(0, 3) mstore(0x20, i) let o := keccak256(0, 64) sstore(o, 1)
             return(0, 64)",
        );
        assert_eq!(a.mode, Mode::Keccak);
    }

    #[test]
    fn inner_hashes_are_rewritten_with_their_outer_hash() {
        // `b` only feeds a nested slot, but computes the same slot as `a`:
        // both must be renamed, or allowance[x][y] would split in two.
        let a = mode(
            "mstore(0, caller()) mstore(32, 2) let a := keccak256(0, 64) sstore(a, 1)
             mstore(0, caller()) mstore(32, 2) let b := keccak256(0, 64)
             mstore(0, 7) mstore(32, b) sstore(keccak256(0, 64), 1)",
        );
        assert_eq!(a.mode, Mode::Poseidon);
        assert_eq!(a.sites.len(), 3);
        // An inner hash of a nested slot that is also returned.
        let b = mode(
            "mstore(0, 1) mstore(0x20, 2) let i := keccak256(0, 64)
             mstore(0, 3) mstore(0x20, i) sstore(keccak256(0, 64), 1)
             return(0, 64)",
        );
        assert_eq!(b.mode, Mode::Keccak);
    }

    #[test]
    fn data_hash_is_left_alone() {
        let a = mode(
            "mstore(0, caller()) mstore(32, 1) sstore(keccak256(0, 64), 1)
             let p := mload(64) mstore(p, calldataload(4)) let d := keccak256(p, 32) mstore(p, d) return(p, 32)",
        );
        assert_eq!(a.mode, Mode::Poseidon);
        assert_eq!(a.sites.len(), 1);
    }

    #[test]
    fn hash_of_slot_hash_that_escapes() {
        let a = mode(
            "mstore(0, 1) mstore(0x20, 2) let i := keccak256(0, 64) sstore(i, 1)
             mstore(0, 3) mstore(0x20, i) let o := keccak256(0, 64)
             let p := mload(64) mstore(p, o) return(p, 32)",
        );
        assert_eq!(a.mode, Mode::Keccak);
    }

    #[test]
    fn raw_slot_from_calldata() {
        let a = mode("mstore(0, caller()) sstore(keccak256(0, 32), 1) let v := sload(calldataload(4)) mstore(0, v) return(0, 32)");
        assert_eq!(a.mode, Mode::Keccak);
        assert!(a.blocker.unwrap().external);
    }

    #[test]
    fn constant_slots_are_neutral() {
        let a = mode("sstore(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc, caller()) sstore(add(3, calldataload(4)), 1)");
        assert_eq!(a.mode, Mode::Neutral);
        let b = mode("let v := sload(calldataload(4)) mstore(0, v) return(0, 32)");
        assert_eq!(b.mode, Mode::Keccak);
    }

    #[test]
    fn rewrite_renames_only_slot_hashes() {
        let o = obj("", "mstore(0, caller()) sstore(keccak256(0, 32), 1) let p := mload(64) mstore(p, keccak256(p, 32)) return(p, 32)");
        let a = analyze(&o);
        let r = rewrite(&o, &a);
        let text = hd_yul::print_object(&r);
        assert_eq!(text.matches(SLOT_HASH).count(), 1, "{text}");
        assert_eq!(text.matches("keccak256").count(), 1, "{text}");
    }
}
