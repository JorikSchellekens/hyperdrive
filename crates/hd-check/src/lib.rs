//! Environment classification: find every place a contract depends on the
//! EVM environment and say how hyperdrive treats it.

pub mod codes;
pub mod config;

use std::collections::{HashMap, HashSet};

use alloy_primitives::U256;
use hd_yul::{Block, Expr, FunctionDef, Loc, Object, SrcRange, Stmt};

pub use codes::{Code, Tier};
pub use config::Config;

/// Which object the code belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Phase {
    /// Constructor (creation object).
    Creation,
    /// Deployed code.
    Runtime,
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub code: Code,
    pub loc: Loc,
    pub phase: Phase,
    /// Yul function the finding is in, for findings without a Solidity range.
    pub function: Option<String>,
    /// Set when the profile acknowledges a divergent finding.
    pub acknowledged: Option<String>,
    /// For hardcoded addresses: the literal, and the link that resolves it.
    pub literal: Option<U256>,
    pub link: Option<String>,
    /// What exactly happens at the location, when the code's title is generic.
    pub detail: Option<String>,
}

impl Finding {
    pub fn src(&self) -> Option<SrcRange> {
        self.loc.src
    }
}

#[derive(Debug, Default)]
pub struct Report {
    pub findings: Vec<Finding>,
    /// The storage slot hashing pass's verdict (hd_lower::slots).
    pub slots: Option<hd_lower::slots::Analysis>,
    /// Number of builtin operations translated with no assumptions.
    pub exact_ops: usize,
}

impl Report {
    pub fn count(&self, tier: Tier) -> usize {
        self.findings.iter().filter(|f| f.code.tier == tier).count()
    }

    /// Findings that stop a build: blocked ones, and unacknowledged divergent ones.
    pub fn blocking(&self) -> impl Iterator<Item = &Finding> {
        self.findings
            .iter()
            .filter(|f| f.code.tier == Tier::Blocked || (f.code.tier == Tier::Divergent && f.acknowledged.is_none()))
    }

    pub fn is_clean(&self) -> bool {
        self.blocking().next().is_none()
    }
}

/// Precompiles rt::precompile implements with the EVM's results.
const SUPPORTED_PRECOMPILES: &[u64] = &[1, 2, 3, 4, 5, 6, 7, 8, 9, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x100];

/// A literal precompile address (0x01..=0x11 or 0x100), restricted to `only` if non-empty.
fn is_precompile(e: Option<&Expr>, only: &[u64]) -> bool {
    match e {
        Some(Expr::Lit(l)) if (l.value >= U256::from(1) && l.value <= U256::from(0x11)) || l.value == U256::from(0x100) => {
            only.is_empty() || only.iter().any(|p| l.value == U256::from(*p))
        }
        _ => false,
    }
}

/// A string literal naming a nested creation object (not `..._deployed`).
fn child_object(e: Option<&Expr>) -> bool {
    matches!(e, Some(Expr::Lit(l)) if l.text.starts_with('"') && !l.text.trim_matches('"').ends_with("_deployed"))
}

/// Classify a solc Yul object (creation object with nested runtime object).
pub fn check(object: &Object, config: &Config) -> Report {
    let mut cx = Cx::default();
    cx.object(object, Phase::Creation);
    if let Some(rt) = object.runtime() {
        cx.object(rt, Phase::Runtime);
    }

    // Address mode notes (hyperdrive.toml `[addresses]`).
    if !config.addresses.ethereum_accounts && cx.reads_sender {
        for (loc, phase, function) in std::mem::take(&mut cx.ecrecovers) {
            cx.phase = Some(phase);
            cx.function = function;
            cx.report(codes::CLAIMS_OFF, loc);
        }
    }
    if config.addresses.starknet_aliases() {
        for (loc, phase, function) in std::mem::take(&mut cx.predictions) {
            cx.phase = Some(phase);
            cx.function = function;
            cx.report(codes::CREATE_PREDICTION, loc);
        }
    }

    // The same Solidity construct often appears in both objects: report once.
    let mut seen = HashSet::new();
    let mut findings: Vec<Finding> = cx
        .findings
        .into_iter()
        .filter(|f| {
            let key = (f.code.code, f.loc.src.map(|s| (s.source, s.start, s.end)), f.loc.src.is_none().then_some(f.loc.yul));
            seen.insert(key)
        })
        .collect();
    for f in &mut findings {
        // A create of stored creation code needs the codes named
        // (rt::create::stored_of); without them it is raw init code.
        if f.code.code == codes::STORED_CREATE.code && config.create.stored.is_empty() {
            f.code = codes::RAW_CREATE;
        }
        if let Some(v) = f.literal {
            match config.link_for(v) {
                Some((name, _)) => f.link = Some(name.to_string()),
                None => f.code = codes::UNLINKED,
            }
        }
        if f.code.tier == Tier::Divergent {
            f.acknowledged = config.acknowledge.get(f.code.code).cloned();
        }
    }
    let slots = match config.storage.slots {
        config::SlotsSetting::Auto => hd_lower::slots::analyze(object),
        config::SlotsSetting::Keccak => hd_lower::slots::analyze_off(object),
    };
    if let Some(f) = slot_finding(&slots) {
        findings.push(f);
    }
    findings.sort_by_key(|f| (std::cmp::Reverse(f.code.tier), f.loc.src.map(|s| (s.source, s.start)), f.loc.yul.0));
    Report { findings, slots: Some(slots), exact_ops: cx.exact_ops }
}

/// HD0123 when the slot hashing pass applies, HD0124/HD0125 at the
/// operation that keeps it off.
fn slot_finding(a: &hd_lower::slots::Analysis) -> Option<Finding> {
    let (code, loc, function, detail) = match (&a.blocker, a.mode) {
        (Some(b), _) => (
            if b.external { codes::SLOT_HASH_EXTERNAL } else { codes::SLOT_HASH_ESCAPE },
            b.loc,
            b.function.clone(),
            Some(b.reason.to_string()),
        ),
        (None, hd_lower::slots::Mode::Poseidon) => (
            codes::SLOT_HASH,
            a.site_loc.unwrap_or_default(),
            None,
            Some(format!("{} keccak256 slot computation(s) use Poseidon", a.sites.len())),
        ),
        _ => return None,
    };
    let phase = Phase::Runtime;
    Some(Finding { code, loc, phase, function, acknowledged: None, literal: None, link: None, detail })
}

#[derive(Default)]
struct Cx {
    findings: Vec<Finding>,
    exact_ops: usize,
    phase: Option<Phase>,
    function: Option<String>,
    /// Yul functions of the current object whose every path reverts.
    reverting: HashSet<String>,
    /// Per function (None: outside any), the variables that are always 0:
    /// every declaration is `let x := 0` and none is assigned.
    zero_vars: HashMap<Option<String>, HashSet<String>>,
    /// The contract reads msg.sender or tx.origin.
    reads_sender: bool,
    /// ecrecover calls (precompile 0x01).
    ecrecovers: Vec<(Loc, Phase, Option<String>)>,
    /// Literal prefix bytes of an EVM CREATE or CREATE2 address preimage.
    predictions: Vec<(Loc, Phase, Option<String>)>,
    /// The current object has nested creation objects (`new Child`).
    has_children: bool,
    /// `mstore(offset, value)` with literal operands seen so far in the
    /// current function: where raw init code for `create` comes from.
    mem_lits: Vec<(U256, U256)>,
    /// The current object has a literal holding the bytes of an EIP-1167
    /// proxy runtime (`CLONE_TAILS`): its raw creates may be clones.
    clone_lits: bool,
    /// The current object has CodeDeployer's 32-byte init code as a
    /// literal (`CODE_DEPLOYER_INIT`): its raw creates may make code-data
    /// contracts (HD0176).
    code_lits: bool,
    /// The current object reads contract code (`extcodecopy`): its raw
    /// creates may receive stored creation code (HD0177).
    reads_code: bool,
}

impl Cx {
    fn object(&mut self, o: &Object, phase: Phase) {
        // What the lowering sees: offsets of child objects bound to
        // variables are put back at their uses (hd-lower dataprop.rs), so
        // a `datacopy` is a child creation here exactly when the lowering
        // emits rt::create::prepare for it.
        let o = &hd_lower::dataprop::propagate_object(o);
        self.phase = Some(phase);
        self.has_children = o.objects.iter().any(|c| hd_lower::lower::child_name(&c.name).is_some());
        let mut fns = HashMap::new();
        collect_functions(&o.code, &mut fns);
        self.reverting = reverting_functions(&fns);
        self.function = None;
        self.mem_lits.clear();
        self.clone_lits = block_has_clone_lit(&o.code);
        self.code_lits = block_any_expr(&o.code, &|e| matches!(e, Expr::Lit(l) if l.value == CODE_DEPLOYER_INIT));
        self.reads_code = block_any_expr(&o.code, &|e| matches!(e, Expr::Call { name, .. } if name.name == "extcodecopy"));
        self.zero_vars = zero_vars(&o.code);
        self.block(&o.code);
    }

    fn report(&mut self, code: Code, loc: Loc) {
        self.findings.push(Finding {
            code,
            loc,
            phase: self.phase.unwrap(),
            function: self.function.clone(),
            acknowledged: None,
            literal: None,
            link: None,
            detail: None,
        });
    }

    fn block(&mut self, b: &Block) {
        for (i, s) in b.stmts.iter().enumerate() {
            self.stmt(s, &b.stmts[i + 1..]);
        }
    }

    fn stmt(&mut self, s: &Stmt, rest: &[Stmt]) {
        match s {
            Stmt::Block(b) => self.block(b),
            Stmt::Function(f) => {
                let outer = self.function.replace(f.name.name.clone());
                let lits = std::mem::take(&mut self.mem_lits);
                self.block(&f.body);
                self.mem_lits = lits;
                self.function = outer;
            }
            Stmt::Let { vars, value: Some(e), .. } | Stmt::Assign { vars, value: e, .. } => {
                // `let ok := call(...)` followed by `if iszero(ok) { <reverts> }`.
                let forwarded = vars.len() == 1 && rest.iter().any(|s| self.is_revert_guard(s, &vars[0].name));
                self.expr(e, Ctx { result_forwarded: forwarded, ..Ctx::default() });
            }
            Stmt::Let { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
            Stmt::If { cond, body, .. } => {
                let reverts = self.always_reverts(body);
                // `if iszero(call(...)) { revert }` and `if callvalue() { revert }`.
                let ctx = match cond {
                    Expr::Call { name, args, .. } if name.name == "iszero" && args.len() == 1 => {
                        self.op_exact();
                        let call_guard = reverts && is_call_guard(&args[0], rest);
                        self.expr(&args[0], Ctx { result_forwarded: reverts, call_guard, ..Ctx::default() });
                        self.block(body);
                        return;
                    }
                    _ => Ctx { nonpayable_guard: reverts, ..Ctx::default() },
                };
                self.expr(cond, ctx);
                self.block(body);
            }
            Stmt::Switch { expr, cases, default, .. } => {
                self.expr(expr, Ctx::default());
                for c in cases {
                    self.block(&c.body);
                }
                if let Some(d) = default {
                    self.block(d);
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                self.block(init);
                self.expr(cond, Ctx::default());
                self.block(body);
                self.block(post);
            }
            Stmt::Expr(e) => {
                if let Expr::Call { name, args, .. } = e
                    && name.name == "mstore"
                    && let [Expr::Lit(a), Expr::Lit(v)] = args.as_slice()
                {
                    self.mem_lits.push((a.value, v.value));
                }
                self.expr(e, Ctx::default())
            }
        }
    }

    fn op_exact(&mut self) {
        self.exact_ops += 1;
    }

    fn expr(&mut self, e: &Expr, ctx: Ctx) {
        let Expr::Call { name, args, loc } = e else { return };
        let n = name.name.as_str();
        let loc = *loc;
        let runtime = self.phase == Some(Phase::Runtime);

        // Arguments first, with the contexts some builtins give them.
        // A CREATE/CREATE2 preimage's first byte: `bytes1(0xff)` is
        // `shl(248, 255)` in optimized Yul, a call to
        // `convert_t_rational_255_by_1_to_t_bytes1` in unoptimized Yul, or a
        // left-aligned literal (not a cleanup mask under `and`).
        let lit = |e: Option<&Expr>| match e {
            Some(Expr::Lit(l)) => Some(l.value),
            _ => None,
        };
        let prefix_byte = |v: U256| v <= U256::from(0xff) && is_prediction_prefix(v << 248usize);
        let predicts = !ctx.mask_arg && match n {
            "shl" => lit(args.first()) == Some(U256::from(248)) && lit(args.get(1)).is_some_and(prefix_byte),
            "mstore8" => lit(args.get(1)) == Some(U256::from(0xff)),
            "and" => false,
            _ => {
                n.strip_prefix("convert_t_rational_")
                    .and_then(|r| r.strip_suffix("_by_1_to_t_bytes1"))
                    .and_then(|v| v.parse::<u64>().ok())
                    .is_some_and(|v| prefix_byte(U256::from(v)))
                    || args.iter().any(|a| matches!(a, Expr::Lit(l) if is_prediction_prefix(l.value)))
            }
        };
        if predicts {
            self.predictions.push((loc, self.phase.unwrap(), self.function.clone()));
        }
        // A call's memory regions (offset, size): an offset whose size is
        // 0 (the literal, or a variable that is always 0, as the optimizer
        // leaves it) is never read or written, whatever its value (Solady
        // passes `codesize()` there).
        let regions: &[(usize, usize)] = match n {
            "call" | "callcode" => &[(3, 4), (5, 6)],
            "staticcall" | "delegatecall" => &[(2, 3), (4, 5)],
            _ => &[],
        };
        let zeros = self.zero_vars.get(&self.function);
        let is_zero = |e: Option<&Expr>| match e {
            Some(Expr::Lit(l)) => l.value == U256::ZERO,
            Some(Expr::Ident(id)) => zeros.is_some_and(|z| z.contains(&id.name)),
            _ => false,
        };
        let zero_len: Vec<bool> =
            (0..args.len()).map(|i| regions.iter().any(|&(o, z)| o == i && is_zero(args.get(z)))).collect();
        let zero_len = |i: usize| zero_len[i];
        for (i, a) in args.iter().enumerate() {
            let sub = Ctx {
                gas_arg: i == 0 && matches!(n, "call" | "staticcall" | "delegatecall" | "callcode"),
                mask_arg: n == "and",
                zero_len_offset: zero_len(i),
                ..Ctx::default()
            };
            self.expr(a, sub);
        }

        if !hd_yul::builtins::is_builtin(n) {
            return; // user function, analysed at its definition
        }
        use codes::*;
        match n {
            "caller" => {
                self.reads_sender = true;
                self.report(CALLER, loc)
            }
            "address" => self.report(SELF_ADDRESS, loc),
            "origin" => {
                self.reads_sender = true;
                self.report(ORIGIN, loc)
            }
            "callvalue" if ctx.nonpayable_guard => self.op_exact(),
            "callvalue" => self.report(VALUE, loc),
            "balance" | "selfbalance" => self.report(BALANCE, loc),
            "sload" | "sstore" => self.op_exact(),
            "tload" | "tstore" => self.report(TRANSIENT, loc),
            "setimmutable" | "loadimmutable" => self.op_exact(),
            "log0" | "log1" | "log2" | "log3" | "log4" => self.report(LOG, loc),
            "extcodesize" => {
                // solc's check before a high-level call keeps its meaning
                // even on msg.sender: an account reads as code-less, as an
                // EOA does, and the call is not made (HD0140).
                if !ctx.call_guard && args.first().is_some_and(mentions_user_address) {
                    self.report(EOA_CHECK, loc)
                } else {
                    self.report(EXTCODESIZE, loc)
                }
                self.literal_target(args.first());
            }
            "extcodehash" => self.report(EXTCODEHASH, loc),
            "extcodecopy" => self.report(EXTCODECOPY, loc),
            "gas" if ctx.gas_arg => self.op_exact(),
            "gas" => self.report(GAS, loc),
            "timestamp" | "number" => self.report(BLOCK_TIME, loc),
            "chainid" => self.report(CHAINID, loc),
            "blockhash" => self.report(BLOCKHASH, loc),
            "coinbase" | "gaslimit" | "basefee" | "gasprice" | "blobbasefee" | "blobhash" => self.report(BLOCK_MISC, loc),
            "prevrandao" | "difficulty" => self.report(RANDOMNESS, loc),
            "call" | "staticcall" if is_precompile(args.get(1), SUPPORTED_PRECOMPILES) => {
                if is_precompile(args.get(1), &[1]) {
                    self.ecrecovers.push((loc, self.phase.unwrap(), self.function.clone()));
                }
                self.op_exact()
            }
            "call" | "staticcall" => {
                self.report(CALL, loc);
                if n == "call" && !matches!(args.get(2), Some(Expr::Lit(l)) if l.value == U256::ZERO) {
                    self.report(VALUE_RECIPIENT, loc);
                }
                if !ctx.result_forwarded {
                    self.report(CALL_FAILURE, loc);
                }
                self.literal_target(args.get(1));
            }
            "delegatecall" => self.report(DELEGATECALL, loc),
            "callcode" => self.report(CALLCODE, loc),
            // Without nested creation objects, no `new Child` prepared the
            // init code: it is raw EVM code, which only the known payloads
            // of rt::create::known_init can be (HD0174); else HD0173.
            "create" | "create2" if !self.has_children => {
                if self.known_init(args.get(1), args.get(2)) {
                    self.report(KNOWN_INIT_CODE, loc)
                } else if self.clone_lits {
                    self.report(CLONE_CREATE, loc)
                } else if self.code_lits {
                    self.report(CODE_DATA_CREATE, loc)
                } else if self.reads_code {
                    // HD0173 unless hyperdrive.toml names stored codes (`check`).
                    self.report(STORED_CREATE, loc)
                } else {
                    self.report(RAW_CREATE, loc)
                }
            }
            "create" => self.report(CREATE, loc),
            "create2" => self.report(CREATE2, loc),
            "selfdestruct" => {
                self.report(SELFDESTRUCT, loc);
                self.report(VALUE_RECIPIENT, loc);
            }
            "linkersymbol" => self.report(LIBRARY, loc),
            // `new Child(...)`: the size and offset of a nested creation
            // object, and copying it, only prepare the `create` (HD0163).
            "datasize" | "dataoffset" if child_object(args.first()) => self.op_exact(),
            "datacopy" if matches!(args.get(1), Some(Expr::Call { name, args: a, .. }) if name.name == "dataoffset" && child_object(a.first())) => {
                self.op_exact()
            }
            // Any other datacopy lowers to a codecopy: in a constructor, or
            // beside `new Child`, that is a child creation the lowering
            // cannot resolve (HD0165).
            "datacopy" if !runtime || self.has_children => self.report(CREATE_UNRESOLVED, loc),
            "codesize" if ctx.zero_len_offset => self.op_exact(),
            "codesize" | "codecopy" | "datasize" | "dataoffset" | "datacopy" if runtime => self.report(CODE_INTROSPECTION, loc),
            _ if n.starts_with("verbatim") => self.report(VERBATIM, loc),
            _ => self.op_exact(),
        }
    }

    /// `create(v, p, n)` with literal p and n whose bytes memory[p..p+n]
    /// were written by an earlier literal `mstore` of this function and are
    /// a payload of [`KNOWN_INIT_CODES`].
    fn known_init(&self, p: Option<&Expr>, n: Option<&Expr>) -> bool {
        let (Some(Expr::Lit(p)), Some(Expr::Lit(n))) = (p, n) else { return false };
        let (Ok(p), Ok(n)) = (usize::try_from(p.value), usize::try_from(n.value)) else { return false };
        // The last literal mstore covering [p, p + n).
        let Some((a, v)) = self.mem_lits.iter().rev().find_map(|(a, v)| {
            let a = usize::try_from(*a).ok()?;
            (a <= p && p.checked_add(n)? <= a + 32).then_some((a, *v))
        }) else {
            return false;
        };
        let word = v.to_be_bytes::<32>();
        let code = &word[p - a..p - a + n];
        KNOWN_INIT_CODES.iter().any(|k| *k == code)
    }

    /// A literal that looks like an address used as a call target.
    fn literal_target(&mut self, arg: Option<&Expr>) {
        if let Some(Expr::Lit(l)) = arg {
            if is_precompile(arg, &[]) && !is_precompile(arg, SUPPORTED_PRECOMPILES) {
                self.report(codes::PRECOMPILE, l.loc);
            }
            if l.value >= U256::from(1u64 << 16) && l.value < (U256::from(1) << 160) {
                self.report(codes::LINK_LITERAL, l.loc);
                self.findings.last_mut().unwrap().literal = Some(l.value);
            }
        }
    }

    /// `if iszero(var) { <always reverts> }`
    fn is_revert_guard(&self, s: &Stmt, var: &str) -> bool {
        match s {
            Stmt::If { cond: Expr::Call { name, args, .. }, body, .. } if name.name == "iszero" => {
                matches!(args.as_slice(), [Expr::Ident(i)] if i.name == var) && self.always_reverts(body)
            }
            _ => false,
        }
    }

    fn always_reverts(&self, b: &Block) -> bool {
        block_reverts(b, &self.reverting)
    }
}

/// Raw EVM init codes that `create` deploys as a shared class
/// (rt::create::known_init; HD0174). Seaport 1.6's TLOAD probe:
/// PUSH1 2 PUSH1 30 PUSH2 0x3d5c RETURNDATASIZE MSTORE RETURN, which returns
/// the runtime code 0x3d5c (RETURNDATASIZE TLOAD STOP).
pub const KNOWN_INIT_CODES: &[&[u8]] = &[&[0x60, 0x02, 0x60, 0x1e, 0x61, 0x3d, 0x5c, 0x3d, 0x52, 0xf3]];

/// The last bytes of the proxy runtimes that rt::create::clone_of accepts
/// (DELEGATECALL, then return or revert with the return data): OpenZeppelin
/// Clones, ERC-6551 and Solady's clones with args, Solady `clone`, Solady
/// `clone_PUSH0`, 0xSplits v2, wighawag ClonesWithImmutableArgs, EIP-3448,
/// Solady ERC-1967. A contract that creates them writes one to memory from
/// a literal.
pub const CLONE_TAILS: &[&[u8]] = &[
    &[0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3],
    &[0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x2a, 0x57, 0xfd, 0x5b, 0xf3],
    &[0x5a, 0xf4, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 0x29, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3],
    // 0xSplits v2, wighawag ClonesWithImmutableArgs, EIP-3448 meta proxy.
    &[0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x57, 0x57, 0xfd, 0x5b, 0xf3],
    &[0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x35, 0x57, 0xfd, 0x5b, 0xf3],
    &[0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x34, 0x57, 0xfd, 0x5b, 0xf3],
    // Solady ERC-1967 proxy.
    &[0x5a, 0xf4, 0x3d, 0x60, 0x00, 0x80, 0x3e, 0x60, 0x38, 0x57, 0x3d, 0x60, 0x00, 0xfd, 0x5b, 0x3d, 0x60, 0x00, 0xf3],
];

/// Balancer v2's CodeDeployer init code (rt::create::CODE_DEPLOYER_INIT):
/// a contract whose runtime code is the bytes after it.
pub const CODE_DEPLOYER_INIT: U256 =
    alloy_primitives::uint!(0x602038038060206000396000f3fefefefefefefefefefefefefefefefefefefe_U256);

/// Whether `f` holds for some expression in `b` (subexpressions included).
fn block_any_expr(b: &Block, f: &dyn Fn(&Expr) -> bool) -> bool {
    b.stmts.iter().any(|s| stmt_any_expr(s, f))
}

fn stmt_any_expr(s: &Stmt, f: &dyn Fn(&Expr) -> bool) -> bool {
    match s {
        Stmt::Block(b) => block_any_expr(b, f),
        Stmt::Function(g) => block_any_expr(&g.body, f),
        Stmt::Let { value, .. } => value.as_ref().is_some_and(|e| expr_any(e, f)),
        Stmt::Assign { value, .. } | Stmt::Expr(value) => expr_any(value, f),
        Stmt::If { cond, body, .. } => expr_any(cond, f) || block_any_expr(body, f),
        Stmt::Switch { expr, cases, default, .. } => {
            expr_any(expr, f) || cases.iter().any(|c| block_any_expr(&c.body, f)) || default.as_ref().is_some_and(|d| block_any_expr(d, f))
        }
        Stmt::For { init, cond, post, body, .. } => {
            block_any_expr(init, f) || expr_any(cond, f) || block_any_expr(post, f) || block_any_expr(body, f)
        }
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => false,
    }
}

fn expr_any(e: &Expr, f: &dyn Fn(&Expr) -> bool) -> bool {
    f(e) || matches!(e, Expr::Call { args, .. } if args.iter().any(|a| expr_any(a, f)))
}

/// A literal whose 32 big-endian bytes contain a proxy runtime's tail.
fn is_clone_lit(v: U256) -> bool {
    let w = v.to_be_bytes::<32>();
    CLONE_TAILS.iter().any(|t| w.windows(t.len()).any(|x| x == *t))
}

fn block_has_clone_lit(b: &Block) -> bool {
    b.stmts.iter().any(stmt_has_clone_lit)
}

fn stmt_has_clone_lit(s: &Stmt) -> bool {
    match s {
        Stmt::Block(b) => block_has_clone_lit(b),
        Stmt::Function(f) => block_has_clone_lit(&f.body),
        Stmt::Let { value, .. } => value.as_ref().is_some_and(expr_has_clone_lit),
        Stmt::Assign { value, .. } | Stmt::Expr(value) => expr_has_clone_lit(value),
        Stmt::If { cond, body, .. } => expr_has_clone_lit(cond) || block_has_clone_lit(body),
        Stmt::Switch { expr, cases, default, .. } => {
            expr_has_clone_lit(expr) || cases.iter().any(|c| block_has_clone_lit(&c.body)) || default.as_ref().is_some_and(block_has_clone_lit)
        }
        Stmt::For { init, cond, post, body, .. } => {
            block_has_clone_lit(init) || expr_has_clone_lit(cond) || block_has_clone_lit(post) || block_has_clone_lit(body)
        }
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => false,
    }
}

fn expr_has_clone_lit(e: &Expr) -> bool {
    match e {
        Expr::Lit(l) => is_clone_lit(l.value),
        Expr::Ident(_) => false,
        Expr::Call { args, .. } => args.iter().any(expr_has_clone_lit),
    }
}

#[derive(Default, Clone, Copy)]
struct Ctx {
    /// This call's success flag only guards a revert.
    result_forwarded: bool,
    /// `if callvalue() { revert }`: solc's non-payable check.
    nonpayable_guard: bool,
    /// First argument of a call: the gas stipend.
    gas_arg: bool,
    /// The offset of a call's memory region whose size is the literal 0.
    zero_len_offset: bool,
    /// An operand of `and`: a cleanup mask such as `shl(248, 255)` for
    /// bytes1, not an address preimage byte.
    mask_arg: bool,
    /// `extcodesize(a)` in `if iszero(extcodesize(a)) { <reverts> }` followed
    /// by a call to `a` in the same block: solc's check before a high-level
    /// external call (`I(a).f()`), not a code-length check in the source.
    call_guard: bool,
}

/// The first byte of an EVM address preimage as a left-aligned literal
/// (`bytes1(0xff)` of CREATE2, `bytes1(0xd6)`..`bytes1(0xd9)` of CREATE's
/// RLP list, `bytes1(0x94)` of its 20-byte address).
fn is_prediction_prefix(v: U256) -> bool {
    let top: U256 = U256::from(0xffu64) << 248usize;
    v & !top == U256::ZERO && matches!((v >> 248usize).to::<u64>(), 0xff | 0xd6..=0xd9 | 0x94)
}

/// `e` is `extcodesize(a)` and a later statement of the block calls `a`
/// (call, staticcall or delegatecall with the same address expression).
fn is_call_guard(e: &Expr, rest: &[Stmt]) -> bool {
    let Expr::Call { name, args, .. } = e else { return false };
    if name.name != "extcodesize" || args.len() != 1 {
        return false;
    }
    rest.iter().any(|s| stmt_calls(s, &args[0]))
}

fn stmt_calls(s: &Stmt, target: &Expr) -> bool {
    match s {
        Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } | Stmt::Expr(e) => expr_calls(e, target),
        Stmt::If { cond, .. } => expr_calls(cond, target),
        _ => false,
    }
}

fn expr_calls(e: &Expr, target: &Expr) -> bool {
    let Expr::Call { name, args, .. } = e else { return false };
    (matches!(name.name.as_str(), "call" | "staticcall" | "delegatecall") && args.get(1).is_some_and(|a| same_expr(a, target)))
        || args.iter().any(|a| expr_calls(a, target))
}

/// Structural equality, ignoring locations.
fn same_expr(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Ident(x), Expr::Ident(y)) => x.name == y.name,
        (Expr::Lit(x), Expr::Lit(y)) => x.value == y.value && x.kind == y.kind,
        (Expr::Call { name: n, args: a, .. }, Expr::Call { name: m, args: b, .. }) => {
            n.name == m.name && a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_expr(x, y))
        }
        _ => false,
    }
}

fn mentions_user_address(e: &Expr) -> bool {
    match e {
        Expr::Call { name, args, .. } => matches!(name.name.as_str(), "caller" | "origin") || args.iter().any(mentions_user_address),
        _ => false,
    }
}

/// The variables that are always 0, per function: declared only as
/// `let x := 0` in that function's body (outside nested functions) and
/// never assigned there.
fn zero_vars(b: &Block) -> HashMap<Option<String>, HashSet<String>> {
    fn scan(b: &Block, f: &Option<String>, zero: &mut HashMap<Option<String>, HashSet<String>>, bad: &mut HashMap<Option<String>, HashSet<String>>) {
        for s in &b.stmts {
            match s {
                Stmt::Let { vars, value: Some(Expr::Lit(l)), .. } if vars.len() == 1 && l.value == U256::ZERO => {
                    zero.entry(f.clone()).or_default().insert(vars[0].name.clone());
                }
                Stmt::Let { vars, .. } | Stmt::Assign { vars, .. } => {
                    bad.entry(f.clone()).or_default().extend(vars.iter().map(|v| v.name.clone()));
                }
                Stmt::Function(g) => {
                    let inner = Some(g.name.name.clone());
                    bad.entry(inner.clone()).or_default().extend(g.params.iter().chain(&g.returns).map(|v| v.name.clone()));
                    scan(&g.body, &inner, zero, bad);
                }
                Stmt::Block(b) => scan(b, f, zero, bad),
                Stmt::If { body, .. } => scan(body, f, zero, bad),
                Stmt::Switch { cases, default, .. } => {
                    for c in cases {
                        scan(&c.body, f, zero, bad);
                    }
                    if let Some(d) = default {
                        scan(d, f, zero, bad);
                    }
                }
                Stmt::For { init, post, body, .. } => {
                    scan(init, f, zero, bad);
                    scan(post, f, zero, bad);
                    scan(body, f, zero, bad);
                }
                Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) | Stmt::Expr(_) => {}
            }
        }
    }
    let (mut zero, mut bad) = (HashMap::new(), HashMap::new());
    scan(b, &None, &mut zero, &mut bad);
    for (f, z) in zero.iter_mut() {
        if let Some(b) = bad.get(f) {
            z.retain(|v| !b.contains(v));
        }
    }
    zero
}

fn collect_functions<'a>(b: &'a Block, out: &mut HashMap<String, &'a FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => {
                out.insert(f.name.name.clone(), f);
                collect_functions(&f.body, out);
            }
            Stmt::Block(b) => collect_functions(b, out),
            _ => {}
        }
    }
}

/// Fixpoint: a function always reverts if its body does.
fn reverting_functions(fns: &HashMap<String, &FunctionDef>) -> HashSet<String> {
    let mut set = HashSet::new();
    loop {
        let before = set.len();
        for (name, f) in fns {
            if !set.contains(name) && block_reverts(&f.body, &set) {
                set.insert(name.clone());
            }
        }
        if set.len() == before {
            return set;
        }
    }
}

/// Every path through `b` ends in revert (or a call to a reverting function):
/// some top-level statement reverts, and nothing before it can jump out.
fn block_reverts(b: &Block, reverting: &HashSet<String>) -> bool {
    for s in &b.stmts {
        let reverts = match s {
            Stmt::Expr(Expr::Call { name, .. }) => matches!(name.name.as_str(), "revert" | "invalid") || reverting.contains(&name.name),
            Stmt::Block(inner) => block_reverts(inner, reverting),
            _ => false,
        };
        if reverts {
            return true;
        }
        if can_jump(s) {
            return false;
        }
    }
    false
}

/// Can control leave the enclosing block early (leave/break/continue/halt)?
fn can_jump(s: &Stmt) -> bool {
    let block = |b: &Block| b.stmts.iter().any(can_jump);
    match s {
        Stmt::Leave(_) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::Expr(Expr::Call { name, .. }) => matches!(name.name.as_str(), "return" | "stop"),
        Stmt::Block(b) | Stmt::If { body: b, .. } => block(b),
        Stmt::Switch { cases, default, .. } => cases.iter().any(|c| block(&c.body)) || default.as_ref().is_some_and(block),
        // break/continue inside a loop body stay inside it; leave does not.
        Stmt::For { body, .. } => contains_leave(body),
        _ => false,
    }
}

fn contains_leave(b: &Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Leave(_) => true,
        Stmt::Block(b) | Stmt::If { body: b, .. } | Stmt::For { body: b, .. } => contains_leave(b),
        Stmt::Switch { cases, default, .. } => cases.iter().any(|c| contains_leave(&c.body)) || default.as_ref().is_some_and(contains_leave),
        _ => false,
    })
}

#[cfg(test)]
mod tests;
