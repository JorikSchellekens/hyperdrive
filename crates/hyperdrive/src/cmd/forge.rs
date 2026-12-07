//! Foundry tests on Cairo: `hyperdrive test` on `*.t.sol` files.
//!
//! The test contract is compiled by hyperdrive like any contract, with one
//! difference: its `call` and `staticcall` go through runtime/forge.cairo,
//! which runs Foundry cheatcodes sent to 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D
//! and applies pranks and expectations to the calls that follow. The
//! contracts under test are compiled exactly as for deployment. Each test
//! runs on the state `setUp` left, like `forge test`: deploy the test
//! contract from Foundry's default sender, run `setUp()`, snapshot, then
//! for every `test*` function restore the snapshot and call it.
//!
//! All cheatcodes are Cairo, in the test contract's frame: the ones that
//! act on calls (prank, warp, roll, deal, expectRevert, expectEmit, load,
//! store, addr, sign, label) and the pure ones (assertions, toString,
//! assume, ...). Anything else fails the test with the cheatcode's name and
//! the Solidity line that calls it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

use alloy_dyn_abi::{DynSolType, DynSolValue, JsonAbiExt, Specifier};
use alloy_json_abi::{Function, JsonAbi};
use alloy_primitives::{Address, U256, keccak256};
use anyhow::{Context, Result, anyhow, bail};
use hd_cairo::{Chain, Outcome};
use hd_check::Tier;
use owo_colors::{OwoColorize, Stream::Stdout};
use serde_json::json;
use starknet_types_core::felt::Felt;

use crate::abi::{self, Names};
use crate::project::{self, Options, Unit};
use crate::{cost, pipeline, ui};

/// Foundry's cheatcode address.
pub const VM: &str = "0x7109709ECfa91a80626fF3989D68f67F5b1DD12D";
/// console.log's address.
const CONSOLE: &str = "0x000000000000000000636F6e736F6c652e6c6f67";
/// msg.sender and tx.origin of test calls, and deployer of the test contract.
const DEFAULT_SENDER: &str = "0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38";
/// Foundry's initial balance of the test contract and the default sender.
const INITIAL_BALANCE: u128 = 0xffffffffffffffffffffffff;

/// Cheatcodes runtime/forge.cairo implements (some overloads of the
/// assertions are missing; a test that reaches one fails and names it).
const SUPPORTED: &[&str] = &[
    "prank", "startPrank", "stopPrank", "warp", "roll", "deal", "expectRevert", "expectEmit", "load", "store",
    "label", "addr", "sign", "chainId", "assertTrue", "assertFalse", "assertEq", "assertNotEq", "assertGt",
    "assertGe", "assertLt", "assertLe", "assertEqDecimal", "assertNotEqDecimal", "assertGtDecimal",
    "assertGeDecimal", "assertLtDecimal", "assertLeDecimal", "assertApproxEqAbs", "assertApproxEqRel",
    "assertApproxEqAbsDecimal", "assertApproxEqRelDecimal", "toString", "assume", "getBlockTimestamp",
    "getBlockNumber", "pauseGasMetering", "resumeGasMetering", "computeCreateAddress", "computeCreate2Address",
];
/// `selector: signature` of every Foundry cheatcode, to name unsupported ones.
const CHEATCODES: &str = include_str!("../../../../runtime/forge/cheatcodes.txt");
/// An empty contract deployed at the cheatcode address, so that it has code.
const HDVM_SOL: &str = include_str!("../../../../runtime/forge/HdVm.sol");
/// hyperdrive's minimal forge-std, used when a project has none.
const FORGE_STD: &[(&str, &str)] = &[
    ("Base.sol", include_str!("../../../../runtime/forge/forge-std/src/Base.sol")),
    ("StdAssertions.sol", include_str!("../../../../runtime/forge/forge-std/src/StdAssertions.sol")),
    ("StdCheats.sol", include_str!("../../../../runtime/forge/forge-std/src/StdCheats.sol")),
    ("StdUtils.sol", include_str!("../../../../runtime/forge/forge-std/src/StdUtils.sol")),
    ("Test.sol", include_str!("../../../../runtime/forge/forge-std/src/Test.sol")),
    ("Vm.sol", include_str!("../../../../runtime/forge/forge-std/src/Vm.sol")),
    ("console.sol", include_str!("../../../../runtime/forge/forge-std/src/console.sol")),
    ("console2.sol", include_str!("../../../../runtime/forge/forge-std/src/console2.sol")),
];

/// `~/.hyperdrive/forge/<content hash>/`: the minimal
/// forge-std (`hd-forge-std/*.sol`, remapped as `forge-std/`), written on first use.
pub fn support_dir() -> Result<PathBuf> {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update("hd-forge-std/");
    h.update(HDVM_SOL);
    for (n, t) in FORGE_STD {
        h.update(n);
        h.update(t);
    }
    let tag: String = h.finalize().iter().take(6).map(|b| format!("{b:02x}")).collect();
    let dir = hd_solc::home()?.join("forge").join(tag);
    if !dir.join("HdVm.sol").exists() {
        let src = dir.join("hd-forge-std");
        std::fs::create_dir_all(&src)?;
        for (n, t) in FORGE_STD {
            std::fs::write(src.join(n), t)?;
        }
        std::fs::write(dir.join("HdVm.sol"), HDVM_SOL)?;
    }
    Ok(dir)
}

// ---- options and results ----------------------------------------------------

pub struct Args<'a> {
    pub solc: &'a str,
    /// Run only tests whose name contains this.
    pub match_test: Option<&'a str>,
    /// Run only test contracts whose name contains this.
    pub match_contract: Option<&'a str>,
    /// Also run `forge test` on the same file and compare.
    pub compare: bool,
    pub json: bool,
    /// Runs per fuzz test.
    pub fuzz_runs: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Pass,
    Fail,
    Skip,
}

impl Status {
    fn as_str(self) -> &'static str {
        match self {
            Status::Pass => "pass",
            Status::Fail => "fail",
            Status::Skip => "skip",
        }
    }
}

#[derive(Debug, Clone)]
pub struct TestResult {
    pub signature: String,
    pub status: Status,
    pub reason: Option<String>,
    /// Cairo steps of the test call (mean over fuzz runs).
    pub steps: usize,
    /// Starknet L2 gas of the test call (mean over fuzz runs).
    pub l2_gas: u64,
    pub runs: Option<u32>,
    pub counterexample: Option<String>,
    pub logs: Vec<String>,
    /// `forge test`'s result, with `--compare`: (passed, gas).
    pub forge: Option<(bool, Option<u64>)>,
}

#[derive(Debug, Clone)]
pub struct Suite {
    pub file: String,
    pub contract: String,
    pub tests: Vec<TestResult>,
    pub secs: f64,
}

impl Suite {
    fn count(&self, s: Status) -> usize {
        self.tests.iter().filter(|t| t.status == s).count()
    }
}

// ---- discovery ----------------------------------------------------------------

/// Is `p` a Foundry test file (`*.t.sol`)?
pub fn is_test_file(p: &Path) -> bool {
    p.file_name().is_some_and(|n| n.to_string_lossy().ends_with(".t.sol"))
}

/// Does `abi` belong to a test contract (forge's rule: it has `IS_TEST` or a `test*` function)?
fn is_test_contract(abi: &JsonAbi) -> bool {
    abi.functions.contains_key("IS_TEST") || abi.functions.keys().any(|n| n.starts_with("test"))
}

// ---- compile ---------------------------------------------------------------------

struct Prepared {
    unit: Unit,
    /// Units compiled into the Cairo project, in class order: the test
    /// contracts, the contracts they create (transitively), then HdVm.
    units: Vec<Unit>,
    tests: Vec<String>,
    compiled: hd_cairo::Compiled,
    hdvm: usize,
    abis: Vec<JsonAbi>,
    /// `vm.<name>(` in the project's own sources: (name, file:line).
    uses: Vec<(String, String)>,
    supported: BTreeSet<String>,
    compile_secs: f64,
}

/// Every deployable contract `start` creates, transitively.
pub(crate) fn closure(unit: &Unit, start: &[hd_solc::Contract]) -> Result<Vec<Unit>> {
    let mut out: Vec<Unit> = Vec::new();
    let mut todo: Vec<hd_solc::Contract> = start.to_vec();
    while let Some(c) = todo.pop() {
        if out.iter().any(|u| u.contract.name == c.name) {
            continue;
        }
        let u = unit.focus(&c)?;
        let mut kids = Vec::new();
        let runtime = u.yul.runtime().cloned();
        for o in u.yul.objects.iter().chain(runtime.iter().flat_map(|r| r.objects.iter())) {
            if let Some(k) = hd_lower::lower::child_name(&o.name) {
                kids.push(k);
            }
        }
        out.push(u);
        for k in kids {
            if let Some(d) = unit.deployable.iter().find(|d| d.name == k) {
                todo.push(d.clone());
            }
        }
    }
    // Keep the start contracts first, in their order.
    out.sort_by_key(|u| start.iter().position(|c| c.name == u.contract.name).unwrap_or(usize::MAX));
    Ok(out)
}

/// The environment check, as for a build, except in test contracts: calls
/// to the cheatcode and console addresses are expected there, and
/// divergent findings in test code only matter if the code under test has
/// them. Blocked findings stop the run; divergent ones in contracts under
/// test are listed, since `hyperdrive build` will ask for them.
fn check(u: &Unit, is_test: bool) -> Result<()> {
    let mut report = hd_check::check(&u.yul, &u.config);
    if is_test {
        let skip: Vec<U256> = [VM, CONSOLE].iter().map(|a| U256::from_str_radix(&a[2..], 16).unwrap()).collect();
        // Test contracts are never deployed: only what cannot run at all
        // blocks them. A hard-coded address without a link (HD0172, e.g.
        // another tool's cheatcode address) is fine until it is called.
        report.findings.retain(|f| {
            f.literal.is_none_or(|l| !skip.contains(&l)) && f.code.tier == Tier::Blocked && f.code.code != "HD0172"
        });
    }
    if report.count(Tier::Blocked) > 0 {
        crate::cmd::check::render(u, &report, false);
        bail!("{} uses something hyperdrive cannot translate; see the diagnostics above", u.contract.name);
    }
    let open: Vec<_> = report.findings.iter().filter(|f| f.code.tier == Tier::Divergent && f.acknowledged.is_none()).collect();
    if !open.is_empty() {
        let mut codes: Vec<&str> = open.iter().map(|f| f.code.code).collect();
        codes.dedup();
        ui::hint(&format!(
            "{} has divergent findings ({}); tests run, but `hyperdrive build` needs them acknowledged (see `hyperdrive check`)",
            u.contract.name,
            codes.join(", ")
        ));
    }
    Ok(())
}

fn prepare(file: &Path, args: &Args) -> Result<Prepared> {
    let t = Instant::now();
    let opts = Options { solc: args.solc, contract: None, unoptimized: false };
    let name = file.file_name().unwrap_or_default().to_string_lossy().to_string();
    ui::step("Compiling", &format!("{name} with solc {} (via Yul)", args.solc));
    let unit = project::load(file, &opts)?;
    let own_file = unit.contract.file.clone();
    let tests: Vec<hd_solc::Contract> = unit
        .deployable
        .iter()
        .filter(|c| c.file == own_file)
        .filter(|c| serde_json::from_value::<JsonAbi>(c.abi.clone()).is_ok_and(|a| is_test_contract(&a)))
        .filter(|c| args.match_contract.is_none_or(|m| c.name.contains(m)))
        .cloned()
        .collect();
    if tests.is_empty() {
        bail!("no test contracts in {name} (a contract with `IS_TEST` or `test*` functions, usually `is Test`)");
    }
    let mut units = closure(&unit, &tests)?;
    for u in &units {
        check(u, tests.iter().any(|t| t.name == u.contract.name))?;
    }
    let hdvm = project::load(&support_dir()?.join("HdVm.sol"), &opts).context("compiling HdVm")?;
    let hdvm_index = units.len();
    units.push(hdvm);

    let corelib = pipeline::corelib()?;
    let bytecode: BTreeMap<String, Vec<u8>> = unit.deployable.iter().map(|c| (c.name.clone(), c.bytecode.clone())).collect();
    let mut lowered = Vec::new();
    for u in &units {
        let mut l = hd_lower::lower_contract(&u.contract.name, &u.yul, &bytecode)?;
        if tests.iter().any(|t| t.name == u.contract.name) {
            l.source = hd_lower::runtime::use_forge_shim(&l.source);
        }
        lowered.push(l);
    }
    let mut files = hd_lower::project_files(&lowered, true, false, unit.config.addresses.mode(), unit.config.precompiles.proved_g2);
    for (path, text) in files.iter_mut() {
        if path == "lib.cairo" {
            text.push_str("pub mod forge;\n");
        }
    }
    files.push(("forge.cairo".into(), hd_lower::runtime::FORGE.into()));
    let stem = name.trim_end_matches(".t.sol").replace('.', "_");
    let dir = unit.root.join("out").join(format!("{stem}.t")).join("cairo");
    std::fs::create_dir_all(&dir)?;
    hd_cairo::Project { name: "hd_out".into(), files }.write(&dir)?;
    ui::step("Lowered", &format!("{} contracts to Cairo in {}", units.len() - 1, ui::tilde(&dir)));
    let tc = Instant::now();
    let compiled = hd_cairo::compile(&dir, &corelib)?;
    ui::step("Compiled", &format!("Cairo {} in {:.1}s", hd_cairo::toolchain::CAIRO_VERSION, tc.elapsed().as_secs_f64()));

    let abis = units
        .iter()
        .map(|u| serde_json::from_value(u.contract.abi.clone()).with_context(|| format!("reading the ABI of {}", u.contract.name)))
        .collect::<Result<Vec<JsonAbi>>>()?;
    let supported: BTreeSet<String> = SUPPORTED.iter().map(|s| s.to_string()).collect();
    let uses = cheatcode_uses(&unit.sources);
    let tests = tests.iter().map(|c| c.name.clone()).collect();
    Ok(Prepared { unit, units, tests, compiled, hdvm: hdvm_index, abis, uses, supported, compile_secs: t.elapsed().as_secs_f64() })
}

/// `vm.<name>(` calls in the project's own sources (not lib/), with locations.
fn cheatcode_uses(sources: &BTreeMap<u32, (String, String)>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (file, text) in sources.values() {
        if file.starts_with("lib/") || file.starts_with("node_modules/") || file.contains("forge-std/") {
            continue;
        }
        for (ln, line) in text.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            let mut rest = code;
            while let Some(i) = rest.find("vm.") {
                let before = rest[..i].chars().last();
                let tail = &rest[i + 3..];
                let name: String = tail.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                if before.is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_') && tail[name.len()..].trim_start().starts_with('(') && !name.is_empty() {
                    let col = code.len() - rest.len() + i + 1;
                    out.push((name.clone(), format!("{file}:{}:{col}", ln + 1)));
                }
                rest = &tail[name.len()..];
            }
        }
    }
    out
}

// ---- running ----------------------------------------------------------------------

struct Runner<'a> {
    p: &'a Prepared,
    chain: Chain,
    names: Names,
    console: BTreeMap<[u8; 4], (String, Vec<DynSolType>)>,
    vm_abi: Option<JsonAbi>,
}

fn addr(s: &str) -> Address {
    s.parse().unwrap()
}

fn felt_of(a: Address) -> Felt {
    Felt::from_bytes_be_slice(a.as_slice())
}

impl Runner<'_> {
    fn abis(&self) -> Vec<&JsonAbi> {
        let mut v: Vec<&JsonAbi> = self.p.abis.iter().collect();
        v.extend(self.vm_abi.iter());
        v
    }

    /// Deploy HdVm at the cheatcode address and the test contract where
    /// Foundry puts it (CREATE by the default sender, nonce 1).
    fn deploy(&mut self, test_index: usize) -> Result<Felt> {
        let sender = felt_of(addr(DEFAULT_SENDER));
        for (i, u) in self.p.units.iter().enumerate() {
            self.chain.declare(&u.contract.name, i)?;
        }
        self.chain.pin(sender, addr(VM).0.0)?;
        if let Err(o) = self.chain.deploy(self.p.hdvm, sender, 1, &[])? {
            bail!("deploying HdVm failed: {}", self.outcome_text(&o));
        }
        self.chain.mint(sender, U256::from(INITIAL_BALANCE).to_be_bytes())?;
        // Where forge puts it: CREATE by the default sender at nonce 1.
        self.chain.pin(sender, addr(DEFAULT_SENDER).create(1).0.0)?;
        let name = &self.p.units[test_index].contract.name;
        let (sn, _) = match self.chain.deploy(test_index, sender, 2, &[])? {
            Ok(x) => x,
            Err(o) => bail!("constructor of {name} failed: {}", self.outcome_text(&o)),
        };
        self.chain.mint(sn, U256::from(INITIAL_BALANCE).to_be_bytes())?;
        let alias = Address::from(self.chain.alias(sn)?);
        self.names.add(&format!("{name}"), alias);
        self.chain.registered()?;
        Ok(sn)
    }

    fn outcome_text(&self, o: &Outcome) -> String {
        match o {
            Outcome::Success(_) => "ok".into(),
            Outcome::Revert(d) => self.revert_text(d),
            Outcome::Failure(m) => m.clone(),
        }
    }

    /// Revert data in Foundry's words: the message of `Error(string)`,
    /// custom errors decoded, unsupported cheatcodes named.
    fn revert_text(&self, d: &[u8]) -> String {
        if d.len() >= 8 && d[..4] == keccak256("HdUnsupportedCheatcode(bytes4)")[..4] {
            let sel: [u8; 4] = d[4..8].try_into().unwrap();
            return self.unsupported(sel);
        }
        if d.len() >= 4 && d[..4] == [0x08, 0xc3, 0x79, 0xa0] {
            if let Ok(DynSolValue::String(s)) = DynSolType::String.abi_decode(&d[4..]) {
                return s;
            }
        }
        if d.is_empty() {
            return "EvmError: Revert".into();
        }
        abi::fmt_revert(&self.abis(), d, &self.names)
    }

    fn unsupported(&self, sel: [u8; 4]) -> String {
        let sig = self
            .vm_abi
            .as_ref()
            .and_then(|a| a.functions().find(|f| f.selector().0 == sel))
            .map(|f| f.signature())
            .or_else(|| {
                let hex = abi::hex(&sel);
                CHEATCODES.lines().find_map(|l| l.strip_prefix(hex.as_str())?.strip_prefix(": ").map(String::from))
            })
            .unwrap_or_else(|| format!("0x{}", abi::hex(&sel)));
        let name = sig.split('(').next().unwrap_or(&sig).to_string();
        let at = self.p.uses.iter().find(|(n, _)| *n == name).map(|(_, l)| format!(" at {l}")).unwrap_or_default();
        format!("unsupported cheatcode vm.{sig}{at}")
    }

    /// The console.log calls among a call's events, as text.
    fn logs(&self, events: &[hd_cairo::run::Event]) -> Vec<String> {
        let key = Felt::from_bytes_be_slice(b"hd.console");
        events
            .iter()
            .filter(|e| e.keys.first() == Some(&key))
            .map(|e| self.console_text(&hd_cairo::run::decode_bytes(&e.data).unwrap_or_default()))
            .collect()
    }

    fn console_text(&self, data: &[u8]) -> String {
        let Some(sel) = data.get(..4).and_then(|s| <[u8; 4]>::try_from(s).ok()) else { return String::new() };
        let Some((_, tys)) = self.console.get(&sel) else { return format!("console 0x{}", abi::hex(data)) };
        match DynSolType::Tuple(tys.clone()).abi_decode_params(&data[4..]) {
            Ok(DynSolValue::Tuple(vs)) => vs
                .iter()
                .map(|v| match v {
                    DynSolValue::String(s) => s.clone(),
                    v => abi::fmt_value(v, &self.names),
                })
                .collect::<Vec<_>>()
                .join(" "),
            _ => format!("console 0x{}", abi::hex(data)),
        }
    }

    /// Call `f` on the test contract with `inputs`, from the default sender.
    /// Call a test function; the outcome, Cairo steps, L2 gas, and the
    /// console.log lines it printed.
    fn call(&mut self, test: Felt, f: &Function, inputs: &[DynSolValue]) -> Result<(Outcome, usize, u64, Vec<String>)> {
        let calldata = f.abi_encode_input(inputs).map_err(|e| anyhow!("encoding {}: {e}", f.signature()))?;
        let r = self.chain.call(felt_of(addr(DEFAULT_SENDER)), test, &calldata, [0; 32])?;
        let gas = cost::gas(&r.usage, 2 + calldata.len().div_ceil(16), 0, 0).total();
        let logs = self.logs(&r.events);
        Ok((r.outcome, r.steps, gas, logs))
    }

    /// The block context warp and roll left in the test contract.
    fn carry_block(&mut self, test: Felt) -> Result<()> {
        let slot = |s: &str| {
            let mut w = [0u8; 32];
            w[32 - s.len()..].copy_from_slice(s.as_bytes());
            w
        };
        let ts = U256::from_be_bytes(self.chain.sload(test, slot("hd.forge.timestamp"))?);
        let n = U256::from_be_bytes(self.chain.sload(test, slot("hd.forge.number"))?);
        if !ts.is_zero() {
            self.chain.timestamp = ts.to();
        }
        if !n.is_zero() {
            self.chain.number = n.to();
        }
        Ok(())
    }
}

/// Signatures of console.log forge-std and hyperdrive's console use.
fn console_table() -> BTreeMap<[u8; 4], (String, Vec<DynSolType>)> {
    let base = ["string", "uint256", "int256", "bool", "address", "bytes32", "bytes"];
    let mut sigs: Vec<Vec<&str>> = vec![vec![]];
    for a in base {
        sigs.push(vec![a]);
        for b in base {
            sigs.push(vec![a, b]);
            for c in ["string", "uint256", "address", "bool"] {
                sigs.push(vec![a, b, c]);
            }
        }
    }
    let mut out = BTreeMap::new();
    for s in sigs {
        let sig = format!("log({})", s.join(","));
        let sel: [u8; 4] = keccak256(sig.as_bytes())[..4].try_into().unwrap();
        let tys = s.iter().map(|t| DynSolType::parse(t).unwrap()).collect();
        out.insert(sel, (sig, tys));
    }
    // Hardhat-style `uint`/`int` spellings used by older consoles.
    out
}

/// Deterministic fuzz inputs (xorshift), edge values first.
struct Fuzz(u64);

impl Fuzz {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn word(&mut self, run: u32) -> U256 {
        match (run, self.next() % 8) {
            (0, _) => U256::ZERO,
            (1, _) => U256::MAX,
            (2, _) => U256::from(1),
            // Small values often, so enum-like arguments pass vm.assume.
            (_, 0) => U256::from(self.next() % 8),
            (_, 1) => U256::from(self.next() % 1000),
            (_, 2) => U256::MAX - U256::from(self.next() % 1000),
            _ => U256::from_limbs([self.next(), self.next(), self.next(), self.next()]),
        }
    }

    fn value(&mut self, t: &DynSolType, run: u32) -> Option<DynSolValue> {
        Some(match t {
            DynSolType::Bool => DynSolValue::Bool(self.next() % 2 == 1),
            DynSolType::Uint(n) => {
                let w = self.word(run);
                let w = if *n == 256 { w } else { w & ((U256::from(1) << *n) - U256::from(1)) };
                DynSolValue::Uint(w, *n)
            }
            DynSolType::Int(n) => {
                let w = self.word(run);
                let v = alloy_primitives::I256::from_raw(w);
                let v = if *n == 256 { v } else { v.asr(256 - *n) };
                DynSolValue::Int(v, *n)
            }
            DynSolType::Address => DynSolValue::Address(Address::from_word(self.word(run).into())),
            DynSolType::FixedBytes(n) => {
                let mut w = self.word(run).to_be_bytes::<32>();
                for b in w.iter_mut().skip(*n) {
                    *b = 0;
                }
                DynSolValue::FixedBytes(w.into(), *n)
            }
            // Dynamic values: empty on the first run, then short random ones.
            DynSolType::String => {
                let n = if run == 0 { 0 } else { self.next() % 97 };
                DynSolValue::String((0..n).map(|_| (b'a' + (self.next() % 26) as u8) as char).collect())
            }
            DynSolType::Bytes => {
                let n = if run == 0 { 0 } else { self.next() % 97 };
                DynSolValue::Bytes((0..n).map(|_| self.next() as u8).collect())
            }
            DynSolType::Array(inner) => {
                let n = if run == 0 { 0 } else { self.next() % 5 };
                DynSolValue::Array((0..n).map(|_| self.value(inner, run.max(3))).collect::<Option<_>>()?)
            }
            DynSolType::FixedArray(inner, n) => {
                DynSolValue::FixedArray((0..*n).map(|_| self.value(inner, run)).collect::<Option<_>>()?)
            }
            DynSolType::Tuple(ts) => DynSolValue::Tuple(ts.iter().map(|t| self.value(t, run)).collect::<Option<_>>()?),
            _ => return None,
        })
    }
}

fn run_suite(p: &Prepared, test_index: usize, args: &Args, forge: &BTreeMap<String, (bool, Option<u64>)>) -> Result<Suite> {
    let t = Instant::now();
    let u = &p.units[test_index];
    let abi = &p.abis[test_index];
    let mut r = Runner {
        p,
        chain: Chain::new(clone_compiled(&p.compiled))?,
        names: Names::default(),
        console: console_table(),
        vm_abi: p.unit.abis.get("Vm").and_then(|v| serde_json::from_value(v.clone()).ok()),
    };
    r.names.add("vm", addr(VM));
    r.names.add("DEFAULT_SENDER", addr(DEFAULT_SENDER));
    let test = r.deploy(test_index)?;
    let mut funcs: Vec<&Function> = abi.functions().filter(|f| f.name.starts_with("test")).collect();
    funcs.retain(|f| args.match_test.is_none_or(|m| f.name.contains(m)));
    funcs.sort_by_key(|f| f.signature());
    let mut results = Vec::new();
    let setup = abi.functions.get("setUp").and_then(|fs| fs.iter().find(|f| f.inputs.is_empty()));
    if let Some(f) = setup {
        let (o, _, _, _) = r.call(test, f, &[])?;
        if !matches!(o, Outcome::Success(_)) {
            let why = r.outcome_text(&o);
            results.push(TestResult {
                signature: "setUp()".into(),
                status: Status::Fail,
                reason: Some(why),
                steps: 0,
                l2_gas: 0,
                runs: None,
                counterexample: None,
                logs: Vec::new(),
                forge: forge.get("setUp()").copied(),
            });
            return Ok(Suite { file: u.contract.file.clone(), contract: u.contract.name.clone(), tests: results, secs: t.elapsed().as_secs_f64() });
        }
        r.carry_block(test)?;
    }
    let snap = r.chain.snapshot();
    for f in funcs {
        let sig = f.signature();
        let expect_fail = f.name.starts_with("testFail");
        let mut res = TestResult {
            signature: sig.clone(),
            status: Status::Pass,
            reason: None,
            steps: 0,
            l2_gas: 0,
            runs: None,
            counterexample: None,
            logs: Vec::new(),
            forge: forge.get(&sig).copied(),
        };
        if f.inputs.is_empty() {
            r.chain.restore(&snap);
            let (o, steps, gas, logs) = r.call(test, f, &[])?;
            res.steps = steps;
            res.l2_gas = gas;
            res.logs = logs;
            let ok = matches!(o, Outcome::Success(_));
            if ok == expect_fail {
                res.status = Status::Fail;
                res.reason = Some(if ok { "expected the test to fail (testFail)".into() } else { r.outcome_text(&o) });
            }
        } else {
            let tys: Option<Vec<DynSolType>> = f.inputs.iter().map(|i| i.resolve().ok()).collect();
            let Some(tys) = tys.filter(|t| t.iter().all(|t| Fuzz(1).value(t, 0).is_some())) else {
                res.status = Status::Skip;
                res.reason = Some("fuzz inputs of this type are not generated (function types)".into());
                results.push(res);
                continue;
            };
            let mut rng = Fuzz(u64::from_be_bytes(keccak256(sig.as_bytes())[..8].try_into().unwrap()) | 1);
            let (mut runs, mut rejects, mut steps, mut gas) = (0u32, 0u32, 0usize, 0u64);
            while runs < args.fuzz_runs && rejects < (args.fuzz_runs * 20).max(100) {
                let inputs: Vec<DynSolValue> = tys.iter().map(|t| rng.value(t, runs + rejects).unwrap()).collect();
                r.chain.restore(&snap);
                let (o, s, g, logs) = r.call(test, f, &inputs)?;
                if let Outcome::Revert(d) = &o {
                    if d.len() >= 4 && d[..4] == keccak256("HdAssumeRejected()")[..4] {
                        rejects += 1;
                        continue;
                    }
                }
                runs += 1;
                steps += s;
                gas += g;
                let ok = matches!(o, Outcome::Success(_));
                if ok == expect_fail {
                    res.status = Status::Fail;
                    res.reason = Some(if ok { "expected the test to fail (testFail)".into() } else { r.outcome_text(&o) });
                    let shown: Vec<String> = inputs.iter().map(|v| abi::fmt_value(v, &r.names)).collect();
                    res.counterexample = Some(format!("{}({})", f.name, shown.join(", ")));
                    res.logs = logs;
                    break;
                }
            }
            if runs < args.fuzz_runs && res.status == Status::Pass {
                // forge fails a test whose inputs vm.assume keeps rejecting.
                res.status = Status::Fail;
                res.reason = Some(format!("vm.assume rejected too many inputs ({rejects}, after {runs} accepted)"));
            }
            res.runs = Some(runs);
            res.steps = steps / runs.max(1) as usize;
            res.l2_gas = gas / u64::from(runs.max(1));
        }
        results.push(res);
    }
    Ok(Suite { file: u.contract.file.clone(), contract: u.contract.name.clone(), tests: results, secs: t.elapsed().as_secs_f64() })
}

/// A fresh runner per test contract needs its own copy of the program.
fn clone_compiled(c: &hd_cairo::Compiled) -> hd_cairo::Compiled {
    hd_cairo::Compiled { program: c.program.clone(), contracts_info: c.contracts_info.clone(), function_set_costs: c.function_set_costs.clone(), locations: c.locations.clone() }
}

// ---- forge --compare ------------------------------------------------------------------

/// `forge test --json` on one file: (contract, test signature) -> (passed, gas).
fn forge_results(root: &Path, file: &str) -> Result<BTreeMap<(String, String), (bool, Option<u64>)>> {
    let out = std::process::Command::new("forge")
        .args(["test", "--match-path", file, "--json"])
        .current_dir(root)
        .output()
        .map_err(|e| anyhow!("running forge: {e} (install Foundry, or drop --compare)"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let start = text.find('{').ok_or_else(|| {
        anyhow!("forge printed no JSON: {}", String::from_utf8_lossy(&out.stderr).lines().last().unwrap_or_default().to_string())
    })?;
    let v: serde_json::Value = serde_json::from_str(text[start..].trim()).context("reading forge's JSON")?;
    let mut res = BTreeMap::new();
    for (key, suite) in v.as_object().into_iter().flatten() {
        let contract = key.rsplit(':').next().unwrap_or(key).to_string();
        for (sig, t) in suite["test_results"].as_object().into_iter().flatten() {
            let passed = t["status"].as_str() == Some("Success");
            let kind = &t["kind"];
            let gas = kind["Unit"]["gas"].as_u64().or_else(|| kind["Fuzz"]["mean_gas"].as_u64());
            res.insert((contract.clone(), sig.clone()), (passed, gas));
        }
    }
    Ok(res)
}

// ---- output -----------------------------------------------------------------------------

fn fmt_gas(g: u64) -> String {
    if g >= 1_000_000 { format!("{:.2}M", g as f64 / 1e6) } else { format!("{}k", g.div_ceil(1000)) }
}

fn thousands(n: usize) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn print_suite(s: &Suite, compare: bool) {
    println!();
    println!("Ran {} test{} for {}:{} on Cairo", s.tests.len(), if s.tests.len() == 1 { "" } else { "s" }, s.file, s.contract);
    for t in &s.tests {
        let mark = match (t.status, &t.reason) {
            (Status::Pass, _) => "[PASS]".if_supports_color(Stdout, |x| x.green()).to_string(),
            (Status::Fail, Some(r)) => format!("[FAIL: {r}]").if_supports_color(Stdout, |x| x.red()).to_string(),
            (Status::Fail, None) => "[FAIL]".if_supports_color(Stdout, |x| x.red()).to_string(),
            (Status::Skip, _) => "[SKIP]".if_supports_color(Stdout, |x| x.yellow()).to_string(),
        };
        let cost = match t.runs {
            _ if t.status == Status::Skip => t.reason.clone().unwrap_or_default(),
            Some(n) => format!("runs: {n}, mean steps: {}, mean L2 gas: {}", thousands(t.steps), fmt_gas(t.l2_gas)),
            None => format!("steps: {}, L2 gas: {}", thousands(t.steps), fmt_gas(t.l2_gas)),
        };
        // Nothing ran (setUp or the compile failed): no cost to show.
        let cost = if t.steps == 0 && t.status == Status::Fail { String::new() } else { format!(" ({cost})") };
        let mut line = format!("{mark} {}{cost}", t.signature);
        if compare {
            let f = match t.forge {
                Some((ok, gas)) => {
                    let same = ok == (t.status == Status::Pass) || t.status == Status::Skip;
                    let txt = format!("forge: {}{}", if ok { "PASS" } else { "FAIL" }, gas.map(|g| format!(", EVM gas {g}")).unwrap_or_default());
                    if same { txt.if_supports_color(Stdout, |x| x.dimmed()).to_string() } else { format!("{} {txt}", "MISMATCH".if_supports_color(Stdout, |x| x.red().bold().to_string())) }
                }
                None => "forge: not run".if_supports_color(Stdout, |x| x.dimmed()).to_string(),
            };
            line = format!("{line}  {f}");
        }
        println!("{line}");
        if let Some(c) = &t.counterexample {
            println!("        counterexample: {c}");
        }
        if !t.logs.is_empty() {
            println!("      Logs:");
            for l in &t.logs {
                println!("        {l}");
            }
        }
    }
    let ok = s.count(Status::Fail) == 0;
    println!(
        "Suite result: {}. {} passed; {} failed; {} skipped; finished in {:.2}s",
        if ok { "ok".if_supports_color(Stdout, |x| x.green()).to_string() } else { "FAILED".if_supports_color(Stdout, |x| x.red()).to_string() },
        s.count(Status::Pass),
        s.count(Status::Fail),
        s.count(Status::Skip),
        s.secs
    );
}

pub fn suites_json(suites: &[Suite]) -> serde_json::Value {
    json!(suites
        .iter()
        .map(|s| json!({
            "file": s.file,
            "contract": s.contract,
            "passed": s.count(Status::Pass),
            "failed": s.count(Status::Fail),
            "skipped": s.count(Status::Skip),
            "seconds": s.secs,
            "tests": s.tests.iter().map(|t| json!({
                "name": t.signature,
                "status": t.status.as_str(),
                "reason": t.reason,
                "cairo_steps": t.steps,
                "l2_gas": t.l2_gas,
                "fuzz_runs": t.runs,
                "counterexample": t.counterexample,
                "logs": t.logs,
                "forge": t.forge.map(|(ok, gas)| json!({"status": if ok { "pass" } else { "fail" }, "evm_gas": gas})),
            })).collect::<Vec<_>>(),
        }))
        .collect::<Vec<_>>())
}

/// Run every test contract of each file. Returns the suites; a file that
/// does not compile becomes a failed suite with the error as its reason.
pub fn run(files: &[PathBuf], args: &Args) -> Result<Vec<Suite>> {
    let mut suites = Vec::new();
    for file in files {
        let rel = file.display().to_string();
        let prepared = match prepare(file, args) {
            Ok(p) => p,
            Err(e) => {
                // The full error once, on stderr; the suite keeps its first line.
                let full = format!("{e:#}");
                if !args.json {
                    ui::error(&format!("{rel}: {full}"));
                }
                let s = Suite {
                    file: rel.clone(),
                    contract: "(compile)".into(),
                    tests: vec![TestResult {
                        signature: "compile".into(),
                        status: Status::Fail,
                        reason: Some(full.lines().next().unwrap_or("").to_string()),
                        steps: 0,
                        l2_gas: 0,
                        runs: None,
                        counterexample: None,
                        logs: Vec::new(),
                        forge: None,
                    }],
                    secs: 0.0,
                };
                if !args.json {
                    print_suite(&s, false);
                }
                suites.push(s);
                continue;
            }
        };
        for (name, at) in &prepared.uses {
            if !prepared.supported.contains(name) {
                ui::hint(&format!("vm.{name} at {at} is not supported on Cairo yet; tests that reach it fail and name it"));
            }
        }
        let forge = if args.compare {
            match forge_results(&prepared.unit.root, &prepared.unit.contract.file) {
                Ok(r) => r,
                Err(e) => {
                    ui::error(&format!("--compare: {e:#}"));
                    BTreeMap::new()
                }
            }
        } else {
            BTreeMap::new()
        };
        for (i, u) in prepared.units.iter().enumerate() {
            if !prepared.tests.contains(&u.contract.name) {
                continue;
            }
            let fr: BTreeMap<String, (bool, Option<u64>)> =
                forge.iter().filter(|((c, _), _)| *c == u.contract.name).map(|((_, s), v)| (s.clone(), *v)).collect();
            let mut s = run_suite(&prepared, i, args, &fr)?;
            if i == 0 {
                s.secs += prepared.compile_secs;
            }
            if !args.json {
                print_suite(&s, args.compare);
            }
            suites.push(s);
        }
    }
    Ok(suites)
}

/// The overall summary line(s), forge style. Returns whether everything passed.
pub fn summary(suites: &[Suite], compare: bool) -> bool {
    let n = |st: Status| suites.iter().map(|s| s.count(st)).sum::<usize>();
    let (p, f, k) = (n(Status::Pass), n(Status::Fail), n(Status::Skip));
    let secs: f64 = suites.iter().map(|s| s.secs).sum();
    println!();
    println!(
        "Ran {} test suite{} in {:.2}s: {p} tests passed, {f} failed, {k} skipped ({} total tests)",
        suites.len(),
        if suites.len() == 1 { "" } else { "s" },
        secs,
        p + f + k
    );
    if compare {
        let mismatches: Vec<String> = suites
            .iter()
            .flat_map(|s| s.tests.iter().map(move |t| (s, t)))
            .filter(|(_, t)| t.status != Status::Skip && t.forge.is_some_and(|(ok, _)| ok != (t.status == Status::Pass)))
            .map(|(s, t)| format!("{}:{}", s.contract, t.signature))
            .collect();
        let compared = suites.iter().flat_map(|s| &s.tests).filter(|t| t.forge.is_some()).count();
        if mismatches.is_empty() {
            println!("forge agrees on all {compared} compared tests");
        } else {
            println!("forge disagrees on {} of {compared} tests: {}", mismatches.len(), mismatches.join(", "));
        }
    }
    if f > 0 {
        println!();
        println!("Failing tests:");
        for s in suites {
            for t in s.tests.iter().filter(|t| t.status == Status::Fail) {
                let why = t.reason.as_deref().unwrap_or("").lines().next().unwrap_or("");
                println!("  {}:{} {}  {why}", s.file, s.contract, t.signature);
            }
        }
    }
    f == 0
}

/// Pick the test files among `paths`: `*.t.sol` files and directories
/// searched for them (skipping lib/, out/, node_modules/ and dot dirs).
pub fn find(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    for root in paths {
        if root.is_file() {
            if is_test_file(root) {
                out.push(root.clone());
            }
            continue;
        }
        let mut stack = vec![root.clone()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else { continue };
            for e in entries.flatten() {
                let p = e.path();
                let skip = p.file_name().is_some_and(|n| n == "out" || n == "lib" || n == "node_modules" || n.to_string_lossy().starts_with('.'));
                if p.is_dir() && !skip {
                    stack.push(p);
                } else if is_test_file(&p) {
                    out.push(p);
                }
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_cheatcode_calls() {
        let src = "contract T {\n  function t() public {\n    vm.prank(a); // vm.etch(x)\n    vm.etch (b, c);\n    myvm.foo(); vm.label;\n  }\n}\n";
        let mut sources = BTreeMap::new();
        sources.insert(0u32, ("test/T.t.sol".to_string(), src.to_string()));
        sources.insert(1u32, ("lib/forge-std/src/Test.sol".to_string(), "vm.store(a, b, c);".to_string()));
        let uses = cheatcode_uses(&sources);
        assert_eq!(uses, vec![("prank".to_string(), "test/T.t.sol:3:5".to_string()), ("etch".to_string(), "test/T.t.sol:4:5".to_string())]);
    }

    #[test]
    fn names_cheatcodes_from_the_table() {
        let line = CHEATCODES.lines().find(|l| l.ends_with(": etch(address,bytes)")).unwrap();
        assert_eq!(&line[..8], abi::hex(&keccak256("etch(address,bytes)")[..4]));
    }

    #[test]
    fn console_selectors() {
        let t = console_table();
        let sel: [u8; 4] = keccak256(b"log(string,uint256)")[..4].try_into().unwrap();
        assert_eq!(t.get(&sel).unwrap().0, "log(string,uint256)");
    }

    #[test]
    fn fuzz_values_fit_their_type() {
        let mut f = Fuzz(7);
        for run in 0..20 {
            match f.value(&DynSolType::Uint(8), run).unwrap() {
                DynSolValue::Uint(v, 8) => assert!(v < U256::from(256)),
                v => panic!("{v:?}"),
            }
        }
        let t = DynSolType::parse("(string,bytes,uint8[],address[2])").unwrap();
        for run in 0..20 {
            let v = f.value(&t, run).unwrap();
            assert!(t.matches(&v), "{v:?}");
        }
    }
}
