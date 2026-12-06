//! Typed Starknet ABI: one Cairo entry point per Solidity external
//! function, generated from solc's JSON ABI.
//!
//! `transfer(address,uint256) returns (bool)` becomes the Starknet entry
//! point `transfer(to: ContractAddress, amount: u256) -> bool`. In Cairo the
//! entry point takes and returns raw felts (rt::abi::Rest) and makes one
//! library call to the shared class HdAbi (declared once per network,
//! registered as 'hd.abi'), passing its selector and packed type
//! descriptors of its parameters and results. HdAbi ABI-encodes the
//! arguments, runs them through the contract's own `__evm_call` (or
//! `__evm_staticcall` for views) by library call, so the caller stays the
//! caller, and decodes the return data. So the contract carries no codec,
//! only one small wrapper per function. The class ABI then gets the typed
//! signatures (patch_abi), the same entries the Cairo compiler would write
//! for typed parameters. The wrappers sit outside the lowering: the
//! lowered runtime object is the same with or without them, so the proofs
//! about it are unaffected.
//!
//! Types: uintN -> u8..u128 (the smallest that holds N bits) or u256; intN ->
//! i8..i128, int136..int256 -> u256 (two's complement); bool; address ->
//! ContractAddress as an argument (its alias, as msg.sender sees it) and
//! EthAddress as a result (the 160-bit address); bytes32 -> u256, bytesN
//! (N < 32) -> felt252 (the N bytes as an integer); bytes, string ->
//! ByteArray; T[] and T[k] -> Array<T>; structs -> ABI structs (`<Name>Out`
//! as a result with addresses). View and pure functions take
//! `self: @ContractState` and run as a static call. Payable functions run
//! with msg.value 0 (send value through `__evm_call_value`).
//!
//! Names: Solidity names in snake_case (`balanceOf` -> `balance_of`). An
//! overloaded function gets its parameter types appended
//! (`safe_transfer_from_address_address_uint256_bytes`), and a name that
//! still collides gets its 4-byte selector (`f_0x12345678`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use alloy_primitives::keccak256;
use anyhow::{Result, bail};
use serde_json::{Value, json};

/// A Solidity ABI type.
#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Uint(u32),
    Int(u32),
    Bool,
    Address,
    FixedBytes(u32),
    Bytes,
    String,
    Array(Box<Ty>),
    FixedArray(Box<Ty>, usize),
    /// A struct: Cairo name and fields.
    Struct(String, Vec<(String, Ty)>),
}

impl Ty {
    fn has_address(&self) -> bool {
        match self {
            Ty::Address => true,
            Ty::Array(t) | Ty::FixedArray(t, _) => t.has_address(),
            Ty::Struct(_, fs) => fs.iter().any(|(_, t)| t.has_address()),
            _ => false,
        }
    }

    /// The type's name in a Starknet ABI (Sierra class `abi`).
    fn abi_name(&self, module: &str) -> String {
        self.abi_name_dir(module, false)
    }

    /// `abi_name` of a result (see `cairo_out`).
    fn abi_name_out(&self, module: &str) -> String {
        self.abi_name_dir(module, true)
    }

    fn abi_name_dir(&self, module: &str, out: bool) -> String {
        match self {
            Ty::Address if out => "core::starknet::eth_address::EthAddress".into(),
            Ty::Array(t) | Ty::FixedArray(t, _) => format!("core::array::Array::<{}>", t.abi_name_dir(module, out)),
            Ty::Struct(n, _) if out && self.has_address() => format!("{module}::{n}Out"),
            Ty::Uint(n) => format!("core::integer::{}", uint_ty(*n)),
            Ty::Int(n) if *n > 128 => "core::integer::u256".into(),
            Ty::Int(n) => format!("core::integer::{}", int_ty(*n)),
            Ty::Bool => "core::bool".into(),
            Ty::Address => "core::starknet::contract_address::ContractAddress".into(),
            Ty::FixedBytes(32) => "core::integer::u256".into(),
            Ty::FixedBytes(_) => "core::felt252".into(),
            Ty::Bytes | Ty::String => "core::byte_array::ByteArray".into(),
            Ty::Struct(n, _) => format!("{module}::{n}"),
        }
    }

    /// The static fast path's ops for this type (rt::abi, "the static
    /// fast path"), or false if the type is dynamic.
    fn fast_ops(&self, ops: &mut Vec<u8>) -> bool {
        match self {
            Ty::Uint(n) => ops.push(if *n > 128 { 2 } else { 1 }),
            Ty::Int(n) => ops.push(if *n > 128 { 2 } else { 3 }),
            Ty::FixedBytes(32) => ops.push(2),
            Ty::Bool => ops.push(1),
            Ty::Address => ops.push(5),
            // bytesN, N < 32: through HdAbi (shifting it here costs class size).
            Ty::FixedBytes(_) => return false,
            Ty::FixedArray(t, k) => {
                if *k == 0 || *k > 255 {
                    return false;
                }
                ops.extend([7, (*k & 15) as u8, (*k >> 4) as u8]);
                for _ in 0..*k {
                    if !t.fast_ops(ops) {
                        return false;
                    }
                }
            }
            Ty::Struct(_, fs) => {
                for (_, f) in fs {
                    if !f.fast_ops(ops) {
                        return false;
                    }
                }
            }
            Ty::Bytes | Ty::String | Ty::Array(_) => return false,
        }
        true
    }

    /// The codec's type descriptor (rt::abi, "the codec"). An address is
    /// `[3]` for address mode 0 and `[8 + mode]` otherwise (`addr`, the
    /// contract's mode: hd_check::config::Addresses::mode), so the shared
    /// codec maps address arguments as the contract would.
    fn desc(&self, d: &mut Vec<String>, addr: u8) {
        let mut put = |v: usize| d.push(v.to_string());
        match self {
            Ty::Uint(n) => {
                put(0);
                put(*n as usize / 8)
            }
            Ty::Int(n) => {
                put(1);
                put(*n as usize / 8)
            }
            Ty::Bool => put(2),
            Ty::Address => put(if addr == 0 { 3 } else { 8 + addr as usize }),
            Ty::FixedBytes(n) => {
                put(4);
                put(*n as usize)
            }
            Ty::Bytes | Ty::String => put(5),
            Ty::Array(t) => {
                put(6);
                t.desc(d, addr)
            }
            Ty::FixedArray(t, k) => {
                put(7);
                put(*k);
                t.desc(d, addr)
            }
            Ty::Struct(_, fs) => {
                put(8);
                put(fs.len());
                for (_, f) in fs {
                    f.desc(d, addr);
                }
            }
        }
    }

    /// Short name for overload suffixes.
    fn tag(&self) -> String {
        match self {
            Ty::Uint(n) => format!("uint{n}"),
            Ty::Int(n) => format!("int{n}"),
            Ty::Bool => "bool".into(),
            Ty::Address => "address".into(),
            Ty::FixedBytes(n) => format!("bytes{n}"),
            Ty::Bytes => "bytes".into(),
            Ty::String => "string".into(),
            Ty::Array(t) => format!("{}_array", t.tag()),
            Ty::FixedArray(t, k) => format!("{}_array{k}", t.tag()),
            Ty::Struct(n, _) => snake(n),
        }
    }
}

fn uint_ty(n: u32) -> &'static str {
    match n {
        0..=8 => "u8",
        9..=16 => "u16",
        17..=32 => "u32",
        33..=64 => "u64",
        65..=128 => "u128",
        _ => "u256",
    }
}

fn int_ty(n: u32) -> &'static str {
    match n {
        0..=8 => "i8",
        9..=16 => "i16",
        17..=32 => "i32",
        33..=64 => "i64",
        65..=128 => "i128",
        _ => "u256",
    }
}

const KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "implicits", "let", "loop", "match",
    "mod", "mut", "nopanic", "of", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "type", "use", "while",
    "in", "macro", "crate", "do", "dyn", "for", "move", "try", "typeof", "unsafe", "where", "with", "yield", "Self",
];

/// Cairo snake_case: `balanceOf` -> `balance_of`, `DOMAIN_SEPARATOR` ->
/// `domain_separator`, `getERC20Balance` -> `get_erc20_balance`.
pub fn snake(name: &str) -> String {
    let cs: Vec<char> = name.chars().collect();
    let mut out = String::new();
    for (i, &c) in cs.iter().enumerate() {
        if c == '$' {
            out.push_str("_s");
            continue;
        }
        if c.is_ascii_uppercase() {
            let prev = if i > 0 { Some(cs[i - 1]) } else { None };
            let next = cs.get(i + 1).copied();
            let boundary = match prev {
                Some(p) if p.is_ascii_lowercase() || p.is_ascii_digit() => true,
                Some(p) if p.is_ascii_uppercase() => next.is_some_and(|n| n.is_ascii_lowercase()),
                _ => false,
            };
            if boundary && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// A valid Cairo identifier for `s` (not a keyword, not reserved).
fn ident(s: &str) -> String {
    let mut s = s.to_string();
    if KEYWORDS.contains(&s.as_str()) {
        s.push('_');
    }
    s
}

/// One parsed ABI parameter.
struct Param {
    name: String,
    ty: Ty,
}

/// Parse solc ABI parameter types, collecting the structs they use.
struct Parser {
    structs: BTreeMap<String, Vec<(String, Ty)>>,
    /// Solidity struct path -> Cairo name.
    names: BTreeMap<String, String>,
}

const RESERVED_TYPES: &[&str] =
    &["Storage", "ContractState", "Event", "ContractAddress", "ByteArray", "Array", "Span", "Option", "Result", "Felt252Dict", "Box", "Nullable"];

impl Parser {
    fn param(&mut self, p: &Value) -> Result<Ty> {
        let ty = p["type"].as_str().unwrap_or_default();
        let internal = p["internalType"].as_str().unwrap_or_default();
        self.ty(ty, internal, p)
    }

    fn ty(&mut self, ty: &str, internal: &str, p: &Value) -> Result<Ty> {
        if let Some(inner) = ty.strip_suffix(']') {
            let open = inner.rfind('[').unwrap_or(0);
            let (base, size) = (&inner[..open], &inner[open + 1..]);
            let ibase = internal.rfind('[').map(|i| &internal[..i]).unwrap_or(internal);
            let t = Box::new(self.ty(base, ibase, p)?);
            return Ok(if size.is_empty() { Ty::Array(t) } else { Ty::FixedArray(t, size.parse()?) });
        }
        Ok(match ty {
            "bool" => Ty::Bool,
            "address" => Ty::Address,
            "string" => Ty::String,
            "bytes" => Ty::Bytes,
            "tuple" => {
                let path = internal.strip_prefix("struct ").unwrap_or(internal).to_string();
                let mut fields = Vec::new();
                let mut seen = BTreeSet::new();
                for (i, c) in p["components"].as_array().map(Vec::as_slice).unwrap_or_default().iter().enumerate() {
                    let n = c["name"].as_str().filter(|n| !n.is_empty()).map(|n| ident(&snake(n))).unwrap_or_else(|| format!("field{i}"));
                    let n = if seen.insert(n.clone()) { n } else { format!("{n}_{i}") };
                    fields.push((n, self.param(c)?));
                }
                let name = self.struct_name(&path);
                self.structs.entry(name.clone()).or_insert_with(|| fields.clone());
                Ty::Struct(name, fields)
            }
            t => {
                if let Some(n) = t.strip_prefix("uint") {
                    Ty::Uint(if n.is_empty() { 256 } else { n.parse()? })
                } else if let Some(n) = t.strip_prefix("int") {
                    Ty::Int(if n.is_empty() { 256 } else { n.parse()? })
                } else if let Some(n) = t.strip_prefix("bytes") {
                    Ty::FixedBytes(n.parse()?)
                } else {
                    bail!("type `{t}` has no typed Starknet form")
                }
            }
        })
    }

    /// `Governor.ProposalCore` -> `ProposalCore`, or the full path if two
    /// structs share a last name.
    fn struct_name(&mut self, path: &str) -> String {
        if let Some(n) = self.names.get(path) {
            return n.clone();
        }
        let last = path.rsplit('.').next().unwrap_or(path);
        let mut n: String = last.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
        if self.names.values().any(|v| *v == n) || RESERVED_TYPES.contains(&n.as_str()) || n.is_empty() {
            n = path.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
            while self.names.values().any(|v| *v == n) || RESERVED_TYPES.contains(&n.as_str()) {
                n.push('_');
            }
        }
        self.names.insert(path.to_string(), n.clone());
        n
    }

    fn params(&mut self, v: &Value) -> Result<Vec<Param>> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (i, p) in v.as_array().map(Vec::as_slice).unwrap_or_default().iter().enumerate() {
            let n = p["name"].as_str().filter(|n| !n.is_empty()).map(|n| ident(&snake(n))).unwrap_or_else(|| format!("arg{i}"));
            // Names starting with `__` are the wrapper's own.
            let n = n.trim_start_matches("__").to_string();
            let n = if n.is_empty() || !seen.insert(n.clone()) { format!("arg{i}") } else { n };
            seen.insert(n.clone());
            out.push(Param { name: n, ty: self.param(p)? });
        }
        Ok(out)
    }
}

/// A function the typed ABI leaves out, and why.
pub struct Skipped {
    pub signature: String,
    pub reason: String,
}

/// One typed entry point.
pub struct TypedFn {
    pub name: String,
    /// The Solidity function selector (the dispatcher's case).
    pub sel: u32,
    /// Static signature: encoded and decoded in the contract (`__hd_fast`),
    /// not by HdAbi.
    pub fast: bool,
    /// The Cairo entry point (raw felts in and out, see the module doc).
    pub external: String,
    /// Its typed ABI entry, then the type definitions it needs (patch_abi).
    pub abi: Vec<Value>,
}

/// The typed entry points of one contract.
#[derive(Default)]
pub struct Typed {
    pub functions: Vec<TypedFn>,
    /// The typed constructor's branch: read `[registry, args...]` from
    /// `__d`, initialize, and run the constructor with the ABI-encoded
    /// Solidity arguments.
    pub ctor: String,
    /// Constructor ABI entry and type definitions it needs (Sierra `abi`).
    pub ctor_abi: Vec<Value>,
    /// (Cairo name, Solidity signature) of each entry point, in order.
    pub entries: Vec<(String, String)>,
    pub skipped: Vec<Skipped>,
}

/// Entry point names of the class itself: a Solidity function never takes them.
const RESERVED: &[&str] = &[
    "constructor",
    "__evm_call",
    "__evm_call_value",
    "__evm_delegatecall",
    "__evm_staticcall",
    "__hd_init",
    "__hd_immutable",
    "__hd_name",
    "__hd_alias",
    "__hd_sload",
    "__hd_run",
    "__hd_typed",
    "__hd_ctor_args",
    "__hd_ctor",
    "__hd_part",
    "run_constructor",
    "start_constructor",
    "route",
    "part_class",
];

fn signature(name: &str, inputs: &Value) -> String {
    fn canon(p: &Value) -> String {
        let ty = p["type"].as_str().unwrap_or_default();
        match ty.strip_prefix("tuple") {
            Some(suffix) => {
                let inner: Vec<String> = p["components"].as_array().map(|c| c.iter().map(canon).collect()).unwrap_or_default();
                format!("({}){suffix}", inner.join(","))
            }
            None => ty.to_string(),
        }
    }
    let tys: Vec<String> = inputs.as_array().map(|a| a.iter().map(canon).collect()).unwrap_or_default();
    format!("{name}({})", tys.join(","))
}

/// Generate the typed entry points of a contract from its solc ABI.
/// `module` is the Cairo path of the contract module (for ABI type names).
pub fn generate(abi: &Value, module: &str, addr: u8) -> Result<Typed> {
    let mut parser = Parser { structs: BTreeMap::new(), names: BTreeMap::new() };
    let items = abi.as_array().map(Vec::as_slice).unwrap_or_default();
    let mut out = Typed::default();

    // Names: snake case; overloads get their parameter types.
    let funcs: Vec<&Value> = items.iter().filter(|i| i["type"] == "function").collect();
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for f in &funcs {
        *count.entry(f["name"].as_str().unwrap_or_default().to_string()).or_default() += 1;
    }
    let mut used: BTreeSet<String> = RESERVED.iter().map(|s| s.to_string()).collect();
    for f in &funcs {
        let sol = f["name"].as_str().unwrap_or_default();
        let sig = signature(sol, &f["inputs"]);
        let (inputs, outputs) = match (parser.params(&f["inputs"]), parser.params(&f["outputs"])) {
            (Ok(i), Ok(o)) => (i, o),
            (Err(e), _) | (_, Err(e)) => {
                out.skipped.push(Skipped { signature: sig, reason: e.to_string() });
                continue;
            }
        };
        let mut name = ident(&snake(sol));
        if count[sol] > 1 {
            let tags: Vec<String> = inputs.iter().map(|p| p.ty.tag()).collect();
            name = if tags.is_empty() { name } else { format!("{name}_{}", tags.join("_")) };
        }
        if name.starts_with("__") || used.contains(&name) {
            let sel = &keccak256(sig.as_bytes())[..4];
            name = format!("{}_0x{}", name.trim_start_matches('_'), sel.iter().map(|b| format!("{b:02x}")).collect::<String>());
        }
        used.insert(name.clone());
        let view = matches!(f["stateMutability"].as_str(), Some("view" | "pure"));
        let sel = u32::from_be_bytes(keccak256(sig.as_bytes())[..4].try_into().unwrap());
        let mut f = function(&name, &sig, sel, view, &inputs, &outputs, addr);
        let mut defs = Vec::new();
        let ins: Vec<Value> = inputs
            .iter()
            .map(|p| {
                type_defs(&p.ty, module, &mut defs);
                json!({"name": p.name, "type": p.ty.abi_name(module)})
            })
            .collect();
        for p in &outputs {
            type_defs_dir(&p.ty, module, true, &mut defs);
        }
        let outs = match outputs.len() {
            0 => json!([]),
            1 => json!([{"type": outputs[0].ty.abi_name_out(module)}]),
            _ => json!([{"type": format!("({})", outputs.iter().map(|p| p.ty.abi_name_out(module)).collect::<Vec<_>>().join(", "))}]),
        };
        f.abi.push(json!({"type": "function", "name": name, "inputs": ins, "outputs": outs, "state_mutability": if view { "view" } else { "external" }}));
        f.abi.extend(defs);
        out.functions.push(f);
        out.entries.push((name, sig));
    }

    // Constructor.
    let ctor_inputs = items.iter().find(|i| i["type"] == "constructor").map(|c| c["inputs"].clone()).unwrap_or(json!([]));
    let inputs = parser.params(&ctor_inputs).map_err(|e| anyhow::anyhow!("constructor: {e}; set [abi] typed = false in hyperdrive.toml"))?;
    out.ctor = ctor(&inputs, addr);
    let mut abi_inputs = vec![json!({"name": "registry", "type": "core::starknet::contract_address::ContractAddress"})];
    let mut defs = Vec::new();
    for p in &inputs {
        abi_inputs.push(json!({"name": p.name, "type": p.ty.abi_name(module)}));
        type_defs(&p.ty, module, &mut defs);
    }
    out.ctor_abi.push(json!({"type": "constructor", "name": "constructor", "inputs": abi_inputs}));
    out.ctor_abi.extend(defs);

    Ok(out)
}

/// Sierra ABI definitions of the structs and enums `t` uses.
fn type_defs(t: &Ty, module: &str, defs: &mut Vec<Value>) {
    type_defs_dir(t, module, false, defs)
}

fn type_defs_dir(t: &Ty, module: &str, out: bool, defs: &mut Vec<Value>) {
    let mut add = |v: Value| {
        if !defs.iter().any(|d| d["name"] == v["name"]) {
            defs.push(v);
        }
    };
    match t {
        Ty::Uint(n) | Ty::Int(n) if *n > 128 => add(u256_def()),
        Ty::FixedBytes(32) => add(u256_def()),
        Ty::Bool => add(json!({"type": "enum", "name": "core::bool", "variants": [{"name": "False", "type": "()"}, {"name": "True", "type": "()"}]})),
        Ty::Bytes | Ty::String => add(json!({"type": "struct", "name": "core::byte_array::ByteArray", "members": [
            {"name": "data", "type": "core::array::Array::<core::bytes_31::bytes31>"},
            {"name": "pending_word", "type": "core::felt252"},
            {"name": "pending_word_len", "type": "core::internal::bounded_int::BoundedInt::<0, 30>"}]})),
        Ty::Address if out => add(json!({"type": "struct", "name": "core::starknet::eth_address::EthAddress", "members": [{"name": "address", "type": "core::felt252"}]})),
        Ty::Array(e) | Ty::FixedArray(e, _) => type_defs_dir(e, module, out, defs),
        Ty::Struct(_, fs) => {
            for (_, f) in fs {
                type_defs_dir(f, module, out, defs);
            }
            let members: Vec<Value> = fs.iter().map(|(n, f)| json!({"name": n, "type": f.abi_name_dir(module, out)})).collect();
            let v = json!({"type": "struct", "name": t.abi_name_dir(module, out), "members": members});
            if !defs.iter().any(|d| d["name"] == v["name"]) {
                defs.push(v);
            }
        }
        _ => {}
    }
}

fn u256_def() -> Value {
    json!({"type": "struct", "name": "core::integer::u256", "members": [{"name": "low", "type": "core::integer::u128"}, {"name": "high", "type": "core::integer::u128"}]})
}

/// Replace the constructor entry of a compiled class's ABI with the typed
/// one (the Cairo constructor reads its calldata itself: see rt::abi::Rest),
/// and so the entries of `function` items in `ctor_abi` (forwarding entry
/// points), adding the type definitions they need.
pub fn patch_abi(sierra_json: &str, ctor_abi: &[Value]) -> Result<String> {
    let mut class: Value = serde_json::from_str(sierra_json)?;
    let abi_text = class["abi"].as_str().map(String::from);
    let mut abi: Vec<Value> = match &abi_text {
        Some(t) => serde_json::from_str(t)?,
        None => class["abi"].as_array().cloned().unwrap_or_default(),
    };
    let Some((ctor, defs)) = ctor_abi.split_first() else { return Ok(sierra_json.to_string()) };
    // The Rest struct only described the raw calldata.
    abi.retain(|i| !(i["type"] == "struct" && i["name"].as_str().is_some_and(|n| n.ends_with("::rt::abi::Rest"))));
    let pos = abi.iter().position(|i| i["type"] == "constructor").unwrap_or(abi.len());
    for d in defs {
        if d["type"] == "function" {
            // A forwarding entry point: its typed signature.
            match abi.iter_mut().find(|i| i["type"] == "function" && i["name"] == d["name"]) {
                Some(f) => *f = d.clone(),
                None => abi.push(d.clone()),
            }
        } else if !abi.iter().any(|i| i["name"] == d["name"]) {
            abi.insert(pos.min(abi.len()), d.clone());
        }
    }
    match abi.iter_mut().find(|i| i["type"] == "constructor") {
        Some(c) => *c = ctor.clone(),
        None => abi.push(ctor.clone()),
    }
    class["abi"] = if abi_text.is_some() { Value::String(serde_json::to_string(&abi)?) } else { Value::Array(abi) };
    Ok(serde_json::to_string_pretty(&class)?)
}

/// The legacy (untyped) constructor ABI: `(registry, args, deferred)`.
pub fn legacy_ctor_abi() -> Vec<Value> {
    vec![
        json!({"type": "constructor", "name": "constructor", "inputs": [
            {"name": "registry", "type": "core::felt252"},
            {"name": "args", "type": "core::array::Span::<core::felt252>"},
            {"name": "deferred", "type": "core::bool"}]}),
        json!({"type": "struct", "name": "core::array::Span::<core::felt252>", "members": [{"name": "snapshot", "type": "@core::array::Array::<core::felt252>"}]}),
        json!({"type": "enum", "name": "core::bool", "variants": [{"name": "False", "type": "()"}, {"name": "True", "type": "()"}]}),
    ]
}

/// The packed descriptor of a parameter tuple (rt::abi, "the shared codec
/// class"), as a Cairo span expression: the value count and the values in
/// LEB128, 31 bytes per felt, byte i of a felt at bits 8i.
fn tuple_desc(ps: &[Param], addr: u8) -> String {
    let mut d = vec!["8".to_string(), ps.len().to_string()];
    for p in ps {
        p.ty.desc(&mut d, addr);
    }
    let mut bytes = Vec::new();
    let mut leb = |mut v: u64| loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            bytes.push(b);
            break;
        }
        bytes.push(b | 0x80);
    };
    leb(d.len() as u64);
    for v in &d {
        leb(v.parse().expect("descriptor value"));
    }
    let felts: Vec<String> = bytes
        .chunks(31)
        .map(|c| {
            let mut be = [0u8; 32];
            for (i, b) in c.iter().enumerate() {
                be[31 - i] = *b;
            }
            format!("{:#x}", alloy_primitives::U256::from_be_bytes(be))
        })
        .collect();
    format!("array![{}].span()", felts.join(", "))
}

/// The static fast path's descriptor of a parameter tuple: its ops packed
/// in a u128, first op lowest (rt::abi, "the static fast path"), and the
/// number of words it encodes to plus 2^32 times the number of Serde felts
/// it takes; None if a parameter is dynamic or the ops do not fit in 32
/// nibbles.
fn fast_desc(ps: &[Param]) -> Option<(u128, u128)> {
    let mut ops = Vec::new();
    let mut words = 0;
    for p in ps {
        if !p.ty.fast_ops(&mut ops) {
            return None;
        }
    }
    if ops.len() > 32 {
        return None;
    }
    let mut felts = 0;
    let mut i = 0;
    while i < ops.len() {
        felts += if ops[i] == 2 { 2 } else { 1 };
        if ops[i] == 7 {
            i += 3;
        } else {
            words += 1;
            i += 1;
        }
    }
    Some((ops.iter().rev().fold(0u128, |acc, &o| (acc << 4) | o as u128), words + (felts << 32)))
}

fn function(name: &str, sig: &str, sel: u32, view: bool, inputs: &[Param], outputs: &[Param], addr: u8) -> TypedFn {
    let selfp = if view { "self: @ContractState" } else { "ref self: ContractState" };
    let (body, fast) = match (fast_desc(inputs), fast_desc(outputs)) {
        // Static: encoded, run and decoded in this class (`__hd_fast`).
        (Some((i, sizes)), Some((o, _))) => {
            // Selector, calldata bytes, Serde felts (rt::abi::fast_calldata).
            let (words, felts) = (sizes & 0xffffffff, sizes >> 32);
            let head = sel as u128 + ((4 + 32 * words) << 32) + (felts << 64);
            (format!("__hd_fast({head:#x}, {i:#x}, {o:#x}, {view}, args)"), true)
        }
        // Dynamic: the codec in HdAbi.
        _ => (format!("rt::abi::typed(__hd_abi_class(), {sel:#x}, {view}, {}, {}, args)", tuple_desc(inputs, addr), tuple_desc(outputs, addr)), false),
    };
    let external = format!(
        "    /// Solidity `{sig}` (selector {sel:#010x}); typed in the class ABI.\n    #[external(v0)]\n    fn {name}({selfp}, args: rt::abi::Rest) -> rt::abi::Rest {{\n        {body}\n    }}\n\n"
    );
    TypedFn { name: name.to_string(), sel, fast, external, abi: Vec::new() }
}

fn ctor(inputs: &[Param], addr: u8) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "                let registry = *__d.pop_front().expect('hd: missing registry');");
    let _ = writeln!(s, "                let __value = rt::alias::init(registry, rt::alias::deployer(starknet::get_caller_address().into()));");
    let _ = writeln!(s, "                start_constructor(__value, rt::abi::typed_ctor(__hd_abi_class(), {}, __d));", tuple_desc(inputs, addr));
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snake_case() {
        assert_eq!(snake("balanceOf"), "balance_of");
        assert_eq!(snake("DOMAIN_SEPARATOR"), "domain_separator");
        assert_eq!(snake("getERC20Balance"), "get_erc20_balance");
        assert_eq!(snake("totalSupply"), "total_supply");
        assert_eq!(snake("name_"), "name_");
        assert_eq!(snake("ERC20"), "erc20");
    }

    #[test]
    fn overloads_get_type_suffixes() {
        let abi = json!([
            {"type": "function", "name": "safeTransferFrom", "stateMutability": "nonpayable",
             "inputs": [{"name": "from", "type": "address"}, {"name": "to", "type": "address"}, {"name": "id", "type": "uint256"}], "outputs": []},
            {"type": "function", "name": "safeTransferFrom", "stateMutability": "nonpayable",
             "inputs": [{"name": "from", "type": "address"}, {"name": "to", "type": "address"}, {"name": "id", "type": "uint256"}, {"name": "data", "type": "bytes"}], "outputs": []},
            {"type": "function", "name": "type", "stateMutability": "view", "inputs": [], "outputs": [{"name": "", "type": "uint8"}]},
        ]);
        let t = generate(&abi, "m::C", 1).unwrap();
        let names: Vec<&str> = t.entries.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["safe_transfer_from_address_address_uint256", "safe_transfer_from_address_address_uint256_bytes", "type_"]);
    }

    #[test]
    fn unsupported_types_are_skipped() {
        let abi = json!([{"type": "function", "name": "f", "stateMutability": "view",
            "inputs": [{"name": "g", "type": "function"}], "outputs": []}]);
        let t = generate(&abi, "m::C", 1).unwrap();
        assert!(t.entries.is_empty());
        assert_eq!(t.skipped[0].signature, "f(function)");
    }
}
