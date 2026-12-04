//! Human-friendly calls: `"add(10)"`, `"transfer(bob, 100)"`, decoded
//! results, events and revert reasons. Names (accounts and deployed
//! instances) are accepted wherever an address is expected, and addresses
//! are printed back as names.

use alloy_dyn_abi::{DynSolType, DynSolValue, EventExt, FunctionExt, JsonAbiExt, Specifier};
use alloy_json_abi::{Function, JsonAbi};
use alloy_primitives::{Address, U256};
use anyhow::{Result, anyhow, bail};

/// Named test accounts. Their addresses are small numbers, so the same
/// value is a valid Ethereum address and a valid Starknet address.
pub const ACCOUNTS: &[(&str, u128)] = &[("alice", 0xA11CE), ("bob", 0xB0B), ("carol", 0xCA401), ("dave", 0xDA5E)];

/// Name <-> 160-bit address table: the test accounts plus deployed instances.
#[derive(Clone)]
pub struct Names {
    entries: Vec<(String, Address)>,
}

impl Default for Names {
    fn default() -> Self {
        Names { entries: ACCOUNTS.iter().map(|(n, a)| (n.to_string(), small(*a))).collect() }
    }
}

fn small(v: u128) -> Address {
    Address::from_word(U256::from(v).into())
}

impl Names {
    pub fn add(&mut self, name: &str, a: Address) {
        self.entries.push((name.to_string(), a));
    }

    pub fn contains(&self, name: &str) -> bool {
        self.entries.iter().any(|(n, _)| n == name)
    }

    /// Address of a name or a `0x` literal.
    pub fn get(&self, name: &str) -> Result<Address> {
        if let Some(hex) = name.strip_prefix("0x") {
            let v = U256::from_str_radix(hex, 16).map_err(|_| anyhow!("bad address `{name}`"))?;
            if v.bit_len() > 160 {
                bail!("address `{name}` is longer than 160 bits");
            }
            return Ok(Address::from_word(v.into()));
        }
        self.entries.iter().find(|(n, _)| n == name).map(|(_, a)| *a).ok_or_else(|| {
            let known: Vec<_> = self.entries.iter().map(|(n, _)| n.as_str()).collect();
            anyhow!("unknown name `{name}`; known: {} (or a 0x address)", known.join(", "))
        })
    }

    /// Starknet address of an account name: test accounts live at their own number.
    pub fn account(&self, name: &str) -> Result<u128> {
        if !name.starts_with("0x") && !ACCOUNTS.iter().any(|(n, _)| *n == name) && self.contains(name) {
            bail!("`{name}` is a contract; calls are sent from accounts (alice, bob, carol, dave or 0x...)");
        }
        let a = self.get(name)?;
        let v = U256::from_be_slice(a.as_slice());
        v.try_into().map_err(|_| anyhow!("account `{name}` must fit in 128 bits in the local runner"))
    }

    pub fn name_of(&self, a: &Address) -> Option<&str> {
        self.entries.iter().find(|(_, x)| x == a).map(|(n, _)| n.as_str())
    }
}

pub struct Call {
    pub func: Function,
    pub calldata: Vec<u8>,
}

/// Split `a, (b, c), "d,e"` at top-level commas.
pub fn split_args(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let (mut depth, mut quote, mut cur) = (0i32, false, String::new());
    for c in s.chars() {
        match c {
            '"' => quote = !quote,
            '(' | '[' if !quote => depth += 1,
            ')' | ']' if !quote => depth -= 1,
            ',' if depth == 0 && !quote => {
                out.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

fn coerce(ty: &DynSolType, s: &str, names: &Names) -> Result<DynSolValue> {
    if *ty == DynSolType::Address {
        return Ok(DynSolValue::Address(names.get(s)?));
    }
    ty.coerce_str(s.trim_matches('"')).map_err(|e| anyhow!("`{s}` is not a valid {ty}: {e}"))
}

/// Split `name(args)` into the name and its argument list.
pub fn split_call(text: &str) -> Result<(&str, Vec<String>)> {
    let open = text.find('(').ok_or_else(|| anyhow!("expected a call like `name(args)`, got `{text}`"))?;
    if !text.ends_with(')') {
        bail!("expected a call like `name(args)`, got `{text}`");
    }
    Ok((text[..open].trim(), split_args(&text[open + 1..text.len() - 1])))
}

/// Encode `name(arg, ...)` against the ABI, choosing the overload that fits.
pub fn encode_call(abi: &JsonAbi, text: &str, names: &Names) -> Result<Call> {
    let (name, args) = split_call(text)?;
    let candidates = abi.functions.get(name).ok_or_else(|| {
        let names: Vec<_> = abi.functions.keys().map(String::as_str).collect();
        anyhow!("no function `{name}`; available: {}", names.join(", "))
    })?;
    let mut last_err = None;
    for f in candidates.iter().filter(|f| f.inputs.len() == args.len()) {
        let values: Result<Vec<_>> = f
            .inputs
            .iter()
            .zip(&args)
            .map(|(p, a)| coerce(&p.resolve().map_err(|e| anyhow!("{e}"))?, a, names))
            .collect();
        match values.and_then(|v| f.abi_encode_input(&v).map_err(|e| anyhow!("{e}"))) {
            Ok(calldata) => return Ok(Call { func: f.clone(), calldata }),
            Err(e) => last_err = Some(e),
        }
    }
    Err(last_err.unwrap_or_else(|| {
        let sigs: Vec<_> = candidates.iter().map(|f| f.signature()).collect();
        anyhow!("`{name}` takes {}; got {} argument(s)", sigs.join(" or "), args.len())
    }))
}

/// ABI-encode constructor arguments from `"5, alice"`.
pub fn constructor_args(abi: &JsonAbi, args: &str, names: &Names) -> Result<Vec<u8>> {
    let inputs = abi.constructor.as_ref().map(|c| c.inputs.clone()).unwrap_or_default();
    let parts = split_args(args);
    if parts.len() != inputs.len() {
        let tys: Vec<_> = inputs.iter().map(|p| p.ty.clone()).collect();
        bail!("the constructor takes ({}), got {} argument(s)", tys.join(", "), parts.len());
    }
    let values = inputs
        .iter()
        .zip(&parts)
        .map(|(p, a)| coerce(&p.resolve().map_err(|e| anyhow!("{e}"))?, a, names))
        .collect::<Result<Vec<_>>>()?;
    Ok(DynSolValue::Tuple(values).abi_encode_params())
}

pub fn fmt_value(v: &DynSolValue, names: &Names) -> String {
    match v {
        DynSolValue::Address(a) if a.is_zero() => "address(0)".into(),
        DynSolValue::Address(a) => names.name_of(a).map(String::from).unwrap_or_else(|| a.to_checksum(None)),
        DynSolValue::Uint(u, _) => u.to_string(),
        DynSolValue::Int(i, _) => i.to_string(),
        DynSolValue::Bool(b) => b.to_string(),
        DynSolValue::String(s) => format!("{s:?}"),
        DynSolValue::Bytes(b) => format!("0x{}", hex(b)),
        DynSolValue::FixedBytes(w, n) => format!("0x{}", hex(&w[..*n])),
        DynSolValue::Tuple(vs) | DynSolValue::Array(vs) | DynSolValue::FixedArray(vs) => {
            let inner: Vec<_> = vs.iter().map(|v| fmt_value(v, names)).collect();
            if matches!(v, DynSolValue::Tuple(_)) { format!("({})", inner.join(", ")) } else { format!("[{}]", inner.join(", ")) }
        }
        other => format!("{other:?}"),
    }
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Decoded return values, or raw hex if they do not decode.
pub fn fmt_return(f: &Function, data: &[u8], names: &Names) -> String {
    if f.outputs.is_empty() && data.is_empty() {
        return "()".into();
    }
    match f.abi_decode_output(data) {
        Ok(vs) => format!("({})", vs.iter().map(|v| fmt_value(v, names)).collect::<Vec<_>>().join(", ")),
        Err(_) => format!("0x{}", hex(data)),
    }
}

fn panic_reason(code: &U256) -> &'static str {
    match code.to::<u64>() {
        0x01 => "assertion failed",
        0x11 => "arithmetic overflow or underflow",
        0x12 => "division or modulo by zero",
        0x21 => "invalid enum value",
        0x22 => "invalid storage byte array",
        0x31 => "pop on empty array",
        0x32 => "array index out of bounds",
        0x41 => "out of memory",
        0x51 => "call to zero-initialized function",
        _ => "unknown panic code",
    }
}

/// Revert data as `Error("...")`, `Panic(0x11: ...)` or a custom error from
/// any of the ABIs (errors bubble up from called contracts).
pub fn fmt_revert(abis: &[&JsonAbi], data: &[u8], names: &Names) -> String {
    if data.is_empty() {
        return "revert (no data)".into();
    }
    if data.len() >= 4 {
        let (sel, rest) = data.split_at(4);
        if sel == [0x08, 0xc3, 0x79, 0xa0] {
            if let Ok(DynSolValue::String(s)) = DynSolType::String.abi_decode(rest) {
                return format!("Error({s:?})");
            }
        }
        if sel == [0x4e, 0x48, 0x7b, 0x71] {
            if let Ok(DynSolValue::Uint(code, _)) = DynSolType::Uint(256).abi_decode(rest) {
                return format!("Panic({code:#x}: {})", panic_reason(&code));
            }
        }
        for abi in abis {
            for e in abi.errors() {
                if e.selector().as_slice() == sel {
                    if let Ok(vs) = e.abi_decode_input(rest) {
                        let args: Vec<_> = vs.iter().map(|v| fmt_value(v, names)).collect();
                        return format!("{}({})", e.name, args.join(", "));
                    }
                }
            }
        }
    }
    format!("revert 0x{}", hex(data))
}

/// An event as `Name(arg: value, ...)`, or raw topics/data if no ABI knows it.
pub fn fmt_event(abis: &[&JsonAbi], topics: &[[u8; 32]], data: &[u8], names: &Names) -> String {
    if let Some(t0) = topics.first() {
        for abi in abis {
            for ev in abi.events() {
                if ev.selector().0 != *t0 {
                    continue;
                }
                let topics: Vec<_> = topics.iter().map(|t| alloy_primitives::B256::from(*t)).collect();
                if let Ok(d) = ev.decode_log_parts(topics.iter().copied(), data) {
                    let (mut idx, mut body) = (d.indexed.into_iter(), d.body.into_iter());
                    let args: Vec<String> = ev
                        .inputs
                        .iter()
                        .map(|p| {
                            let v = if p.indexed { idx.next() } else { body.next() };
                            format!("{}: {}", p.name, v.as_ref().map(|v| fmt_value(v, names)).unwrap_or_default())
                        })
                        .collect();
                    return format!("{}({})", ev.name, args.join(", "));
                }
            }
        }
    }
    format!("log(topics: {}, data: 0x{})", topics.len(), hex(data))
}
