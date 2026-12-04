//! Human-friendly calls: `"add(10)"`, `"bob: reset()"`, decoded results,
//! events and revert reasons.

use alloy_dyn_abi::{DynSolType, DynSolValue, EventExt, FunctionExt, JsonAbiExt, Specifier};
use alloy_json_abi::{Function, JsonAbi};
use alloy_primitives::{Address, U256};
use anyhow::{Context, Result, anyhow, bail};

/// Named test accounts. Their addresses are small numbers so the same
/// value is a valid Ethereum address and a valid Starknet address.
pub const ACCOUNTS: &[(&str, u128)] = &[("alice", 0xA11CE), ("bob", 0xB0B), ("carol", 0xCA401), ("dave", 0xDA5E)];

pub fn account(name: &str) -> Result<u128> {
    if let Some(hex) = name.strip_prefix("0x") {
        return u128::from_str_radix(hex, 16).map_err(|_| anyhow!("bad account address `{name}`"));
    }
    ACCOUNTS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, a)| *a)
        .ok_or_else(|| anyhow!("unknown account `{name}`; use one of alice, bob, carol, dave or a 0x address"))
}

fn account_name(a: &Address) -> Option<&'static str> {
    let v = U256::from_be_slice(a.as_slice());
    ACCOUNTS.iter().find(|(_, x)| U256::from(*x) == v).map(|(n, _)| *n)
}

pub struct Call {
    pub from: String,
    pub func: Function,
    pub calldata: Vec<u8>,
    /// As the user wrote it (without the sender prefix).
    pub text: String,
}

/// Split `a, (b, c), "d,e"` at top-level commas.
fn split_args(s: &str) -> Vec<String> {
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

fn coerce(ty: &DynSolType, s: &str) -> Result<DynSolValue> {
    // Account names are accepted wherever an address is expected.
    if *ty == DynSolType::Address {
        if let Ok(a) = account(s) {
            return Ok(DynSolValue::Address(Address::from_word(U256::from(a).into())));
        }
    }
    ty.coerce_str(s.trim_matches('"')).map_err(|e| anyhow!("`{s}` is not a valid {ty}: {e}"))
}

/// Parse `"[sender:] name(arg, ...)"` against the ABI.
pub fn parse_call(abi: &JsonAbi, input: &str, default_from: &str) -> Result<Call> {
    let (from, text) = match input.split_once(':') {
        Some((who, rest)) if !who.contains('(') => (who.trim().to_string(), rest.trim().to_string()),
        _ => (default_from.to_string(), input.trim().to_string()),
    };
    let open = text.find('(').ok_or_else(|| anyhow!("expected a call like `name(args)`, got `{text}`"))?;
    if !text.ends_with(')') {
        bail!("expected a call like `name(args)`, got `{text}`");
    }
    let name = &text[..open];
    let args = split_args(&text[open + 1..text.len() - 1]);
    let candidates = abi.functions.get(name).with_context(|| {
        let names: Vec<_> = abi.functions.keys().map(String::as_str).collect();
        format!("no function `{name}`; available: {}", names.join(", "))
    })?;
    let mut last_err = None;
    for f in candidates.iter().filter(|f| f.inputs.len() == args.len()) {
        let values: Result<Vec<_>> = f
            .inputs
            .iter()
            .zip(&args)
            .map(|(p, a)| coerce(&p.resolve().map_err(|e| anyhow!("{e}"))?, a))
            .collect();
        match values.and_then(|v| f.abi_encode_input(&v).map_err(|e| anyhow!("{e}"))) {
            Ok(calldata) => return Ok(Call { from, func: f.clone(), calldata, text }),
            Err(e) => last_err = Some(e),
        }
    }
    Err(last_err.unwrap_or_else(|| {
        let sigs: Vec<_> = candidates.iter().map(|f| f.signature()).collect();
        anyhow!("`{name}` takes {}; got {} argument(s)", sigs.join(" or "), args.len())
    }))
}

/// ABI-encode constructor arguments from `"5, alice"`.
pub fn constructor_args(abi: &JsonAbi, args: &str) -> Result<Vec<u8>> {
    let inputs = abi.constructor.as_ref().map(|c| c.inputs.clone()).unwrap_or_default();
    let parts = split_args(args);
    if parts.len() != inputs.len() {
        let tys: Vec<_> = inputs.iter().map(|p| p.ty.clone()).collect();
        bail!("constructor takes ({}); pass them with --args", tys.join(", "));
    }
    let values = inputs
        .iter()
        .zip(&parts)
        .map(|(p, a)| coerce(&p.resolve().map_err(|e| anyhow!("{e}"))?, a))
        .collect::<Result<Vec<_>>>()?;
    Ok(DynSolValue::Tuple(values).abi_encode_params())
}

pub fn fmt_value(v: &DynSolValue) -> String {
    match v {
        DynSolValue::Address(a) if a.is_zero() => "address(0)".into(),
        DynSolValue::Address(a) => account_name(a).map(String::from).unwrap_or_else(|| a.to_checksum(None)),
        DynSolValue::Uint(u, _) => u.to_string(),
        DynSolValue::Int(i, _) => i.to_string(),
        DynSolValue::Bool(b) => b.to_string(),
        DynSolValue::String(s) => format!("{s:?}"),
        DynSolValue::Bytes(b) => format!("0x{}", hex(b)),
        DynSolValue::FixedBytes(w, n) => format!("0x{}", hex(&w[..*n])),
        DynSolValue::Tuple(vs) | DynSolValue::Array(vs) | DynSolValue::FixedArray(vs) => {
            let inner: Vec<_> = vs.iter().map(fmt_value).collect();
            if matches!(v, DynSolValue::Tuple(_)) { format!("({})", inner.join(", ")) } else { format!("[{}]", inner.join(", ")) }
        }
        other => format!("{other:?}"),
    }
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Decoded return values, or raw hex if they do not decode.
pub fn fmt_return(f: &Function, data: &[u8]) -> String {
    if f.outputs.is_empty() && data.is_empty() {
        return "()".into();
    }
    match f.abi_decode_output(data) {
        Ok(vs) => format!("({})", vs.iter().map(fmt_value).collect::<Vec<_>>().join(", ")),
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

/// Revert data as `Error("...")`, `Panic(0x11: arithmetic overflow)` or a
/// custom error from the ABI.
pub fn fmt_revert(abi: &JsonAbi, data: &[u8]) -> String {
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
        for e in abi.errors() {
            if e.selector().as_slice() == sel {
                if let Ok(vs) = e.abi_decode_input(rest) {
                    let args: Vec<_> = vs.iter().map(fmt_value).collect();
                    return format!("{}({})", e.name, args.join(", "));
                }
            }
        }
    }
    format!("revert 0x{}", hex(data))
}

/// An event as `Name(arg, ...)`, or raw topics/data if not in the ABI.
pub fn fmt_event(abi: &JsonAbi, topics: &[[u8; 32]], data: &[u8]) -> String {
    if let Some(t0) = topics.first() {
        for ev in abi.events() {
            if ev.selector().0 == *t0 {
                let topics: Vec<_> = topics.iter().map(|t| alloy_primitives::B256::from(*t)).collect();
                if let Ok(d) = ev.decode_log_parts(topics.iter().copied(), data) {
                    let (mut idx, mut body) = (d.indexed.into_iter(), d.body.into_iter());
                    let args: Vec<String> = ev
                        .inputs
                        .iter()
                        .map(|p| {
                            let v = if p.indexed { idx.next() } else { body.next() };
                            format!("{}: {}", p.name, v.as_ref().map(fmt_value).unwrap_or_default())
                        })
                        .collect();
                    return format!("{}({})", ev.name, args.join(", "));
                }
            }
        }
    }
    format!("log(topics: {}, data: 0x{})", topics.len(), hex(data))
}
