//! Human-friendly calls: `"add(10)"`, `"transfer(bob, 100)"`, decoded
//! results, events and revert reasons. Names (accounts and deployed
//! instances) are accepted wherever an address is expected, and addresses
//! are printed back as names.

use alloy_dyn_abi::{DynSolType, DynSolValue, EventExt, FunctionExt, JsonAbiExt, Specifier};
use alloy_json_abi::{Function, JsonAbi};
use alloy_primitives::{Address, U256};
use anyhow::{Result, anyhow, bail};
use starknet_types_core::felt::Felt;

/// Named test accounts. Their addresses are small numbers, so the same
/// value is a valid Ethereum address and a valid Starknet address.
pub const ACCOUNTS: &[(&str, u128)] = &[("alice", 0xA11CE), ("bob", 0xB0B), ("carol", 0xCA401), ("dave", 0xDA5E)];

/// Test accounts controlled by an Ethereum key: on Starknet they live at
/// their own number and claim their Ethereum address as alias (registry
/// `claim`), so `msg.sender` is the Ethereum address on both chains.
pub const ETH_ACCOUNTS: &[(&str, u128)] = &[("erin", 0xE41)];

/// Test accounts with a Starknet-sized address (above 2^160), as real
/// Starknet accounts have: contracts see them at their low 160 bits, which
/// the registry cannot map back, so only the runtime's transaction-account
/// rule recovers them (rt::alias::resolve_adapter, Registry.lean
/// `resolveTx`).
pub const STARK_ACCOUNTS: &[(&str, &str)] = &[("frank", "0x05a4c3e1f2b0d9c87e6f5a4b3c2d1e0f9a8b7c6d5e4f3a2b1c0d9e8f7a6b5c4d")];

/// Every named test account and its Starknet address.
pub fn all_accounts() -> Vec<(&'static str, Felt)> {
    let mut out: Vec<(&'static str, Felt)> = ACCOUNTS.iter().chain(ETH_ACCOUNTS).map(|(n, a)| (*n, Felt::from(*a))).collect();
    out.extend(STARK_ACCOUNTS.iter().map(|(n, a)| (*n, Felt::from_hex(a).expect("valid test address"))));
    out
}

/// The low 160 bits of a Starknet address, as contracts see an account.
pub fn low160(f: &Felt) -> Address {
    Address::from_slice(&f.to_bytes_be()[12..])
}

/// The deterministic test key of an Ethereum-key account.
pub fn eth_key(name: &str) -> k256::ecdsa::SigningKey {
    let secret = alloy_primitives::keccak256(format!("hyperdrive test account {name}"));
    k256::ecdsa::SigningKey::from_slice(secret.as_slice()).expect("valid test key")
}

pub fn eth_address(key: &k256::ecdsa::SigningKey) -> Address {
    let point = key.verifying_key().to_encoded_point(false);
    Address::from_slice(&alloy_primitives::keccak256(&point.as_bytes()[1..])[12..])
}

/// `personal_sign` of a Starknet address (32 big-endian bytes): (r, s, y_parity).
pub fn sign_claim(key: &k256::ecdsa::SigningKey, starknet: u128) -> ([u8; 32], [u8; 32], bool) {
    let mut msg = b"\x19Ethereum Signed Message:\n32".to_vec();
    msg.extend_from_slice(&U256::from(starknet).to_be_bytes::<32>());
    let hash = alloy_primitives::keccak256(&msg);
    let (sig, rec) = key.sign_prehash_recoverable(hash.as_slice()).expect("signing");
    let (r, s) = sig.split_bytes();
    (r.into(), s.into(), rec.is_y_odd())
}

/// Name <-> 160-bit address table: the test accounts plus deployed instances.
#[derive(Clone)]
pub struct Names {
    entries: Vec<(String, Address)>,
}

impl Default for Names {
    fn default() -> Self {
        let mut entries: Vec<_> = ACCOUNTS.iter().map(|(n, a)| (n.to_string(), small(*a))).collect();
        entries.extend(ETH_ACCOUNTS.iter().map(|(n, _)| (n.to_string(), eth_address(&eth_key(n)))));
        entries.extend(STARK_ACCOUNTS.iter().map(|(n, a)| (n.to_string(), low160(&Felt::from_hex(a).expect("valid test address")))));
        Names { entries }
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
    /// No names at all: addresses are `0x` literals (on a real network).
    pub fn empty() -> Self {
        Names { entries: Vec::new() }
    }

    pub fn get(&self, name: &str) -> Result<Address> {
        // Named first: `deploy` and `invoke` name Starknet addresses by
        // their literal, mapped to their aliases through the registry.
        if let Some((_, a)) = self.entries.iter().find(|(n, _)| n == name) {
            return Ok(*a);
        }
        if let Some(hex) = name.strip_prefix("0x") {
            let v = U256::from_str_radix(hex, 16).map_err(|_| anyhow!("bad address `{name}`"))?;
            if v.bit_len() > 160 {
                bail!("address `{name}` is longer than 160 bits");
            }
            return Ok(Address::from_word(v.into()));
        }
        self.entries.iter().find(|(n, _)| n == name).map(|(_, a)| *a).ok_or_else(|| {
            let known: Vec<_> = self.entries.iter().map(|(n, _)| n.as_str()).collect();
            let hint = suggest(name, known.iter().copied()).map(|s| format!("did you mean `{s}`? ")).unwrap_or_default();
            anyhow!("unknown name `{name}`; {hint}known: {} (or a 0x address)", known.join(", "))
        })
    }

    /// Starknet address of an account name: test accounts live at their own number.
    pub fn account(&self, name: &str) -> Result<Felt> {
        if let Some((_, sn)) = all_accounts().into_iter().find(|(n, _)| *n == name) {
            return Ok(sn);
        }
        if !name.starts_with("0x") && self.contains(name) {
            bail!("`{name}` is a contract; calls are sent from accounts (alice, bob, carol, dave, erin, frank or 0x...)");
        }
        let a = self.get(name)?;
        let v = U256::from_be_slice(a.as_slice());
        let v: u128 = v.try_into().map_err(|_| anyhow!("account `{name}` must fit in 128 bits in the local runner"))?;
        Ok(Felt::from(v))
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
    // Addresses inside arrays and tuples are names too (`[alice, 0x...]`,
    // `(bob, 5)`): split the literal and coerce each element.
    if has_address(ty) {
        let s = s.trim();
        let inner = |open: char, close: char| -> Result<Vec<String>> {
            let body = s.strip_prefix(open).and_then(|b| b.strip_suffix(close)).ok_or_else(|| anyhow!("`{s}` is not a valid {ty}: expected {open}...{close}"))?;
            Ok(split_args(body))
        };
        match ty {
            DynSolType::Array(t) => return Ok(DynSolValue::Array(inner('[', ']')?.iter().map(|x| coerce(t, x, names)).collect::<Result<_>>()?)),
            DynSolType::FixedArray(t, n) => {
                let xs = inner('[', ']')?;
                if xs.len() != *n {
                    bail!("`{s}` is not a valid {ty}: {} elements", xs.len());
                }
                return Ok(DynSolValue::FixedArray(xs.iter().map(|x| coerce(t, x, names)).collect::<Result<_>>()?));
            }
            DynSolType::Tuple(ts) => {
                let xs = inner('(', ')')?;
                if xs.len() != ts.len() {
                    bail!("`{s}` is not a valid {ty}: {} elements", xs.len());
                }
                return Ok(DynSolValue::Tuple(ts.iter().zip(&xs).map(|(t, x)| coerce(t, x, names)).collect::<Result<_>>()?));
            }
            _ => {}
        }
    }
    ty.coerce_str(s.trim_matches('"')).map_err(|e| anyhow!("`{s}` is not a valid {ty}: {e}"))
}

/// Does a value of `ty` hold an address anywhere?
fn has_address(ty: &DynSolType) -> bool {
    match ty {
        DynSolType::Address => true,
        DynSolType::Array(t) | DynSolType::FixedArray(t, _) => has_address(t),
        DynSolType::Tuple(ts) => ts.iter().any(has_address),
        _ => false,
    }
}

/// Every test account starts with this much value (100 ether), on both chains.
pub const FUNDING: u128 = 100_000_000_000_000_000_000;

/// Take the value out of `name{value: 1 ether}(args)`. Units: wei (default),
/// gwei, ether.
pub fn split_value(text: &str) -> Result<(String, U256)> {
    let (Some(open), Some(close)) = (text.find('{'), text.find('}')) else { return Ok((text.to_string(), U256::ZERO)) };
    if close < open || text[..open].contains('(') {
        return Ok((text.to_string(), U256::ZERO));
    }
    let inner = text[open + 1..close].trim();
    let amount = inner.strip_prefix("value").map(str::trim_start).and_then(|r| r.strip_prefix(':')).map(str::trim);
    let amount = amount.ok_or_else(|| anyhow!("expected `{{value: <amount>}}`, got `{{{inner}}}`"))?;
    let (num, unit) = amount.split_once(' ').map(|(n, u)| (n.trim(), u.trim())).unwrap_or((amount, "wei"));
    let scale = match unit {
        "wei" => U256::from(1),
        "gwei" => U256::from(1_000_000_000u64),
        "ether" => U256::from(1_000_000_000_000_000_000u64),
        u => bail!("unknown unit `{u}`; use wei, gwei or ether"),
    };
    let n = U256::from_str_radix(num, 10).map_err(|_| anyhow!("bad amount `{num}`"))?;
    Ok((format!("{}{}", &text[..open], &text[close + 1..]), n * scale))
}

/// Split `name(args)` into the name and its argument list.
pub fn split_call(text: &str) -> Result<(&str, Vec<String>)> {
    let open = text.find('(').ok_or_else(|| anyhow!("expected a call like `name(args)`, got `{text}`"))?;
    if !text.ends_with(')') {
        bail!("expected a call like `name(args)`, got `{text}`");
    }
    Ok((text[..open].trim(), split_args(&text[open + 1..text.len() - 1])))
}

/// Edit distance between two names, ignoring case.
fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.to_lowercase().chars().collect(), b.to_lowercase().chars().collect());
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut prev = row[0];
        row[0] = i;
        for j in 1..=b.len() {
            let cur = row[j];
            row[j] = (row[j] + 1).min(row[j - 1] + 1).min(prev + usize::from(a[i - 1] != b[j - 1]));
            prev = cur;
        }
    }
    row[b.len()]
}

/// The closest of `have` to `want`, if it is close enough to be a typo.
pub fn suggest<'a>(want: &str, have: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let limit = (want.chars().count() / 3).max(2);
    have.map(|h| (distance(want, h), h)).filter(|(d, h)| *d <= limit && *h != want).min_by_key(|(d, _)| *d).map(|(_, h)| h)
}

/// `transfer(address to, uint256 amount)`: a signature with parameter names.
pub fn signature_named(name: &str, inputs: &[alloy_json_abi::Param]) -> String {
    let ps: Vec<String> = inputs
        .iter()
        .map(|p| if p.name.is_empty() { p.selector_type().to_string() } else { format!("{} {}", p.selector_type(), p.name) })
        .collect();
    format!("{name}({})", ps.join(", "))
}

fn plural(n: usize, what: &str) -> String {
    if n == 1 { format!("1 {what}") } else { format!("{n} {what}s") }
}

/// Encode `name(arg, ...)` against the ABI, choosing the overload that fits.
pub fn encode_call(abi: &JsonAbi, text: &str, names: &Names) -> Result<Call> {
    let (name, args) = split_call(text)?;
    let candidates = abi.functions.get(name).ok_or_else(|| {
        let all: Vec<_> = abi.functions.keys().map(String::as_str).collect();
        match suggest(name, all.iter().copied()) {
            Some(s) => {
                let sigs: Vec<String> = abi.functions[s].iter().map(|f| format!("`{}`", signature_named(&f.name, &f.inputs))).collect();
                anyhow!("no function `{name}`; did you mean {}?", sigs.join(" or "))
            }
            None if all.is_empty() => anyhow!("no function `{name}`: the contract has no external functions"),
            None => anyhow!("no function `{name}`; functions: {}", all.join(", ")),
        }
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
        let sigs: Vec<_> = candidates.iter().map(|f| format!("`{}`", signature_named(&f.name, &f.inputs))).collect();
        anyhow!("`{name}` was given {}, but its signature is {}", plural(args.len(), "argument"), sigs.join(" or "))
    }))
}

/// ABI-encode constructor arguments from `"5, alice"`.
pub fn constructor_args(abi: &JsonAbi, args: &str, names: &Names) -> Result<Vec<u8>> {
    let inputs = abi.constructor.as_ref().map(|c| c.inputs.clone()).unwrap_or_default();
    let parts = split_args(args);
    if parts.len() != inputs.len() {
        bail!("the constructor was given {}, but its signature is `{}`", plural(parts.len(), "argument"), signature_named("constructor", &inputs));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values() {
        assert_eq!(split_value("deposit{value: 2 ether}()").unwrap(), ("deposit()".into(), U256::from(2_000_000_000_000_000_000u128)));
        assert_eq!(split_value("f(1)").unwrap(), ("f(1)".into(), U256::ZERO));
        assert_eq!(split_value("f{value: 7}(1)").unwrap(), ("f(1)".into(), U256::from(7)));
        assert!(split_value("f{gas: 7}()").is_err());
    }

    #[test]
    fn addresses_in_arrays_and_tuples_are_names() {
        let mut names = Names::empty();
        let a = Address::from_word(U256::from(0xa11ceu64).into());
        names.add("0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef", a);
        let ty: DynSolType = "(address[],uint256,(address,uint256)[2])".parse().unwrap();
        let DynSolType::Tuple(ts) = &ty else { unreachable!() };
        let s = "0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let v = coerce(&ts[0], &format!("[{s}, 0x00000000000000000000000000000000000000b0]"), &names).unwrap();
        assert_eq!(v, DynSolValue::Array(vec![DynSolValue::Address(a), DynSolValue::Address(Address::from_word(U256::from(0xb0u64).into()))]));
        let v = coerce(&ts[2], &format!("[({s}, 1), (0x00000000000000000000000000000000000000b0, 2)]"), &names).unwrap();
        let DynSolValue::FixedArray(xs) = v else { panic!() };
        assert_eq!(xs[0], DynSolValue::Tuple(vec![DynSolValue::Address(a), DynSolValue::Uint(U256::from(1), 256)]));
        assert!(coerce(&ts[2], &format!("[({s}, 1)]"), &names).is_err(), "wrong length");
        // No address inside: alloy's own parser, as before.
        assert_eq!(coerce(&"uint8[]".parse().unwrap(), "[1, 2]", &names).unwrap(), DynSolValue::Array(vec![DynSolValue::Uint(U256::from(1), 8), DynSolValue::Uint(U256::from(2), 8)]));
    }

    #[test]
    fn suggestions() {
        assert_eq!(suggest("transfr", ["transfer", "approve", "transferFrom"].into_iter()), Some("transfer"));
        assert_eq!(suggest("balanceof", ["balanceOf", "allowance"].into_iter()), Some("balanceOf"));
        assert_eq!(suggest("zzz", ["transfer", "approve"].into_iter()), None);
        let err = Names::default().get("bobb").unwrap_err().to_string();
        assert!(err.contains("did you mean `bob`?"), "{err}");
    }

    #[test]
    fn claim_signature_recovers_to_the_eth_address() {
        let key = eth_key("erin");
        let (r, s, y) = sign_claim(&key, 0xE41);
        let mut msg = b"\x19Ethereum Signed Message:\n32".to_vec();
        msg.extend_from_slice(&U256::from(0xE41u64).to_be_bytes::<32>());
        let hash = alloy_primitives::keccak256(&msg);
        let sig = alloy_primitives::Signature::new(U256::from_be_bytes(r), U256::from_be_bytes(s), y);
        assert_eq!(sig.recover_address_from_prehash(&hash).unwrap(), eth_address(&key));
    }
}
