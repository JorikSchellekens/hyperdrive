//! The typed Starknet ABI (hd_lower::typed) from the caller's side: Serde
//! felts of a Solidity call's arguments and of its results, written from the
//! type mapping in SPEC.md ("Two ABIs") independently of the Cairo codec, so
//! the local runner can call the typed entry points and check them against
//! the raw `__evm_call` path (`bench`, `test --typed`).

use alloy_dyn_abi::{DynSolValue, FunctionExt, JsonAbiExt};
use alloy_json_abi::Function;
use alloy_primitives::{Address, U256};
use anyhow::{Result, anyhow};
use starknet_types_core::felt::Felt;

/// The typed entry point names of a contract: Solidity signature -> Cairo name.
pub fn entries(abi: &serde_json::Value) -> Vec<(String, String)> {
    match hd_lower::typed::generate(abi, "m::C", 1) {
        Ok(t) => t.entries.into_iter().map(|(name, sig)| (sig, name)).collect(),
        Err(_) => Vec::new(),
    }
}

fn u128_felts(v: U256, wide: bool, out: &mut Vec<Felt>) {
    let low = Felt::from(u128::try_from(v & U256::from(u128::MAX)).unwrap());
    if wide {
        out.push(low);
        out.push(Felt::from(u128::try_from(v >> 128).unwrap()));
    } else {
        out.push(low);
    }
}

/// `ByteArray` Serde: full 31-byte words, then the pending word and its length.
fn byte_array(b: &[u8], out: &mut Vec<Felt>) {
    let full = b.len() / 31;
    out.push(Felt::from(full as u64));
    for c in b.chunks(31).take(full) {
        out.push(Felt::from_bytes_be_slice(c));
    }
    let rest = &b[full * 31..];
    out.push(Felt::from_bytes_be_slice(rest));
    out.push(Felt::from(rest.len() as u64));
}

/// Serde felts of one value. `addr` maps an address argument to the
/// Starknet address passed as `ContractAddress`; `None` means a result,
/// where an address is its 160 bits (`EthAddress`).
fn value(v: &DynSolValue, addr: Option<&dyn Fn(Address) -> Felt>, out: &mut Vec<Felt>) -> Result<()> {
    match v {
        DynSolValue::Uint(x, bits) => u128_felts(*x, *bits > 128, out),
        DynSolValue::Int(x, bits) => {
            if *bits > 128 {
                u128_felts(x.into_raw(), true, out)
            } else {
                // i8..i128: the signed value as a felt (negative: p - |x|).
                let neg = x.is_negative();
                let m: U256 = x.unsigned_abs();
                let f = Felt::from(u128::try_from(m).map_err(|_| anyhow!("int out of range"))?);
                out.push(if neg { -f } else { f });
            }
        }
        DynSolValue::Bool(b) => out.push(Felt::from(u8::from(*b))),
        DynSolValue::Address(a) => out.push(match addr {
            Some(f) => f(*a),
            None => Felt::from_bytes_be_slice(a.as_slice()),
        }),
        DynSolValue::FixedBytes(w, n) => {
            if *n == 32 {
                u128_felts(U256::from_be_bytes(w.0), true, out)
            } else {
                out.push(Felt::from_bytes_be_slice(&w.0[..*n]))
            }
        }
        DynSolValue::Bytes(b) => byte_array(b, out),
        DynSolValue::String(s) => byte_array(s.as_bytes(), out),
        DynSolValue::Array(xs) | DynSolValue::FixedArray(xs) => {
            out.push(Felt::from(xs.len() as u64));
            for x in xs {
                value(x, addr, out)?;
            }
        }
        DynSolValue::Tuple(xs) => {
            for x in xs {
                value(x, addr, out)?;
            }
        }
        other => return Err(anyhow!("no typed form for {other:?}")),
    }
    Ok(())
}

/// Serde calldata of the typed entry point for EVM calldata `calldata` of `f`.
pub fn args(f: &Function, calldata: &[u8], addr: &dyn Fn(Address) -> Felt) -> Result<Vec<Felt>> {
    let vs = f.abi_decode_input(calldata.get(4..).unwrap_or_default()).map_err(|e| anyhow!("{e}"))?;
    let mut out = Vec::new();
    for v in &vs {
        value(v, Some(addr), &mut out)?;
    }
    Ok(out)
}

/// The Serde felts a typed entry point must return for EVM return data `data` of `f`.
pub fn result(f: &Function, data: &[u8]) -> Result<Vec<Felt>> {
    let vs = f.abi_decode_output(data).map_err(|e| anyhow!("{e}"))?;
    let mut out = Vec::new();
    for v in &vs {
        value(v, None, &mut out)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy_primitives::I256;

    #[test]
    fn serde_layouts() {
        let mut o = Vec::new();
        value(&DynSolValue::Int(I256::try_from(-3i64).unwrap(), 8), None, &mut o).unwrap();
        assert_eq!(o, vec![-Felt::from(3u8)]);
        o.clear();
        value(&DynSolValue::Int(I256::try_from(-1i64).unwrap(), 256), None, &mut o).unwrap();
        assert_eq!(o, vec![Felt::from(u128::MAX), Felt::from(u128::MAX)]);
        o.clear();
        value(&DynSolValue::String("Hyper".into()), None, &mut o).unwrap();
        assert_eq!(o, vec![Felt::ZERO, Felt::from_bytes_be_slice(b"Hyper"), Felt::from(5u8)]);
        o.clear();
        let mut w = [0u8; 32];
        w[0] = 0xab;
        w[1] = 0xcd;
        value(&DynSolValue::FixedBytes(w.into(), 2), None, &mut o).unwrap();
        assert_eq!(o, vec![Felt::from(0xabcdu32)]);
    }
}
