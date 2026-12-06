//! Starknet class hashes, computed offline.
//!
//! A Sierra class hash is
//! `poseidon("CONTRACT_CLASS_V0.1.0", H(external), H(l1_handler), H(constructor),
//! starknet_keccak(abi), poseidon(sierra_program))`, where `H` is the
//! Poseidon hash of the flattened `[selector, function_idx, ...]` entry
//! points, reduced below 2^251 - 256 (the address bound). The ABI enters as
//! the exact string submitted with the declare transaction, which tools
//! format differently; hyperdrive's own part classes therefore carry the
//! ABI `[]`, whose string is the same in every format, so their hashes are
//! known at build time.

use starknet_types_core::felt::Felt;
use starknet_types_core::hash::{Poseidon, StarkHash};

fn entry_points(v: &serde_json::Value) -> Felt {
    let mut flat = Vec::new();
    for e in v.as_array().into_iter().flatten() {
        flat.push(felt(&e["selector"]));
        flat.push(Felt::from(e["function_idx"].as_u64().unwrap_or(0)));
    }
    Poseidon::hash_array(&flat)
}

fn felt(v: &serde_json::Value) -> Felt {
    Felt::from_hex(v.as_str().unwrap_or("0x0")).unwrap_or(Felt::ZERO)
}

/// Class hash of a Sierra contract class JSON (as written by `hyperdrive
/// build`), with the ABI given as the exact declared string.
pub fn sierra_class_hash(class_json: &str, abi: &str) -> anyhow::Result<Felt> {
    let c: serde_json::Value = serde_json::from_str(class_json)?;
    let eps = &c["entry_points_by_type"];
    let program: Vec<Felt> = c["sierra_program"].as_array().into_iter().flatten().map(felt).collect();
    let abi_hash = Felt::from(cairo_lang_starknet_classes::keccak::starknet_keccak(abi.as_bytes()));
    let h = Poseidon::hash_array(&[
        Felt::from_bytes_be_slice(b"CONTRACT_CLASS_V0.1.0"),
        entry_points(&eps["EXTERNAL"]),
        entry_points(&eps["L1_HANDLER"]),
        entry_points(&eps["CONSTRUCTOR"]),
        abi_hash,
        Poseidon::hash_array(&program),
    ]);
    // normalize_address: reduce modulo 2^251 - 256.
    let bound = Felt::from_hex("0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00").unwrap();
    Ok(if h.to_biguint() >= bound.to_biguint() { h - bound } else { h })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Vectors from starknet-rs (starknet-core/test-data/contracts/cairo2.6).
    /// The ABI string is Python's `json.dumps` of the ABI, as cairo-lang
    /// submits it (`<name>.abi.txt`).
    fn check(name: &str, expected: &str) {
        let dir = format!("{}/tests/data", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(format!("{dir}/{name}.contract_class.json")).unwrap();
        let abi = std::fs::read_to_string(format!("{dir}/{name}.abi.txt")).unwrap();
        assert_eq!(sierra_class_hash(&text, &abi).unwrap(), Felt::from_hex(expected).unwrap());
    }

    #[test]
    fn matches_starknet_rs_vectors() {
        check("trivial", "0x7585639b4e793743860f2761d81e070157ae8d0fc8e518a8cd9069eb2a40010");
        check("erc20", "0x544393d980200d57bb736f17aaed4cd7486ccce81b48a86a94f853e82c3983a");
    }
}

/// Compiled class hashes of a CASM class JSON: (Blake2s, Poseidon). A
/// declare transaction commits to one of them; Starknet v0.14.1 moved from
/// the Poseidon hash to the Blake2s one.
pub fn compiled_class_hashes(casm_json: &str) -> anyhow::Result<(Felt, Felt)> {
    let casm: cairo_lang_starknet_classes::casm_contract_class::CasmContractClass = serde_json::from_str(casm_json)?;
    let b = casm.compiled_class_hash();
    let p = casm.legacy_compiled_class_hash();
    Ok((Felt::from_bytes_be(&b.to_bytes_be()), Felt::from_bytes_be(&p.to_bytes_be())))
}
