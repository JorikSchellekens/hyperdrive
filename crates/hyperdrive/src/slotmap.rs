//! EVM slot numbers -> Poseidon storage slots, for `diff` and `test`.
//!
//! With the slot hashing pass (hd_lower::slots) a mapping entry that lives
//! at keccak256(m) + o on the EVM lives at P(m') + o on Starknet, where
//! P = rt::ctx::slot_hash and m' is m with each embedded slot hash renamed
//! the same way. Test builds report every (P(m'), m') the contract computes
//! (`hd.slot_trace` events, see hd_lower::project_files); from those this
//! map recovers keccak256(m) for each P, so every slot revm touched is
//! still read and compared on Starknet. Each record is also checked against
//! slot_hash's spec (2^255 + Poseidon over length and 16-byte chunks).

use std::collections::{BTreeMap, HashMap};

use alloy_primitives::{U256, keccak256};
use anyhow::{Result, bail};
use starknet_types_core::felt::Felt;
use starknet_types_core::hash::{Poseidon, StarkHash};

/// Offsets below this are struct members and array elements (A-SLOT-HASH).
const MAX_OFFSET: u64 = u64::MAX;

#[derive(Default)]
pub struct SlotMap {
    /// Poseidon slot -> its preimage as the contract hashed it.
    pre: BTreeMap<U256, Vec<u8>>,
    /// keccak256 slot (EVM) -> Poseidon slot.
    evm: BTreeMap<U256, U256>,
}

fn felt_u256(f: &Felt) -> U256 {
    U256::from_be_bytes(f.to_bytes_be())
}

/// rt::ctx::slot_hash's spec: 2^255 + poseidon(len, 16-byte chunks).
pub fn spec_slot(m: &[u8]) -> U256 {
    let mut felts = vec![Felt::from(m.len() as u64)];
    for c in m.chunks(16) {
        let mut b = [0u8; 16];
        b[..c.len()].copy_from_slice(c);
        felts.push(Felt::from(u128::from_be_bytes(b)));
    }
    felt_u256(&Poseidon::hash_array(&felts)) + (U256::from(1) << 255)
}

impl SlotMap {
    /// Build the map from the runner's `hd.slot_trace` records.
    pub fn new(records: &[Vec<Felt>]) -> Result<SlotMap> {
        let mut map = SlotMap::default();
        for r in records {
            let [high, low, rest @ ..] = r.as_slice() else { bail!("malformed slot trace record") };
            let slot = (felt_u256(high) << 128) | felt_u256(low);
            let m = hd_cairo::decode_bytes(rest)?;
            let want = spec_slot(&m);
            if slot != want {
                bail!("rt::ctx::slot_hash broke its spec: 0x{slot:x} for a {}-byte preimage, expected 0x{want:x}", m.len());
            }
            map.pre.insert(slot, m);
        }
        let mut memo = HashMap::new();
        let slots: Vec<U256> = map.pre.keys().copied().collect();
        for p in slots {
            let e = map.evm_of(p, &mut memo, 0)?;
            map.evm.insert(e, p);
        }
        Ok(map)
    }

    /// (base, offset) with base the largest key of `m` at or below `s` and
    /// offset s - base below 2^64.
    fn base_of(m: &BTreeMap<U256, U256>, s: U256) -> Option<(U256, U256)> {
        let (b, v) = m.range(..=s).next_back()?;
        let off = s - *b;
        (off <= U256::from(MAX_OFFSET)).then_some((*v, off))
    }

    /// The EVM's keccak256 slot of Poseidon slot `p`.
    fn evm_of(&self, p: U256, memo: &mut HashMap<U256, U256>, depth: usize) -> Result<U256> {
        if let Some(e) = memo.get(&p) {
            return Ok(*e);
        }
        if depth > 64 {
            bail!("slot trace nests too deeply");
        }
        let mut m = self.pre[&p].clone();
        // Embedded slot hashes are whole 32-byte words (hd_lower::slots).
        let ident: BTreeMap<U256, U256> = self.pre.keys().map(|k| (*k, *k)).collect();
        for w in (0..m.len() / 32).map(|i| i * 32) {
            let word = U256::from_be_slice(&m[w..w + 32]);
            if let Some((inner, off)) = Self::base_of(&ident, word) {
                let e = self.evm_of(inner, memo, depth + 1)? + off;
                m[w..w + 32].copy_from_slice(&e.to_be_bytes::<32>());
            }
        }
        let e = U256::from_be_bytes(keccak256(&m).0);
        memo.insert(p, e);
        Ok(e)
    }

    /// The Starknet-side slot of EVM slot `s`: renamed if it is a keccak256
    /// slot (plus an offset) the contract computed, else `s` itself.
    pub fn starknet_slot(&self, s: U256) -> U256 {
        match Self::base_of(&self.evm, s) {
            Some((p, off)) => p + off,
            None => s,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(m: &[u8]) -> Vec<Felt> {
        let p = spec_slot(m);
        let hi: U256 = p >> 128;
        let lo: U256 = p & U256::from(u128::MAX);
        let mut r = vec![Felt::from_bytes_be(&hi.to_be_bytes::<32>()), Felt::from_bytes_be(&lo.to_be_bytes::<32>())];
        r.extend(hd_cairo::encode_bytes(m));
        r
    }

    #[test]
    fn nested_slots_map_back_to_keccak() {
        // balances[a] at slot 1, allowance[a][b] at slot 2.
        let a = U256::from(0xa11ce);
        let b = U256::from(0xb0b);
        let enc = |k: U256, s: U256| [k.to_be_bytes::<32>(), s.to_be_bytes::<32>()].concat();
        let inner = enc(a, U256::from(2));
        let p_inner = spec_slot(&inner);
        let outer = enc(b, p_inner);
        let map = SlotMap::new(&[record(&inner), record(&outer)]).unwrap();
        let e_inner = U256::from_be_bytes(keccak256(&inner).0);
        let e_outer = U256::from_be_bytes(keccak256(enc(b, e_inner)).0);
        assert_eq!(map.starknet_slot(e_outer), spec_slot(&outer));
        assert_eq!(map.starknet_slot(e_inner + U256::from(3)), p_inner + U256::from(3));
        assert_eq!(map.starknet_slot(U256::from(5)), U256::from(5));
        assert!(p_inner >= U256::from(1) << 255);
    }

    #[test]
    fn records_must_match_the_spec() {
        let mut r = record(b"abc");
        r[1] = Felt::from(7u64);
        assert!(SlotMap::new(&[r]).is_err());
    }
}
