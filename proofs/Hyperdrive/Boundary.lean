/-
Bytes across contract boundaries (runtime/rt/bytes.cairo: to_felts,
from_felts_prefix, byte_at).

Calldata, return data, revert data and event data cross a Starknet call as
`[len, chunk0, chunk1, ...]` with 16-byte big-endian chunks. The receiver
decodes with `from_felts_prefix`, which ignores trailing felts (Starknet
appends its own to panic data) and masks the bytes of the last chunk past
`len`. This file proves the receiver sees exactly the sender's `len` bytes and
zeros after them: the EVM's view of calldata / returndata, whatever padding
the sender's last chunk carried and whatever followed the encoding.
-/

namespace Hyperdrive.BoundaryProof

/-- `chunk(b, k)`: chunk k, or 0 past the end (n chunks). -/
def chunk (cs : Nat → Nat) (n k : Nat) : Nat := if k < n then cs k else 0

/-- `byte_at(b, off)`. -/
def byteAt (cs : Nat → Nat) (n i : Nat) : Nat := chunk cs n (i / 16) / 256 ^ (15 - i % 16) % 256

def nChunks (len : Nat) : Nat := (len + 15) / 16

/-- `from_felts_prefix(d)`: len = d 0, n = ceil(len / 16), chunk i = d (i + 1),
the last one masked to its first len % 16 bytes when len % 16 ≠ 0. -/
def decode (d : Nat → Nat) (k : Nat) : Nat :=
  let len := d 0
  let n := nChunks len
  if k = n - 1 ∧ len % 16 ≠ 0 then
    d (k + 1) / 256 ^ (16 - len % 16) * 256 ^ (16 - len % 16)
  else d (k + 1)

theorem mask_digit (c q p : Nat) (hq : q < 16) (hp : p < 16) :
    c / 256 ^ (16 - q) * 256 ^ (16 - q) / 256 ^ (15 - p) % 256 =
      if p < q then c / 256 ^ (15 - p) % 256 else 0 := by
  split
  · rename_i h
    have e : 256 ^ (15 - p) = 256 ^ (16 - q) * 256 ^ (q - 1 - p) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_comm, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide)), Nat.div_div_eq_div_mul]
  · rename_i h
    have e : 256 ^ (16 - q) = 256 ^ (15 - p) * (256 * 256 ^ (p - q)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [e]
    generalize c / (256 ^ (15 - p) * (256 * 256 ^ (p - q))) = A
    generalize 256 ^ (p - q) = K
    have hX : 0 < 256 ^ (15 - p) := Nat.pow_pos (by decide)
    generalize 256 ^ (15 - p) = X at *
    rw [show A * (X * (256 * K)) = X * (256 * (A * K)) by grind, Nat.mul_div_cancel_left _ hX,
      Nat.mul_mod_right]

/-- A receiver decoding `to_felts(b)` followed by anything sees byte i of b
for i < len and 0 from len on. `d` is the felts it received: d 0 = len and
d (k + 1) = chunk k of the sender's bytes for its n = ceil(len / 16) chunks. -/
theorem decode_eq (cs : Nat → Nat) (len : Nat) (d : Nat → Nat)
    (h0 : d 0 = len) (hk : ∀ k, k < nChunks len → d (k + 1) = cs k) (i : Nat) :
    byteAt (decode d) (nChunks len) i = if i < len then byteAt cs (nChunks len) i else 0 := by
  unfold byteAt chunk decode
  dsimp only
  rw [h0]
  have hp : i % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold nChunks at *
  by_cases hn : i / 16 < (len + 15) / 16
  · rw [if_pos hn, hk _ hn]
    by_cases last : i / 16 = (len + 15) / 16 - 1 ∧ len % 16 ≠ 0
    · rw [if_pos last, mask_digit _ _ _ (by omega) hp]
      by_cases hi : i < len
      · rw [if_pos hi, if_pos hn, if_pos (by omega)]
      · rw [if_neg hi, if_neg (by omega)]
    · rw [if_neg last]
      have hi : i < len := by omega
      rw [if_pos hi, if_pos hn]
  · rw [if_neg hn]
    have hi : ¬ i < len := by omega
    rw [if_neg hi]
    simp

/-- Event topics are emitted as (high, low) felt pairs; each topic is
recovered exactly as high * 2^128 + low. -/
theorem topic_eq (t : Nat) : t / 2 ^ 128 * 2 ^ 128 + t % 2 ^ 128 = t := Nat.div_add_mod' t _

end Hyperdrive.BoundaryProof
