/-!
# Precompile dispatch and the syscall-backed wrappers

`runtime/rt/precompile.cairo`:

- `is_precompile`, `class_of`, `run`, `run_bls`, `run_misc`, `run_total`:
  every Osaka precompile address 0x01..0x11 and 0x100 reaches the routine
  of that precompile, in the class that holds it, and no other address is
  a precompile (`route_eq`, `class_eq`); identity (0x04) returns its input
  (`identity_eq`).
- sha256 (0x02): the digest's eight u32 words H0..H7 are written as 32
  big-endian bytes (FIPS 180-4, 6.2.2 step 4) (`sha256_out`). The digest
  itself is corelib's `compute_sha256_byte_array` over Starknet's
  `sha256_process_block` syscall: trusted.
- ecrecover (0x01): the input guard is the Yellow Paper's (v in {27, 28},
  0 < r, s < n) (`ecrecover_guard`); u1 = -hash / r mod n (`u1_eq`); the
  output word is the low 160 bits of the keccak digest (`eth_address_eq`).
  Trusted: the secp256k1 syscalls; tested, not proved: the generated
  Straus circuit `ecdsa::k1_mul2` (it falls back to the syscalls on an
  exceptional step).
- P256VERIFY (0x100): the input guard is EIP-7951's (160 bytes, r, s in
  [1, n), Q's coordinates below p and not (0, 0)) (`p256_guard`); same
  trust split as ecrecover (secp256r1 syscalls, `ecdsa::r1_mul2` tested).
-/

namespace Hyperdrive.PrecompileProof.Wrappers

/-! ## Dispatch -/

/-- The precompiles of the Osaka EVM. -/
inductive Pc
  | ecrecover | sha256 | ripemd160 | identity | modexp | ecAdd | ecMul | ecPairing | blake2f
  | kzg | g1add | g1msm | g2add | g2msm | blsPairing | mapFpToG1 | mapFp2ToG2 | p256verify
  deriving DecidableEq, Repr

namespace Spec

/-- The precompile at an address (EIP-2537, EIP-4844, EIP-7951, and the
Byzantium/Istanbul ones). -/
def atAddr (a : Nat) : Option Pc :=
  if a = 1 then some .ecrecover else if a = 2 then some .sha256 else if a = 3 then some .ripemd160
  else if a = 4 then some .identity else if a = 5 then some .modexp else if a = 6 then some .ecAdd
  else if a = 7 then some .ecMul else if a = 8 then some .ecPairing else if a = 9 then some .blake2f
  else if a = 0x0a then some .kzg else if a = 0x0b then some .g1add else if a = 0x0c then some .g1msm
  else if a = 0x0d then some .g2add else if a = 0x0e then some .g2msm else if a = 0x0f then some .blsPairing
  else if a = 0x10 then some .mapFpToG1 else if a = 0x11 then some .mapFp2ToG2
  else if a = 0x100 then some .p256verify else none

end Spec

namespace Rt

def is_precompile (a : Nat) : Bool := (a != 0 && a ≤ 0x11) || a == 0x100

/-- `class_of`: true for HdPrecompilesBls. -/
def class_bls (a : Nat) : Bool := a ≥ 0x0a && a ≤ 0x11

/-- `run_bls`; none is the class-mismatch panic. -/
def run_bls (a : Nat) : Option Pc :=
  if a = 0x0a then some .kzg else if a = 0x0b then some .g1add else if a = 0x0c then some .g1msm
  else if a = 0x0d then some .g2add else if a = 0x0e then some .g2msm else if a = 0x0f then some .blsPairing
  else if a = 0x10 then some .mapFpToG1 else if a = 0x11 then some .mapFp2ToG2 else none

/-- `run_total`; none is the unsupported panic. -/
def run_total (a : Nat) : Option Pc :=
  if a = 1 then some .ecrecover else if a = 2 then some .sha256 else if a = 3 then some .ripemd160
  else if a = 4 then some .identity else if a = 5 then some .modexp else none

/-- `run_misc`. -/
def run_misc (a : Nat) : Option Pc :=
  if a = 0x100 then some .p256verify else if a = 6 then some .ecAdd else if a = 7 then some .ecMul
  else if a = 8 then some .ecPairing else if a = 9 then some .blake2f else run_total a

/-- `run`: by class. -/
def run (a : Nat) : Option Pc := if class_bls a then run_bls a else run_misc a

end Rt

/-- The runtime's precompile set is the EVM's, and `run` reaches each
precompile's own routine. -/
theorem route_eq (a : Nat) : (Rt.is_precompile a = true ↔ (Spec.atAddr a).isSome) ∧
    (Rt.is_precompile a = true → Rt.run a = Spec.atAddr a) := by
  by_cases h : a ≤ 0x11 ∨ a = 0x100
  · rcases h with h | h
    · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨
        a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
      rcases this with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r <;> (subst r; decide)
    · subst h; decide
  · have n1 : Rt.is_precompile a = false := by
      unfold Rt.is_precompile; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨Or.inr (by simp; omega), by omega⟩
    have n2 : Spec.atAddr a = none := by
      unfold Spec.atAddr
      repeat rw [if_neg (by omega)]
    rw [n1, n2]; simp

/-- The BLS class runs exactly 0x0a..0x11 (KZG and EIP-2537). -/
theorem class_eq (a : Nat) : Rt.class_bls a = true ↔ 0x0a ≤ a ∧ a ≤ 0x11 := by
  unfold Rt.class_bls; simp

/-- identity: `input.clone()`, the input bytes unchanged. -/
def Rt.identity {α : Type} (input : α) : α := input

theorem identity_eq {α : Type} (input : α) : Rt.identity input = input := rfl

/-! ## sha256: output layout -/

/-- `w(x, y, z, t)`: four u32 words into one u128. -/
def Rt.w4 (x y z t : Nat) : Nat := ((x * 0x100000000 + y) * 0x100000000 + z) * 0x100000000 + t

theorem split_digit (A d k : Nat) (hd : d < 256 ^ 4) :
    (A * 256 ^ 4 + d) / 256 ^ k % 256 = if k < 4 then d / 256 ^ k % 256 else A / 256 ^ (k - 4) % 256 := by
  split
  · rename_i h
    have e : (256 : Nat) ^ 4 = 256 ^ k * (256 * 256 ^ (3 - k)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm A, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_left_comm, Nat.add_mul_mod_self_left]
  · rename_i h
    have e : (256 : Nat) ^ k = 256 ^ 4 * 256 ^ (k - 4) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hd, Nat.zero_add]

/-- Byte p of a chunk `w(a, b, c, d)` is byte p % 4 of word p / 4, big-endian:
the digest words H0..H7 are written as FIPS 180-4's 32-byte big-endian
digest (chunk 0 holds H0..H3, chunk 1 H4..H7). -/
theorem sha256_out (a b c d p : Nat) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) (hp : p < 16) :
    Rt.w4 a b c d / 256 ^ (15 - p) % 256 = [a, b, c, d].getD (p / 4) 0 / 256 ^ (3 - p % 4) % 256 := by
  unfold Rt.w4
  have e : (0x100000000 : Nat) = 256 ^ 4 := rfl
  rw [e] at *
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 from rfl] at hb hc hd
  rw [split_digit _ _ _ hd]
  split
  · rw [show p / 4 = 3 by omega, show 3 - p % 4 = 15 - p by omega]; rfl
  rw [split_digit _ _ _ hc]
  split
  · rw [show p / 4 = 2 by omega, show 3 - p % 4 = 15 - p - 4 by omega]; rfl
  rw [split_digit _ _ _ hb]
  split
  · rw [show p / 4 = 1 by omega, show 3 - p % 4 = 15 - p - 4 - 4 by omega]; rfl
  · rw [show p / 4 = 0 by omega, show 3 - p % 4 = 15 - p - 4 - 4 - 4 by omega]; rfl

/-! ## ecrecover and P256VERIFY: the wrapper logic -/

def K1_N : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
def P256_P : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def P256_N : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- ecrecover's early returns: `v != 27 && v != 28`, then
`r == 0 || r >= N || s == 0 || s >= N`. True means: go on. -/
def Rt.ecrecover_ok (v r s : Nat) : Bool :=
  if v != 27 && v != 28 then false
  else if r == 0 || r ≥ K1_N || s == 0 || s ≥ K1_N then false
  else true

/-- Yellow Paper, appendix E (ECREC): v in {27, 28}, 0 < r < n, 0 < s < n. -/
def Spec.ecrecover_ok (v r s : Nat) : Prop := (v = 27 ∨ v = 28) ∧ 0 < r ∧ r < K1_N ∧ 0 < s ∧ s < K1_N

theorem ecrecover_guard (v r s : Nat) : Rt.ecrecover_ok v r s = true ↔ Spec.ecrecover_ok v r s := by
  unfold Rt.ecrecover_ok Spec.ecrecover_ok
  by_cases hv : v = 27 ∨ v = 28
  · have : (v != 27 && v != 28) = false := by rcases hv with h | h <;> subst h <;> decide
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
      simp only [true_iff]
      omega
  · have : (v != 27 && v != 28) = true := by simp only [Bool.and_eq_true, bne_iff_ne]; omega
    rw [this]
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    omega

/-- `u1 = u256_mul_mod_n(hash, r_inv, n); u1 = if u1 == 0 { 0 } else { N - u1 }`:
-(hash r^-1) mod n. -/
theorem u1_eq (hash rinv : Nat) :
    (let u1 := hash * rinv % K1_N; if u1 = 0 then 0 else K1_N - u1) = (K1_N - hash * rinv % K1_N) % K1_N := by
  simp only
  have hp : 0 < K1_N := by decide
  have := Nat.mod_lt (hash * rinv) hp
  split
  · rename_i h; rw [h, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show K1_N - hash * rinv % K1_N < K1_N by omega)]

/-- `eth_address(x, y)`: with the digest as the word H = high * 2^128 + low
(Keccak.lean, `digest_eq`), the output word `u256 { low, high: high % 2^32 }`
is H mod 2^160: the address, the low 20 bytes. -/
theorem eth_address_eq (high low : Nat) (hl : low < 2 ^ 128) :
    high % 2 ^ 32 * 2 ^ 128 + low = (high * 2 ^ 128 + low) % 2 ^ 160 := by
  omega

/-- P256VERIFY's early return (`input.len != 160`, then the range checks).
True means: go on. -/
def Rt.p256_ok (len r s qx qy : Nat) : Bool :=
  if len != 160 then false
  else if r == 0 || r ≥ P256_N || s == 0 || s ≥ P256_N || qx ≥ P256_P || qy ≥ P256_P || (qx == 0 && qy == 0) then false
  else true

/-- EIP-7951: 160 bytes of input, 0 < r, s < n, Q's coordinates below p,
Q not the point at infinity (encoded (0, 0)). -/
def Spec.p256_ok (len r s qx qy : Nat) : Prop :=
  len = 160 ∧ 0 < r ∧ r < P256_N ∧ 0 < s ∧ s < P256_N ∧ qx < P256_P ∧ qy < P256_P ∧ ¬ (qx = 0 ∧ qy = 0)

theorem p256_guard (len r s qx qy : Nat) : Rt.p256_ok len r s qx qy = true ↔ Spec.p256_ok len r s qx qy := by
  unfold Rt.p256_ok Spec.p256_ok
  by_cases hl : len = 160
  · subst hl
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true] at h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      all_goals first | omega | exact h7 h
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, not_or] at h
      simp only [true_iff]
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩ <;> omega
  · have : (len != 160) = true := by simp only [bne_iff_ne]; exact hl
    rw [this]
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    omega

end Hyperdrive.PrecompileProof.Wrappers
