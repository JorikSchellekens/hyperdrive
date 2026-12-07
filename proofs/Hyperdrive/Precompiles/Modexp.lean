import Hyperdrive.Memory

/-!
# modexp (precompile 0x05) is EIP-198

`runtime/rt/precompile.cairo` `modexp`: read the three length words, the
base, exponent and modulus big-endian (zero past the end of the input),
reduce the base (one word, or Horner's rule over its bytes), table
base^d for d < 16, run 4-bit fixed windows over the exponent from its
first nonzero nibble, and write the last len(M) bytes of the result word.

The input is its byte view `inp` (byte i, zero past the end: the `Bytes`
invariant); a word read at `off` is `be inp off 32` (`bytes::load_word` is
memory's `load` over the input's chunks, MemoryProof.load_eq). Trusted: the
modular-arithmetic builtins (`circuit_mul` under a `CircuitModulus`)
and corelib's `u256_mul_mod_n` compute x * y mod m.

Divergence (documented, not an EVM behaviour): a length word of 2^32 or
more, a modulus longer than 32 bytes, or offsets past 2^32 panic. Under
those bounds the output is exactly EIP-198's (`modexp_eq`).
-/

namespace Hyperdrive.PrecompileProof.Modexp

open Hyperdrive.MemoryProof (be be_split)

abbrev W : Nat := 2 ^ 256

/-! ## EIP-198 -/
namespace Spec

/-- `ml` bytes, big-endian, of `r` (left-padded with zeros). -/
def outBytes (ml r : Nat) : List Nat := (List.range ml).map (fun j => r / 256 ^ (ml - 1 - j) % 256)

/-- Header: the lengths of B, E, M (32-byte words); then B, E, M
big-endian, read zero-padded. Output: B^E mod M as len(M) bytes, 0 when
M = 0. -/
def modexp (inp : Nat → Nat) : List Nat :=
  let bl := be inp 0 32
  let el := be inp 32 32
  let ml := be inp 64 32
  let B := be inp 96 bl
  let E := be inp (96 + bl) el
  let M := be inp (96 + bl + el) ml
  outBytes ml (if M = 0 then 0 else B ^ E % M)

end Spec

/-! ## The runtime, transcribed -/
namespace Rt

/-- `word(input, k)`. -/
def word (inp : Nat → Nat) (k : Nat) : Nat := be inp (32 * k) 32

/-- `be_word(input, at, len)`. -/
def be_word (inp : Nat → Nat) (pos len : Nat) : Nat :=
  let w := be inp pos 32
  if len = 32 then w else if len = 0 then 0 else w / 256 ^ (32 - len)

/-- `addmod`: u256 overflowing add, then a wrapping subtraction of m. -/
def addmod (a b m : Nat) : Nat :=
  let s := (a + b) % W
  let overflow := decide (W ≤ a + b)
  if overflow || decide (m ≤ s) then (s + W - m) % W else s

/-- The Horner loop over the base's bytes (bl > 32):
`b = addmod(u256_mul_mod_n(b, 256, n), byte % m, m)`. -/
def horner (inp : Nat → Nat) (pos bl m : Nat) (i b : Nat) : Nat :=
  if i < bl then horner inp pos bl m (i + 1) (addmod (b * 256 % m) (inp (pos + i) % m) m) else b
termination_by bl - i

/-- `mulm`: one circuit multiplication under modulus m. -/
def mulm (x y m : Nat) : Nat := x * y % m

/-- `sq4mulm`: a2 = a a, a4 = a2 a2, a8, a16, then a16 b, each gate mod m. -/
def sq4mulm (r t m : Nat) : Nat :=
  let a2 := r * r % m
  let a4 := a2 * a2 % m
  let a8 := a4 * a4 % m
  let a16 := a8 * a8 % m
  a16 * t % m

/-- The table `[1, b, mulm(table[1], b), ...]`: entry d. -/
def tbl (b m : Nat) : Nat → Nat
  | 0 => 1
  | 1 => b
  | d + 2 => mulm (tbl b m (d + 1)) b m

/-- One nibble of the window loop. -/
def step (tb : Nat → Nat) (m : Nat) (acc : Option Nat) (d : Nat) : Option Nat :=
  match acc with
  | none => if d = 0 then none else some (tb d)
  | some x => some (sq4mulm x (tb d) m)

/-- `while i < el`: the two nibbles of exponent byte i, high first. -/
def expLoop (inp : Nat → Nat) (pos el : Nat) (tb : Nat → Nat) (m : Nat) (i : Nat) (acc : Option Nat) : Option Nat :=
  if i < el then
    let byte := inp (pos + i)
    expLoop inp pos el tb m (i + 1) (step tb m (step tb m acc (byte / 16)) (byte % 16))
  else acc
termination_by el - i

/-- `modexp(input)`; `none` is a panic. -/
def modexp (inp : Nat → Nat) : Option (List Nat) :=
  let bl := word inp 0
  let el := word inp 1
  let ml := word inp 2
  if 2 ^ 32 ≤ bl ∨ 2 ^ 32 ≤ el ∨ 2 ^ 32 ≤ ml then none else
  if ml = 0 then some [] else
  if 32 < ml then none else
  if 2 ^ 32 ≤ 96 + bl + el then none else
  let exp_at := 96 + bl
  let mod_at := exp_at + el
  let m := be_word inp mod_at ml
  let r :=
    if 1 < m then
      let b := if bl ≤ 32 then be_word inp 96 bl % m else horner inp 96 bl m 0 0
      match expLoop inp exp_at el (tbl b m) m 0 none with
      | some x => x
      | none => 1
    else 0
  -- `one_word(r)`, then bytes 32 - ml .. 31 of it
  some ((List.range' (32 - ml) ml).map (fun i => r / 256 ^ (31 - i) % 256))

end Rt

/-! ## Agreement -/

theorem be_lt (f : Nat → Nat) (hf : ∀ i, f i < 256) (a n : Nat) : be f a n < 256 ^ n := by
  induction n with
  | zero => simp [be]
  | succ n ih =>
    simp only [be, Nat.pow_succ]
    have := hf (a + n)
    calc be f a n * 256 + f (a + n) < be f a n * 256 + 256 := by omega
      _ = (be f a n + 1) * 256 := by rw [Nat.succ_mul]
      _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right _ ih

/-- `be_word` is the len big-endian bytes at `at`. -/
theorem be_word_eq (inp : Nat → Nat) (hf : ∀ i, inp i < 256) (pos len : Nat) (hl : len ≤ 32) :
    Rt.be_word inp pos len = be inp pos len := by
  unfold Rt.be_word
  simp only
  split
  · rename_i h; subst h; rfl
  · split
    · rename_i h; subst h; rfl
    · have e : (32 : Nat) = len + (32 - len) := by omega
      rw [e, be_split, Nat.add_sub_cancel_left]
      have hb := be_lt inp hf (pos + len) (32 - len)
      have hp : 0 < 256 ^ (32 - len) := Nat.pow_pos (by decide)
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]

/-- (a + b) mod m for a, b < m ≤ 2^256. -/
theorem addmod_eq (a b m : Nat) (ha : a < m) (hb : b < m) (hm : m ≤ W) : Rt.addmod a b m = (a + b) % m := by
  unfold Rt.addmod
  have r : (a + b) % m = if m ≤ a + b then a + b - m else a + b := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [r]
  simp only [W] at *
  by_cases h1 : 2 ^ 256 ≤ a + b
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
    rw [if_pos (by omega)]; omega
  · simp only [h1, decide_false, Bool.false_or]
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m ≤ a + b
    · simp only [h2, decide_true, ↓reduceIte]; omega
    · simp [h2]

/-- The Horner loop reduces the base's bytes mod m. -/
theorem horner_eq (inp : Nat → Nat) (pos bl m : Nat) (hm : 0 < m) (hmW : m ≤ W) :
    ∀ k i, bl - i = k → i ≤ bl → Rt.horner inp pos bl m i (be inp pos i % m) = be inp pos bl % m := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have : i = bl := by omega
    subst this
    rw [Rt.horner, if_neg (by omega)]
  | succ k ih =>
    intro i hk hi
    rw [Rt.horner, if_pos (by omega)]
    have st : Rt.addmod (be inp pos i % m * 256 % m) (inp (pos + i) % m) m = be inp pos (i + 1) % m := by
      rw [addmod_eq _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hmW]
      simp only [be]
      rw [Nat.mod_mul_mod, ← Nat.add_mod]
    rw [st]
    exact ih (i + 1) (by omega) (by omega)

theorem mul_pow_mod (x i j m : Nat) : (x ^ i % m) * (x ^ j % m) % m = x ^ (i + j) % m := by
  rw [← Nat.mul_mod, ← Nat.pow_add]

theorem sq4mulm_eq (x t m : Nat) (hx : x < m) : Rt.sq4mulm x t m = x ^ 16 * t % m := by
  unfold Rt.sq4mulm
  have h1 : x = x ^ 1 % m := by rw [Nat.pow_one, Nat.mod_eq_of_lt hx]
  simp only
  conv => lhs; rw [h1]
  rw [mul_pow_mod, mul_pow_mod, mul_pow_mod, mul_pow_mod, Nat.mod_mul_mod]

theorem tbl_eq (b m : Nat) (hm : 1 < m) (hb : b < m) : ∀ d, Rt.tbl b m d = b ^ d % m
  | 0 => by simp [Rt.tbl, Nat.mod_eq_of_lt hm]
  | 1 => by simp [Rt.tbl, Nat.mod_eq_of_lt hb]
  | d + 2 => by
    rw [Rt.tbl, Rt.mulm, tbl_eq b m hm hb (d + 1), Nat.mod_mul_mod, ← Nat.pow_succ]

/-- The window accumulator for the exponent prefix v: none until the first
nonzero nibble, then b^v mod m. -/
def inv (b m v : Nat) : Option Nat := if v = 0 then none else some (b ^ v % m)

theorem step_eq (b m v d : Nat) (hm : 1 < m) (hb : b < m) :
    Rt.step (Rt.tbl b m) m (inv b m v) d = inv b m (16 * v + d) := by
  unfold inv Rt.step
  by_cases hv : v = 0
  · subst hv; simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
    split
    · rfl
    · rw [tbl_eq b m hm hb]
  · simp only [hv, ↓reduceIte]
    rw [if_neg (by omega), tbl_eq b m hm hb, sq4mulm_eq _ _ _ (Nat.mod_lt _ (by omega)),
      Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add,
      show 16 * v + d = v * 16 + d by omega]

theorem expLoop_eq (inp : Nat → Nat) (pos el b m : Nat) (hm : 1 < m) (hb : b < m) :
    ∀ k i, el - i = k → i ≤ el →
      Rt.expLoop inp pos el (Rt.tbl b m) m i (inv b m (be inp pos i)) = inv b m (be inp pos el) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have : i = el := by omega
    subst this
    rw [Rt.expLoop, if_neg (by omega)]
  | succ k ih =>
    intro i hk hi
    rw [Rt.expLoop, if_pos (by omega)]
    simp only
    rw [step_eq _ _ _ _ hm hb, step_eq _ _ _ _ hm hb]
    have e : 16 * (16 * be inp pos i + inp (pos + i) / 16) + inp (pos + i) % 16 = be inp pos (i + 1) := by
      simp only [be]; omega
    rw [e]
    exact ih (i + 1) (by omega) (by omega)

/-- Bytes 32 - ml .. 31 of the word r are its last ml bytes, big-endian. -/
theorem out_eq (ml r : Nat) (h : ml ≤ 32) :
    (List.range' (32 - ml) ml).map (fun i => r / 256 ^ (31 - i) % 256) = Spec.outBytes ml r := by
  unfold Spec.outBytes
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Function.comp]
  congr 3
  omega

/-- modexp is EIP-198's, for length words below 2^32, a modulus of at most
32 bytes and offsets below 2^32 (otherwise the runtime panics). -/
theorem modexp_eq (inp : Nat → Nat) (hf : ∀ i, inp i < 256)
    (hbl : be inp 0 32 < 2 ^ 32) (hel : be inp 32 32 < 2 ^ 32) (hml : be inp 64 32 ≤ 32)
    (hoff : 96 + be inp 0 32 + be inp 32 32 < 2 ^ 32) :
    Rt.modexp inp = some (Spec.modexp inp) := by
  unfold Rt.modexp Spec.modexp Rt.word
  simp only [show 32 * 0 = 0 from rfl, show 32 * 1 = 32 from rfl, show 32 * 2 = 64 from rfl]
  generalize be inp 0 32 = bl at *
  generalize be inp 32 32 = el at *
  generalize be inp 64 32 = ml at *
  rw [if_neg (by omega)]
  by_cases h0 : ml = 0
  · subst h0; simp [Spec.outBytes]
  rw [if_neg h0, if_neg (by omega), if_neg (by omega)]
  rw [be_word_eq inp hf _ _ hml, out_eq _ _ hml]
  congr 2
  generalize hM : be inp (96 + bl + el) ml = M
  have hMW : M < W := by
    rw [← hM]
    have := be_lt inp hf (96 + bl + el) ml
    have : 256 ^ ml ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) hml
    simp only [W]; omega
  by_cases hm : 1 < M
  · rw [if_pos hm, if_neg (show ¬ M = 0 by omega)]
    have hb : (if bl ≤ 32 then Rt.be_word inp 96 bl % M else Rt.horner inp 96 bl M 0 0) =
        be inp 96 bl % M := by
      split
      · rw [be_word_eq inp hf _ _ (by assumption)]
      · have := horner_eq inp 96 bl M (by omega) (by omega) bl 0 (by omega) (by omega)
        simp only [be, Nat.zero_mod] at this
        exact this
    rw [hb]
    have hb' : be inp 96 bl % M < M := Nat.mod_lt _ (by omega)
    have := expLoop_eq inp (96 + bl) el (be inp 96 bl % M) M hm hb' el 0 (by omega) (by omega)
    simp only [be] at this
    have i0 : inv (be inp 96 bl % M) M 0 = none := by simp [inv]
    rw [i0] at this
    rw [this]
    unfold inv
    generalize be inp (96 + bl) el = E
    by_cases hE : E = 0
    · simp only [hE, ↓reduceIte, Nat.pow_zero, Nat.mod_eq_of_lt hm]
    · simp only [hE, ↓reduceIte]
      exact (Nat.pow_mod _ _ _).symm
  · rw [if_neg hm]
    by_cases hz : M = 0
    · simp [hz]
    · have : M = 1 := by omega
      subst this
      simp [Nat.mod_one]

end Hyperdrive.PrecompileProof.Modexp
