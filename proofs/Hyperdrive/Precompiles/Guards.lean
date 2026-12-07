import Hyperdrive.Precompiles.Bn254

/-!
# Input guards of ecMul, ecPairing, KZG and the EIP-2537 precompiles

The guard and encoding layer of `runtime/rt/bn254.cairo` (`ec_mul`),
`runtime/rt/pairing.cairo` (`g1_smul`, `nibbles`, `pairing`) and
`runtime/rt/bls.cairo` (`read_fp`, `to_u384`, `from_u384`, `push_fp`,
`read_compressed`, `kzg`, the length checks), transcribed and proved
against EIP-196, EIP-197, EIP-4844 and EIP-2537. The field and curve
circuits (scalar multiplication steps, Miller loops, final
exponentiations, square roots, subgroup tests, map to curve) are
parameters here: they stay tested against revm and py_ecc.

- ecMul (0x07): `ecMul_eq`: fails exactly on invalid points (EIP-196's
  `point` check, Bn254.lean), returns infinity for the point at infinity
  and for a scalar that is 0 mod r, and otherwise hands the circuit the
  point and s mod r, in (0, r). `nibbles_eq`: the windows are the 64
  base-16 digits of s. `schedule_eq`, `schedule_steps`: the window loop
  computes s mod r as a multiple of the point, and every addition adds
  d P to 16 k P with 0 < d < 16, 0 < k and 16 k + d <= s mod r < r, so
  neither 16 k - d nor 16 k + d is 0 mod r (`step_distinct`).
- ecPairing (0x08): `pairing_eq`: fails exactly when the length is not a
  multiple of 192, a coordinate is not below p, a G1 point other than
  (0, 0) is off the curve (the curve circuit is y^2 - x^3 - 3 mod p,
  `g1curve_eq`), or a G2 point other than 0 fails the twist and subgroup
  test; otherwise the pairs without a point at infinity, in order, go to
  the pairing check, and the output word is 1 if there are none.
- KZG (0x0a): `kzg_pre_eq`: the input is 192 bytes, the versioned hash is
  0x01 followed by bytes 1..31 of sha256(commitment), z and y are below
  the BLS modulus; `compressed_eq`: the 48-byte points are read as the
  ZCash compressed format (compression flag set; infinity with the sign
  flag and x zero; otherwise x below p); `kzg_out`: the output is
  FIELD_ELEMENTS_PER_BLOB = 4096 and BLS_MODULUS.
- EIP-2537 (0x0b..0x11): `read_fp_eq`: a 64-byte field element is
  accepted exactly when its value is below p (so its top 16 bytes are
  zero); `to_u384_eq`, `from_u384_eq`, `push_fp_eq`: the conversion to
  and from the circuits' four 96-bit limbs never panics and round-trips,
  and output elements are written as 64 bytes big-endian; `lengths_eq`:
  each operation's accepted input lengths are EIP-2537's (G1 point 128
  bytes, G2 point 256, scalar 32, field element 64; MSM and pairing need
  k >= 1 records); `records_eq`: the MSM and pairing loops fail exactly
  when some record is rejected and otherwise fold the records in order.
-/

namespace Hyperdrive.PrecompileProof.Guards

open Hyperdrive.PrecompileProof

/-! ## A loop over k input records -/

/-- The runtime's `while` over records i, i + 1, ...: record i is rejected
(`none`, the precompile fails) or gives c, folded into the accumulator. -/
def loopN {γ δ : Type} (chk : Nat → Option γ) (step : δ → γ → δ) : Nat → Nat → δ → Option δ
  | 0, _, acc => some acc
  | n + 1, i, acc => match chk i with
    | none => none
    | some c => loopN chk step n (i + 1) (step acc c)

/-- One fold step over the checked records. -/
def foldChk {γ δ : Type} (chk : Nat → Option γ) (step : δ → γ → δ) (a : δ) (j : Nat) : δ :=
  match chk j with
  | some c => step a c
  | none => a

/-- The loop fails exactly when some record fails, and otherwise folds the
records' values in order. -/
theorem loopN_eq {γ δ : Type} (chk : Nat → Option γ) (step : δ → γ → δ) :
    ∀ n i acc, loopN chk step n i acc =
      if ∀ j ∈ List.range' i n, (chk j).isSome then
        some ((List.range' i n).foldl (foldChk chk step) acc)
      else none
  | 0, i, acc => by simp [loopN]
  | n + 1, i, acc => by
    simp only [loopN]
    cases h : chk i with
    | none =>
      simp only
      rw [if_neg]
      intro hall
      have := hall i (by simp [List.mem_range'_1])
      rw [h] at this; cases this
    | some c =>
      simp only
      rw [loopN_eq chk step n (i + 1)]
      have e : (∀ j ∈ List.range' (i + 1) n, (chk j).isSome) ↔ (∀ j ∈ List.range' i (n + 1), (chk j).isSome) := by
        rw [List.range'_succ]
        simp only [List.mem_cons, forall_eq_or_imp, h, Option.isSome_some, true_and]
      by_cases hall : ∀ j ∈ List.range' (i + 1) n, (chk j).isSome
      · rw [if_pos hall, if_pos (e.mp hall), List.range'_succ, List.foldl_cons]
        have : foldChk chk step acc i = step acc c := by simp only [foldChk, h]
        rw [this]
      · rw [if_neg hall, if_neg (fun h' => hall (e.mpr h'))]

/-! ## Field facts mod the bn254 prime -/

open Bn254 in
theorem fsub_eq (a b c : Nat) (ha : a < P) (hb : b < P) (hc : c < P) : fsub a b = c ↔ a = fadd b c := by
  unfold fsub fadd
  have := P_pos
  rw [mod_two _ (by omega), mod_two _ (by omega)]
  constructor <;> intro h <;> split at h <;> split <;> omega

open Bn254 in
/-- The G1 curve circuit (`g1_curve`): y^2 - x^3 - 3 mod p. -/
def g1curve (x y : Nat) : Nat := fsub (fsub (fmul y y) (fmul (fmul x x) x)) 3

open Bn254 in
theorem g1curve_eq (x y : Nat) : g1curve x y = 0 ↔ Spec.onCurve x y := by
  unfold g1curve Spec.onCurve
  rw [fsub_eq _ _ _ (fsub_lt _ _) (by decide) (by decide), show fadd 3 0 = 3 by decide,
    fsub_eq _ _ _ (fmul_lt _ _) (fmul_lt _ _) (by decide)]

/-! ## ecMul (0x07) -/

/-- The bn254 group order r (the scalar field). -/
def R : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

theorem R_prime : Prime.IsPrime R := Prime.bn254_r_prime

namespace Rt

/-- `g1_smul(x, y, s)`: s mod r; infinity if 0; else the window circuit `core`. -/
def g1smul (core : Nat → Nat → Nat → Nat × Nat) (x y s : Nat) : Nat × Nat :=
  let s := s % R
  if s = 0 then (0, 0) else core x y s

/-- `ec_mul`: the point check, infinity for infinity, else `g1_smul`. -/
def ecMul (core : Nat → Nat → Nat → Nat × Nat) (x y s : Nat) : Option (Nat × Nat) :=
  match Bn254.Rt.point x y with
  | none => none
  | some (x, y) => if x = 0 ∧ y = 0 then some (0, 0) else some (g1smul core x y s)

end Rt

/-- ecMul fails exactly on EIP-196's invalid points; the point at infinity
and a scalar that is 0 mod r give infinity; otherwise the circuit gets the
point and s mod r, which lies in (0, r). -/
theorem ecMul_eq (core : Nat → Nat → Nat → Nat × Nat) (x y s : Nat) :
    Rt.ecMul core x y s =
      if Bn254.Spec.valid x y then
        (if (x = 0 ∧ y = 0) ∨ s % R = 0 then some (0, 0) else some (core x y (s % R)))
      else none := by
  unfold Rt.ecMul
  rw [Bn254.point_eq]
  by_cases hv : Bn254.Spec.valid x y
  · rw [if_pos hv, if_pos hv]
    simp only [Rt.g1smul]
    by_cases hz : x = 0 ∧ y = 0
    · rw [if_pos hz, if_pos (Or.inl hz)]
    · rw [if_neg hz]
      by_cases hs : s % R = 0
      · rw [if_pos hs, if_pos (Or.inr hs)]
      · rw [if_neg hs, if_neg (fun h => h.elim hz hs)]
  · rw [if_neg hv, if_neg hv]

theorem scalar_range (s : Nat) (h : s % R ≠ 0) : 0 < s % R ∧ s % R < R :=
  ⟨Nat.pos_of_ne_zero h, Nat.mod_lt _ (by decide)⟩

/-- `nibbles(s)`: the 64 base-16 digits of s, most significant first (the
low u128 half's 32 digits, then the high half's, reversed). -/
def Rt.nibblesRev (w : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => w % 16 :: nibblesRev (w / 16) n

def Rt.nibbles (s : Nat) : List Nat :=
  (Rt.nibblesRev (s % 2 ^ 128) 32 ++ Rt.nibblesRev (s / 2 ^ 128) 32).reverse

/-- The value of digits, most significant first. -/
def val (ds : List Nat) : Nat := ds.foldl (fun a d => 16 * a + d) 0

theorem foldl_val (ds : List Nat) (a : Nat) : ds.foldl (fun a d => 16 * a + d) a = 16 ^ ds.length * a + val ds := by
  induction ds generalizing a with
  | nil => simp [val]
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons, val]
    rw [ih, ih (16 * 0 + d)]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_assoc]; omega

theorem val_append (a b : List Nat) : val (a ++ b) = 16 ^ b.length * val a + val b := by
  unfold val; rw [List.foldl_append, foldl_val]; rfl

theorem val_rev (w : Nat) : ∀ n, val (Rt.nibblesRev w n).reverse = w % 16 ^ n
  | 0 => by simp [Rt.nibblesRev, val, Nat.mod_one]
  | n + 1 => by
    simp only [Rt.nibblesRev, List.reverse_cons]
    rw [val_append, val_rev (w / 16) n]
    simp only [val, List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.pow_one]
    rw [Nat.pow_succ', Nat.mod_mul]; omega

theorem rev_len (w : Nat) : ∀ n, (Rt.nibblesRev w n).length = n
  | 0 => rfl
  | n + 1 => by simp [Rt.nibblesRev, rev_len (w / 16) n]

theorem rev_digits (w : Nat) : ∀ n, ∀ d ∈ Rt.nibblesRev w n, d < 16
  | 0 => by simp [Rt.nibblesRev]
  | n + 1 => by
    intro d hd
    simp only [Rt.nibblesRev, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ (by decide)
    · exact rev_digits _ n d hd

/-- The windows of `g1_smul` are the 64 base-16 digits of s. -/
theorem nibbles_eq (s : Nat) (hs : s < 2 ^ 256) :
    (Rt.nibbles s).length = 64 ∧ (∀ d ∈ Rt.nibbles s, d < 16) ∧ val (Rt.nibbles s) = s := by
  unfold Rt.nibbles
  refine ⟨by simp [rev_len], ?_, ?_⟩
  · intro d hd
    simp only [List.mem_reverse, List.mem_append] at hd
    rcases hd with hd | hd
    · exact rev_digits _ _ d hd
    · exact rev_digits _ _ d hd
  · rw [List.reverse_append, val_append, val_rev, val_rev, List.length_reverse, rev_len]
    have e : (16 : Nat) ^ 32 = 2 ^ 128 := by decide
    rw [e, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hs))]
    rw [Nat.mod_mod]
    exact Nat.div_add_mod s (2 ^ 128)

/-- The window loop of `g1_smul` on multiples of the point: the
accumulator is none (nothing added yet) or the multiple k; a digit d
doubles four times (16 k) and adds d (the table entry d P). -/
def stepM : Option Nat → Nat → Option Nat
  | none, d => if d = 0 then none else some d
  | some k, d => some (16 * k + d)

theorem sched_some (ds : List Nat) (k : Nat) : ds.foldl stepM (some k) = some (ds.foldl (fun a d => 16 * a + d) k) := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp only [List.foldl_cons, stepM, ih]

theorem sched_none (ds : List Nat) :
    ds.foldl stepM none = if val ds = 0 then none else some (val ds) := by
  induction ds with
  | nil => simp [val]
  | cons d ds ih =>
    simp only [List.foldl_cons, stepM]
    have hv : val (d :: ds) = 16 ^ ds.length * d + val ds := by
      unfold val; simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]; exact foldl_val ds d
    by_cases hd : d = 0
    · subst hd; rw [if_pos rfl, ih, hv, Nat.mul_zero, Nat.zero_add]
    · rw [if_neg hd, sched_some, hv, foldl_val]
      have hp : 0 < 16 ^ ds.length * d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_ne_zero hd)
      rw [if_neg (by omega)]

/-- The loop computes the scalar: s mod r as a multiple of the point. -/
theorem schedule_eq (s : Nat) (h : s % R ≠ 0) : (Rt.nibbles (s % R)).foldl stepM none = some (s % R) := by
  have hl : s % R < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [sched_none, (nibbles_eq _ hl).2.2, if_neg h]

theorem val_prefix (ds : List Nat) (i : Nat) : val (ds.take i) ≤ val ds := by
  have e := List.take_append_drop i ds
  conv => rhs; rw [← e]
  rw [val_append]
  have : 1 ≤ 16 ^ (ds.drop i).length := Nat.pow_pos (by decide)
  have := Nat.mul_le_mul_right (val (ds.take i)) this
  omega

/-- Every addition of the loop adds d P (0 < d < 16) to 16 k P with 0 < k
and 16 k + d at most the scalar. -/
theorem schedule_steps (s : Nat) (i : Nat) (k d : Nat) (hs : s % R ≠ 0)
    (hk : ((Rt.nibbles (s % R)).take i).foldl stepM none = some k)
    (hd : (Rt.nibbles (s % R))[i]? = some d) (hd0 : d ≠ 0) :
    0 < k ∧ 0 < d ∧ d < 16 ∧ 16 * k + d ≤ s % R ∧ s % R < R := by
  have hl : s % R < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨_, hdig, hval⟩ := nibbles_eq _ hl
  generalize Rt.nibbles (s % R) = ds at *
  rw [sched_none] at hk
  split at hk
  · cases hk
  · rename_i hne
    simp only [Option.some.injEq] at hk
    subst hk
    have hdm : d ∈ ds := List.mem_of_getElem? hd
    refine ⟨Nat.pos_of_ne_zero hne, Nat.pos_of_ne_zero hd0, hdig d hdm, ?_, Nat.mod_lt _ (by decide)⟩
    have hi : i < ds.length := by
      rcases Nat.lt_or_ge i ds.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hd; cases hd
    have e : ds.take (i + 1) = ds.take i ++ [d] := by
      rw [List.take_succ, hd]; rfl
    have := val_prefix ds (i + 1)
    rw [e] at this
    unfold val at this hval ⊢
    rw [List.foldl_append] at this
    simp only [List.foldl_cons, List.foldl_nil] at this
    omega

/-- With the point of order r (r is prime: `R_prime`), the two points of
each addition are distinct and not opposite: 16 k - d and 16 k + d are not
0 mod r. -/
theorem step_distinct (k d : Nat) (hk : 0 < k) (hd : 0 < d) (hd' : d < 16) (hl : 16 * k + d < R) :
    (16 * k - d) % R ≠ 0 ∧ (16 * k + d) % R ≠ 0 := by
  constructor
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt hl]; omega

/-! ## ecPairing (0x08) -/

namespace Pairing
open Bn254

/-- One 192-byte record: the G1 point (x, y) and the G2 point, as the input
words in order (x, y, x_im, x_re, y_im, y_re). -/
structure Rec where
  x : Nat
  y : Nat
  xi : Nat
  xr : Nat
  yi : Nat
  yr : Nat

/-- The record's six words (`word(input, 6k + j)`). -/
def recAt (w : Nat → Nat) (k : Nat) : Rec :=
  ⟨w (6 * k), w (6 * k + 1), w (6 * k + 2), w (6 * k + 3), w (6 * k + 4), w (6 * k + 5)⟩

/-- The loop body of `pairing`: `g2ok` is the twist equation and subgroup
test (circuits). `some none`: a pair with a point at infinity, skipped. -/
def Rt.rec (g2ok : Rec → Bool) (r : Rec) : Option (Option Rec) :=
  if r.x ≥ P ∨ r.y ≥ P ∨ r.xr ≥ P ∨ r.xi ≥ P ∨ r.yr ≥ P ∨ r.yi ≥ P then none else
  let pInf := r.x = 0 ∧ r.y = 0
  if ¬ pInf ∧ g1curve r.x r.y ≠ 0 then none else
  let qInf := r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0
  if ¬ qInf ∧ ¬ g2ok r = true then none else
  if pInf ∨ qInf then some none else some (some r)

/-- Keep a pair that has no point at infinity. -/
def pushSome (acc : List Rec) : Option Rec → List Rec
  | some r => acc ++ [r]
  | none => acc

/-- `pairing(input)`: the length check, the loop, then 1 if no pair is left
or the pairing check `check` (Miller loop and final exponentiation) holds. -/
def Rt.pairing (g2ok : Rec → Bool) (check : List Rec → Bool) (w : Nat → Nat) (len : Nat) : Option Nat :=
  if len % 192 ≠ 0 then none else
  match loopN (fun k => Rt.rec g2ok (recAt w k)) pushSome
      (len / 192) 0 [] with
  | none => none
  | some pairs => some (if pairs = [] ∨ check pairs then 1 else 0)

/-- EIP-197's input validity for one pair: coordinates below p; the G1
point (0, 0) or on y^2 = x^3 + 3; the G2 point 0 or valid (`g2ok`). -/
abbrev Spec.valid (g2ok : Rec → Bool) (r : Rec) : Prop :=
  r.x < P ∧ r.y < P ∧ r.xr < P ∧ r.xi < P ∧ r.yr < P ∧ r.yi < P ∧
  ((r.x = 0 ∧ r.y = 0) ∨ Bn254.Spec.onCurve r.x r.y) ∧
  ((r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0) ∨ g2ok r = true)

abbrev Spec.nonInf (r : Rec) : Prop := ¬ (r.x = 0 ∧ r.y = 0) ∧ ¬ (r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0)


theorem rec_eq (g2ok : Rec → Bool) (r : Rec) :
    Rt.rec g2ok r = if Spec.valid g2ok r then (if Spec.nonInf r then some (some r) else some none) else none := by
  unfold Rt.rec Spec.valid Spec.nonInf
  by_cases h1 : r.x ≥ P ∨ r.y ≥ P ∨ r.xr ≥ P ∨ r.xi ≥ P ∨ r.yr ≥ P ∨ r.yi ≥ P
  · rw [if_pos h1, if_neg (by omega)]
  rw [if_neg h1]
  simp only
  have hx : r.x < P := by omega
  have hy : r.y < P := by omega
  have gc := g1curve_eq r.x r.y
  by_cases h2 : ¬ (r.x = 0 ∧ r.y = 0) ∧ g1curve r.x r.y ≠ 0
  · rw [if_pos h2, if_neg]
    rintro ⟨_, _, _, _, _, _, h | h, _⟩
    · exact h2.1 h
    · exact h2.2 (gc.mpr h)
  rw [if_neg h2]
  have hc : (r.x = 0 ∧ r.y = 0) ∨ Bn254.Spec.onCurve r.x r.y := by
    by_cases hz : r.x = 0 ∧ r.y = 0
    · exact Or.inl hz
    · exact Or.inr (gc.mp (by
        apply Classical.byContradiction; intro hne; exact h2 ⟨hz, hne⟩))
  by_cases h3 : ¬ (r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0) ∧ ¬ g2ok r = true
  · rw [if_pos h3, if_neg]
    rintro ⟨_, _, _, _, _, _, _, h | h⟩
    · exact h3.1 h
    · exact h3.2 h
  rw [if_neg h3]
  have hq : (r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0) ∨ g2ok r = true := by
    by_cases hz : r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0
    · exact Or.inl hz
    · exact Or.inr (by apply Classical.byContradiction; intro hne; exact h3 ⟨hz, hne⟩)
  have hv : Spec.valid g2ok r := ⟨by omega, by omega, by omega, by omega, by omega, by omega, hc, hq⟩
  rw [if_pos hv]
  by_cases h4 : (r.x = 0 ∧ r.y = 0) ∨ (r.xr = 0 ∧ r.xi = 0 ∧ r.yr = 0 ∧ r.yi = 0)
  · rw [if_pos h4, if_neg]
    rintro ⟨a, b⟩; rcases h4 with h | h
    · exact a h
    · exact b h
  · rw [if_neg h4, if_pos]
    exact ⟨fun h => h4 (Or.inl h), fun h => h4 (Or.inr h)⟩

/-- EIP-197: fail on a length that is not a multiple of 192 or on an invalid
pair; otherwise the pairs without a point at infinity, in order, and 1 if
there are none or their pairing product is 1. -/
def Spec.pairing (g2ok : Rec → Bool) (check : List Rec → Bool) (w : Nat → Nat) (len : Nat) : Option Nat :=
  if len % 192 = 0 ∧ ∀ k, k < len / 192 → Spec.valid g2ok (recAt w k) then
    let pairs := (List.range (len / 192)).filterMap
      (fun k => if Spec.nonInf (recAt w k) then some (recAt w k) else none)
    some (if pairs = [] ∨ check pairs then 1 else 0)
  else none

theorem fold_filter (w : Nat → Nat) (g2ok : Rec → Bool) (ks : List Nat) (acc : List Rec)
    (hv : ∀ k ∈ ks, Spec.valid g2ok (recAt w k)) :
    ks.foldl (foldChk (fun k => Rt.rec g2ok (recAt w k)) pushSome) acc =
      acc ++ ks.filterMap (fun k => if Spec.nonInf (recAt w k) then some (recAt w k) else none) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    have ih' := fun acc => ih acc (fun k' h => hv k' (by simp [h]))
    have hvk := hv k (by simp)
    by_cases hn : Spec.nonInf (recAt w k)
    · have : foldChk (fun k => Rt.rec g2ok (recAt w k)) pushSome acc k = acc ++ [recAt w k] := by
        simp only [foldChk, rec_eq, if_pos hvk, if_pos hn, pushSome]
      rw [this, ih', if_pos hn]; simp
    · have : foldChk (fun k => Rt.rec g2ok (recAt w k)) pushSome acc k = acc := by
        simp only [foldChk, rec_eq, if_pos hvk, if_neg hn, pushSome]
      rw [this, ih', if_neg hn]

/-- ecPairing's guards and output are EIP-197's. -/
theorem pairing_eq (g2ok : Rec → Bool) (check : List Rec → Bool) (w : Nat → Nat) (len : Nat) :
    Rt.pairing g2ok check w len = Spec.pairing g2ok check w len := by
  unfold Rt.pairing Spec.pairing
  by_cases hl : len % 192 = 0
  · rw [if_neg (by omega)]
    rw [loopN_eq]
    have e : (∀ j ∈ List.range' 0 (len / 192), (Rt.rec g2ok (recAt w j)).isSome) ↔
        ∀ k, k < len / 192 → Spec.valid g2ok (recAt w k) := by
      constructor
      · intro h k hk
        have := h k (by simp [List.mem_range'_1]; omega)
        rw [rec_eq] at this
        by_cases hv : Spec.valid g2ok (recAt w k)
        · exact hv
        · rw [if_neg hv] at this; cases this
      · intro h k hk
        simp [List.mem_range'_1] at hk
        rw [rec_eq, if_pos (h k (by omega))]
        split <;> rfl
    by_cases hv : ∀ k, k < len / 192 → Spec.valid g2ok (recAt w k)
    · rw [if_pos (e.mpr hv), if_pos ⟨hl, hv⟩]
      have hf := fold_filter w g2ok (List.range' 0 (len / 192)) []
        (fun k hk => hv k (by simp [List.mem_range'_1] at hk; omega))
      rw [List.nil_append] at hf
      rw [List.range_eq_range']
      rw [hf]
    · rw [if_neg (fun h => hv (e.mp h)), if_neg (fun h => hv h.2)]
  · rw [if_pos hl, if_neg (fun h => hl h.1)]

end Pairing

/-! ## KZG point evaluation (0x0a) -/

namespace Kzg

/-- BLS12-381's base field prime p and group order r (`P_HI`, `P_LO`, `R`). -/
def P_HI : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd7
def P_LO : Nat := 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def BLS_P : Nat := P_HI * 2 ^ 256 + P_LO
def R : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- EIP-4844's constants. -/
def BLS_MODULUS : Nat := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def FIELD_ELEMENTS_PER_BLOB : Nat := 4096

theorem R_eq : R = BLS_MODULUS := by decide
theorem P_eq : BLS_P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab := by
  decide

/-- The versioned hash `kzg` compares the first word with:
`(h & mask) | (0x01 << 248)`, h the sha256 digest of the commitment. -/
def Rt.versioned (h : Nat) : Nat :=
  (h &&& 0x00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) |||
    0x0100000000000000000000000000000000000000000000000000000000000000

/-- EIP-4844 `kzg_to_versioned_hash`: the byte 0x01, then bytes 1..31 of
sha256(commitment), as a big-endian word. -/
def Spec.versioned (h : Nat) : Nat := 1 * 256 ^ 31 + h % 256 ^ 31

theorem versioned_eq (h : Nat) : Rt.versioned h = Spec.versioned h := by
  unfold Rt.versioned Spec.versioned
  have m : (0x00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : Nat) = 2 ^ 248 - 1 := by decide
  have o : (0x0100000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 248 := by decide
  rw [m, o, Nat.and_two_pow_sub_one_eq_mod, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have : (256 : Nat) ^ 31 = 2 ^ 248 := by decide
  rw [this]; omega

/-- The early returns of `kzg` before the points are read. True means: go on. -/
def Rt.pre (len w0 h z y : Nat) : Bool :=
  if len != 192 then false
  else if w0 != Rt.versioned h then false
  else if z ≥ R || y ≥ R then false
  else true

/-- EIP-4844: 192 bytes of input; the versioned hash matches the
commitment; z and y are canonical field elements (below BLS_MODULUS). -/
def Spec.pre (len w0 h z y : Nat) : Prop :=
  len = 192 ∧ w0 = Spec.versioned h ∧ z < BLS_MODULUS ∧ y < BLS_MODULUS

theorem kzg_pre_eq (len w0 h z y : Nat) : Rt.pre len w0 h z y = true ↔ Spec.pre len w0 h z y := by
  unfold Rt.pre Spec.pre
  rw [← versioned_eq, ← R_eq]
  by_cases h1 : len = 192
  · subst h1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases h2 : w0 = Rt.versioned h
    · subst h2
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      split
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        simp only [Bool.false_eq_true, false_iff, not_and]
        omega
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        simp only [true_iff]
        omega
    · have : (w0 != Rt.versioned h) = true := by simp only [bne_iff_ne]; exact h2
      rw [this]
      simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro e; exact absurd e h2
  · have : (len != 192) = true := by simp only [bne_iff_ne]; exact h1
    rw [this]
    simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro e; exact absurd e h1

/-- `read_compressed`'s decisions on the 48 bytes: hi is the first 16, lo
the other 32. `none`: reject; `some none`: the point at infinity;
`some (some (x, sign))`: decompress x with the sign flag. -/
def Rt.head (hi lo : Nat) : Option (Option (Nat × Bool)) :=
  let compressed := hi / (2 ^ 125 * 4) == 1
  let infinity := (hi / (2 ^ 125 * 2)) % 2 == 1
  let largest := (hi / 2 ^ 125) % 2 == 1
  if !compressed || (largest && infinity) then none else
  let xh := hi % 2 ^ 125
  if infinity then (if xh == 0 && lo == 0 then some none else none) else
  if xh > P_HI || (xh == P_HI && lo ≥ P_LO) then none else
  some (some (xh * 2 ^ 256 + lo, largest))

/-- The ZCash compressed format (as EIP-4844's KZG library reads it), on the
48-byte big-endian value v: bit 383 the compression flag (must be set),
bit 382 the infinity flag, bit 381 the sign flag, x the low 381 bits.
Infinity needs the sign flag and x zero; otherwise x must be below p. -/
def Spec.head (v : Nat) : Option (Option (Nat × Bool)) :=
  let c := v / 2 ^ 383 % 2
  let i := v / 2 ^ 382 % 2
  let s := v / 2 ^ 381 % 2
  let x := v % 2 ^ 381
  if c ≠ 1 then none
  else if i = 1 then (if s = 0 ∧ x = 0 then some none else none)
  else if x < BLS_P then some (some (x, s = 1)) else none

theorem compressed_eq (hi lo : Nat) (hh : hi < 2 ^ 128) (hl : lo < 2 ^ 256) :
    Rt.head hi lo = Spec.head (hi * 2 ^ 256 + lo) := by
  unfold Rt.head Spec.head
  have e1 : (hi * 2 ^ 256 + lo) / 2 ^ 383 = hi / 2 ^ 127 := by
    rw [show (2 : Nat) ^ 383 = 2 ^ 256 * 2 ^ 127 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
  have e2 : (hi * 2 ^ 256 + lo) / 2 ^ 382 = hi / 2 ^ 126 := by
    rw [show (2 : Nat) ^ 382 = 2 ^ 256 * 2 ^ 126 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
  have e3 : (hi * 2 ^ 256 + lo) / 2 ^ 381 = hi / 2 ^ 125 := by
    rw [show (2 : Nat) ^ 381 = 2 ^ 256 * 2 ^ 125 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
  have e4 : (hi * 2 ^ 256 + lo) % 2 ^ 381 = hi % 2 ^ 125 * 2 ^ 256 + lo := by
    rw [show (2 : Nat) ^ 381 = 2 ^ 125 * 2 ^ 256 by rw [← Nat.pow_add]]
    have hm := Nat.div_add_mod hi (2 ^ 125)
    have hlt : hi % 2 ^ 125 * 2 ^ 256 + lo < 2 ^ 125 * 2 ^ 256 := by
      have : hi % 2 ^ 125 * 2 ^ 256 + 2 ^ 256 ≤ 2 ^ 125 * 2 ^ 256 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos _))
      omega
    have ex : hi * 2 ^ 256 + lo = (hi % 2 ^ 125 * 2 ^ 256 + lo) + hi / 2 ^ 125 * (2 ^ 125 * 2 ^ 256) := by
      conv => lhs; rw [← hm]
      generalize hi / 2 ^ 125 = q
      generalize hi % 2 ^ 125 = m
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    rw [ex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [e1, e2, e3, e4]
  have c1 : hi / (2 ^ 125 * 4) = hi / 2 ^ 127 := by rw [show (2 : Nat) ^ 125 * 4 = 2 ^ 127 by decide]
  have c2 : hi / (2 ^ 125 * 2) = hi / 2 ^ 126 := by rw [show (2 : Nat) ^ 125 * 2 = 2 ^ 126 by decide]
  rw [c1, c2]
  have hc : hi / 2 ^ 127 < 2 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hh)
  have hc' : hi / 2 ^ 127 % 2 = hi / 2 ^ 127 := Nat.mod_eq_of_lt hc
  rw [hc']
  have hx : hi % 2 ^ 125 < 2 ^ 125 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : BLS_P = P_HI * 2 ^ 256 + P_LO := rfl
  have hpl : P_LO < 2 ^ 256 := by decide
  -- x < p, digit-wise
  have xlt : ∀ xh, (hi % 2 ^ 125 = xh) → (xh * 2 ^ 256 + lo < BLS_P ↔ ¬ (xh > P_HI ∨ (xh = P_HI ∧ lo ≥ P_LO))) := by
    intro xh _
    rw [hp]
    constructor
    · intro h c
      rcases c with c | ⟨rfl, c⟩
      · have : (P_HI + 1) * 2 ^ 256 ≤ xh * 2 ^ 256 := Nat.mul_le_mul_right _ c
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · omega
    · intro h
      rcases Nat.lt_or_ge xh P_HI with c | c
      · have : (xh + 1) * 2 ^ 256 ≤ P_HI * 2 ^ 256 := Nat.mul_le_mul_right _ c
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : xh = P_HI := by omega
        subst this; omega
  by_cases cc : hi / 2 ^ 127 = 1
  · simp only [cc, beq_self_eq_true, Bool.not_true, Bool.false_or, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases ci : hi / 2 ^ 126 % 2 = 1
    · by_cases cs : hi / 2 ^ 125 % 2 = 1
      · simp [ci, cs]
      · have cs0 : hi / 2 ^ 125 % 2 = 0 := by omega
        simp only [ci, cs0, beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          true_and]
        by_cases z : hi % 2 ^ 125 = 0 ∧ lo = 0
        · simp [z.1, z.2]
        · have z' : (hi % 2 ^ 125 == 0 && lo == 0) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have : ¬ (hi % 2 ^ 125 * 2 ^ 256 + lo = 0) := by
            intro e; apply z
            have e' := Nat.add_eq_zero_iff.mp e
            rcases Nat.mul_eq_zero.mp e'.1 with h | h
            · exact ⟨h, e'.2⟩
            · exact absurd (Nat.pow_eq_zero.mp h).1 (by decide)
          simp only [z', this, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          split <;> rfl
    · have ci0 : hi / 2 ^ 126 % 2 = 0 := by omega
      simp only [ci0, show ((0 : Nat) == 1) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
      have := xlt (hi % 2 ^ 125) rfl
      by_cases c : hi % 2 ^ 125 > P_HI ∨ (hi % 2 ^ 125 = P_HI ∧ lo ≥ P_LO)
      · have c' : (hi % 2 ^ 125 > P_HI || (hi % 2 ^ 125 == P_HI && decide (lo ≥ P_LO))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]; exact c
        rw [if_pos c', if_neg (fun h => (this.mp h) c)]
      · have c' : (hi % 2 ^ 125 > P_HI || (hi % 2 ^ 125 == P_HI && decide (lo ≥ P_LO))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          omega
        rw [if_neg (by rw [c']; exact Bool.false_ne_true), if_pos (this.mpr c)]
        by_cases q : hi / 2 ^ 125 % 2 = 1 <;> simp [q]
  · have : hi / 2 ^ 127 = 0 := by omega
    simp [this]

/-- The output: `push_chunk(0), push_chunk(4096), push_chunk(R.high),
push_chunk(R.low)`, read as two words. -/
def Rt.out : List Nat := [0 * 2 ^ 128 + 4096, R / 2 ^ 128 * 2 ^ 128 + R % 2 ^ 128]

/-- EIP-4844: the output is FIELD_ELEMENTS_PER_BLOB and BLS_MODULUS as
32-byte big-endian words. -/
theorem kzg_out : Rt.out = [FIELD_ELEMENTS_PER_BLOB, BLS_MODULUS] := by decide

end Kzg

/-! ## EIP-2537 (0x0b..0x11) -/

namespace Bls
open Kzg

/-- `read_fp`'s rejection test on the two words hi, lo of a 64-byte element. -/
def Rt.fpBad (hi lo : Nat) : Bool :=
  hi / 2 ^ 128 != 0 || hi % 2 ^ 128 > P_HI || (hi % 2 ^ 128 == P_HI && lo ≥ P_LO)

/-- EIP-2537: a field element is 64 bytes big-endian, its value below p
(which implies its top 16 bytes are zero). -/
theorem read_fp_eq (hi lo : Nat) (hh : hi < 2 ^ 256) (hl : lo < 2 ^ 256) :
    Rt.fpBad hi lo = false ↔ hi * 2 ^ 256 + lo < BLS_P := by
  unfold Rt.fpBad
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  have hp : BLS_P = P_HI * 2 ^ 256 + P_LO := rfl
  have hpl : P_LO < 2 ^ 256 := by decide
  have hph : P_HI < 2 ^ 128 := by decide
  rw [hp]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hi' : hi = hi % 2 ^ 128 := by
      have := Nat.div_add_mod hi (2 ^ 128); rw [h1, Nat.mul_zero, Nat.zero_add] at this; exact this.symm
    rw [hi']
    rcases Nat.lt_or_ge (hi % 2 ^ 128) P_HI with c | c
    · have : (hi % 2 ^ 128 + 1) * 2 ^ 256 ≤ P_HI * 2 ^ 256 := Nat.mul_le_mul_right _ c
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have e : hi % 2 ^ 128 = P_HI := by omega
      rw [e]
      rcases h3 with h3 | h3
      · exact absurd e h3
      · omega
  · intro h
    have hlt : hi ≤ P_HI := by
      apply Classical.byContradiction; intro c
      have : (P_HI + 1) * 2 ^ 256 ≤ hi * 2 ^ 256 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h1 : hi / 2 ^ 128 = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : hi % 2 ^ 128 = hi := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    refine ⟨⟨rfl, by omega⟩, ?_⟩
    by_cases e : hi = P_HI
    · subst e; right; omega
    · left; exact e

/-- `to_u384(h, l)`: the circuits' four 96-bit limbs of h * 2^256 + l. -/
def Rt.toU384 (h l : Nat) : Nat × Nat × Nat × Nat :=
  let r := l / 2 ^ 96
  (l % 2 ^ 96, r % 2 ^ 96, r / 2 ^ 96 + (h % 2 ^ 32) * 2 ^ 64, h / 2 ^ 32)

def limbsVal (x : Nat × Nat × Nat × Nat) : Nat := x.1 + x.2.1 * 2 ^ 96 + x.2.2.1 * 2 ^ 192 + x.2.2.2 * 2 ^ 288

/-- Every limb fits 96 bits (each `try_into().unwrap()` succeeds) and the
limbs hold h * 2^256 + l. -/
theorem to_u384_eq (h l : Nat) (hh : h < 2 ^ 128) (hl : l < 2 ^ 256) :
    let x := Rt.toU384 h l
    x.1 < 2 ^ 96 ∧ x.2.1 < 2 ^ 96 ∧ x.2.2.1 < 2 ^ 96 ∧ x.2.2.2 < 2 ^ 96 ∧ limbsVal x = h * 2 ^ 256 + l := by
  simp only [Rt.toU384, limbsVal]
  have a := Nat.div_add_mod l (2 ^ 96)
  have b := Nat.div_add_mod (l / 2 ^ 96) (2 ^ 96)
  have c := Nat.div_add_mod h (2 ^ 32)
  have l2 : l / 2 ^ 96 / 2 ^ 96 < 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, ← Nat.pow_add]; exact hl)
  have h3 : h / 2 ^ 32 < 2 ^ 96 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hh)
  have hm : h % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _), ?_, h3, ?_⟩
  · have : h % 2 ^ 32 * 2 ^ 64 ≤ (2 ^ 32 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have e : (2 ^ 32 - 1) * 2 ^ 64 + 2 ^ 64 = (2 : Nat) ^ 96 := by decide
    omega
  · generalize l / 2 ^ 96 / 2 ^ 96 = q at *
    generalize l / 2 ^ 96 % 2 ^ 96 = m1 at *
    generalize l % 2 ^ 96 = m0 at *
    generalize h / 2 ^ 32 = g at *
    generalize h % 2 ^ 32 = n at *
    subst c
    rw [← a, ← b]
    have e1 : (2 : Nat) ^ 192 = 2 ^ 96 * 2 ^ 96 := by rw [← Nat.pow_add]
    have e2 : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by rw [← Nat.pow_add]
    have e3 : (2 : Nat) ^ 288 = 2 ^ 32 * 2 ^ 256 := by rw [← Nat.pow_add]
    rw [e3, e2, e1]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

/-- `from_u384(v)`: (v / 2^256, v % 2^256) from the limbs. -/
def Rt.fromU384 (x : Nat × Nat × Nat × Nat) : Nat × Nat :=
  let lo := x.1 + x.2.1 * 2 ^ 96 + (x.2.2.1 % 2 ^ 64) * 2 ^ 96 * 2 ^ 96
  let hi := x.2.2.1 / 2 ^ 64 + x.2.2.2 * 2 ^ 32
  (hi, lo)

/-- `from_u384` inverts `to_u384`. -/
theorem from_u384_eq (h l : Nat) (hh : h < 2 ^ 128) (hl : l < 2 ^ 256) :
    Rt.fromU384 (Rt.toU384 h l) = (h, l) := by
  simp only [Rt.fromU384, Rt.toU384, Prod.mk.injEq]
  have l2 : l / 2 ^ 96 / 2 ^ 96 < 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, ← Nat.pow_add]; exact hl)
  have hm : h % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have k1 : (l / 2 ^ 96 / 2 ^ 96 + h % 2 ^ 32 * 2 ^ 64) % 2 ^ 64 = l / 2 ^ 96 / 2 ^ 96 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l2]
  have k2 : (l / 2 ^ 96 / 2 ^ 96 + h % 2 ^ 32 * 2 ^ 64) / 2 ^ 64 = h % 2 ^ 32 := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l2, Nat.zero_add]
  rw [k1, k2]
  constructor
  · have := Nat.div_add_mod h (2 ^ 32); rw [Nat.mul_comm] at this; omega
  · have a := Nat.div_add_mod l (2 ^ 96)
    have b := Nat.div_add_mod (l / 2 ^ 96) (2 ^ 96)
    rw [Nat.mul_assoc]
    generalize l / 2 ^ 96 / 2 ^ 96 = q at *
    generalize l / 2 ^ 96 % 2 ^ 96 = m1 at *
    generalize l % 2 ^ 96 = m0 at *
    rw [← b] at a
    rw [Nat.mul_add, ← Nat.mul_assoc] at a
    rw [← a, Nat.mul_comm (2 ^ 96 * 2 ^ 96), Nat.mul_comm m1]
    omega

/-- `push_fp(b, v)`: chunks 0, hi, lo.high, lo.low, i.e. the words hi and
lo: the 64-byte big-endian encoding of v = hi * 2^256 + lo, whose top 16
bytes are zero (v < 2^384). -/
def Rt.pushFp (hi lo : Nat) : List Nat := [0 * 2 ^ 128 + hi, lo / 2 ^ 128 * 2 ^ 128 + lo % 2 ^ 128]

theorem push_fp_eq (h l : Nat) (hh : h < 2 ^ 128) (hl : l < 2 ^ 256) :
    let v := h * 2 ^ 256 + l
    Rt.pushFp h l = [v / 2 ^ 256, v % 2 ^ 256] ∧ v / 2 ^ 256 < 2 ^ 128 := by
  simp only [Rt.pushFp]
  have e1 : (h * 2 ^ 256 + l) / 2 ^ 256 = h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
  have e2 : (h * 2 ^ 256 + l) % 2 ^ 256 = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  rw [e1, e2]
  refine ⟨?_, hh⟩
  have := Nat.div_add_mod l (2 ^ 128)
  simp only [Nat.zero_mul, Nat.zero_add, List.cons.injEq, and_true, true_and]
  rw [Nat.mul_comm]; exact this

/-- The operations of EIP-2537 and their sizes: a field element is 64
bytes, a G1 point two (128), a G2 point four (256), a scalar 32. -/
inductive Op | g1add | g1msm | g2add | g2msm | pairing | mapFp | mapFp2

/-- The length checks of `g1add`, `g2add`, `g1msm`, `g2msm`, `pairing`,
`map_fp_to_g1`, `map_fp2_to_g2`. -/
def Rt.lenOk : Op → Nat → Bool
  | .g1add, l => l == 256
  | .g2add, l => l == 512
  | .g1msm, l => !(l == 0 || l % 160 != 0)
  | .g2msm, l => !(l == 0 || l % 288 != 0)
  | .pairing, l => !(l == 0 || l % 384 != 0)
  | .mapFp, l => l == 64
  | .mapFp2, l => l == 128

def FP : Nat := 64
def G1 : Nat := 2 * FP
def G2 : Nat := 4 * FP
def SCALAR : Nat := 32

/-- EIP-2537's input sizes: two points for the additions, k >= 1 records of
(point, scalar) for the MSMs and of (G1, G2) for the pairing, one Fp or
Fp2 element for the maps. -/
def Spec.lenOk : Op → Nat → Prop
  | .g1add, l => l = 2 * G1
  | .g2add, l => l = 2 * G2
  | .g1msm, l => ∃ k, 1 ≤ k ∧ l = k * (G1 + SCALAR)
  | .g2msm, l => ∃ k, 1 ≤ k ∧ l = k * (G2 + SCALAR)
  | .pairing, l => ∃ k, 1 ≤ k ∧ l = k * (G1 + G2)
  | .mapFp, l => l = FP
  | .mapFp2, l => l = 2 * FP

theorem lengths_eq (op : Op) (l : Nat) : Rt.lenOk op l = true ↔ Spec.lenOk op l := by
  have hrec : ∀ n, 0 < n → ((!(l == 0 || l % n != 0)) = true ↔ ∃ k, 1 ≤ k ∧ l = k * n) := by
    intro n hn
    have hb : (!(l == 0 || l % n != 0)) = true ↔ (l ≠ 0 ∧ l % n = 0) := by
      cases h0 : l == 0 <;> cases h1 : l % n != 0 <;> simp_all
    rw [hb]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l / n, by
        apply Classical.byContradiction; intro c
        have : l / n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le c)
        have := Nat.div_add_mod l n; rw [h2, ‹l / n = 0›] at this; omega,
        by have := Nat.div_add_mod l n; rw [h2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, Nat.mul_mod_left _ _⟩
      have := Nat.mul_le_mul hk (show 1 ≤ n by omega); omega
  cases op <;> simp only [Rt.lenOk, Spec.lenOk, G1, G2, FP, SCALAR]
  · simp
  · exact hrec 160 (by decide)
  · simp
  · exact hrec 288 (by decide)
  · exact hrec 384 (by decide)
  · simp
  · simp

/-- The MSM and pairing loops (`g1msm`, `g2msm`, `pairing`): record i at
offset i * size is read and checked by `chk` (`read_g1` / `read_g2` and the
subgroup tests: circuits); the loop fails exactly when a record is
rejected and otherwise folds the records in input order. -/
theorem records_eq {γ δ : Type} (chk : Nat → Option γ) (step : δ → γ → δ) (k : Nat) (acc : δ) :
    loopN chk step k 0 acc =
      if ∀ j ∈ List.range k, (chk j).isSome then
        some ((List.range k).foldl (foldChk chk step) acc)
      else none := by
  rw [loopN_eq, List.range_eq_range']

end Bls

end Hyperdrive.PrecompileProof.Guards
