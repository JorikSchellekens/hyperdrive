import Hyperdrive.Precompiles.Prime

/-!
# ecAdd (precompile 0x06) is EIP-196's point addition

`runtime/rt/bn254.cairo`: alt_bn128 (bn254) points in affine coordinates
over F_p, (0, 0) the point at infinity. This file proves:

- the field operations: `add` (one conditional subtraction, no u256
  overflow since P < 2^254) and `sub` are addition and subtraction mod P
  (`add_eq`, `sub_eq`);
- `point` accepts exactly EIP-196's valid points: coordinates below P, and
  either (0, 0) or y^2 = x^3 + 3 mod P (`point_eq`);
- `plus` is the group law (`plus_eq`): infinity is the identity, P + (-P)
  = infinity, P + P the tangent rule, otherwise the chord rule, with the
  slope as a field quotient.

Trusted (corelib, checked by multiplication there): `u256_mul_mod_n` is
x * y mod P and `u256_div_mod_n(a, b)` returns some q < P with
q * b = a mod P whenever b is not 0 mod P (`DivOk`; the precompile
panics only if it returns None). P is prime (`P_prime`, a Pocklington
certificate checked by the kernel in Prime.lean), so Euclid's lemma holds
(`euclid`): for two valid points with x1 = x2, y1 != y2 implies y2 = -y1.

ecMul (0x07) runs `rt::pairing::g1_smul`, a fixed-window double-and-add
on the modular-arithmetic builtins: its correctness rests on the
associativity of the curve's group law, which is not proved here
(tested against revm).
-/

namespace Hyperdrive.PrecompileProof.Bn254

def P : Nat := 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

/-- Field operations on representatives below P. -/
def fadd (a b : Nat) : Nat := (a + b) % P
def fsub (a b : Nat) : Nat := (a + (P - b)) % P
def fmul (a b : Nat) : Nat := a * b % P

/-- The corelib contract of `u256_div_mod_n` modulo P, for a division
function `dv`. -/
def DivOk (dv : Nat → Nat → Nat) : Prop := ∀ a b, b % P ≠ 0 → dv a b < P ∧ dv a b * b % P = a % P

/-- Euclid's lemma for P (P is prime). -/
def Euclid : Prop := ∀ a b, a * b % P = 0 → a % P = 0 ∨ b % P = 0

/-- P is prime: the kernel-checked Pocklington certificate. -/
theorem P_prime : Prime.IsPrime P := Prime.bn254_p_prime

theorem euclid : Euclid := fun a b h => by
  rcases P_prime.dvd_mul (Nat.dvd_of_mod_eq_zero h) with h | h
  · exact Or.inl (Nat.mod_eq_zero_of_dvd h)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd h)

/-! ## EIP-196 -/
namespace Spec

abbrev onCurve (x y : Nat) : Prop := fmul y y = fadd (fmul (fmul x x) x) 3

/-- A valid input point: coordinates below P, infinity or on the curve. -/
abbrev valid (x y : Nat) : Prop := x < P ∧ y < P ∧ ((x = 0 ∧ y = 0) ∨ onCurve x y)

def dbl (dv : Nat → Nat → Nat) (p : Nat × Nat) : Nat × Nat :=
  let (x, y) := p
  let l := dv (fmul 3 (fmul x x)) (fadd y y)
  let x3 := fsub (fsub (fmul l l) x) x
  (x3, fsub (fmul l (fsub x x3)) y)

def chord (dv : Nat → Nat → Nat) (p q : Nat × Nat) : Nat × Nat :=
  let (x1, y1) := p
  let (x2, y2) := q
  let l := dv (fsub y2 y1) (fsub x2 x1)
  let x3 := fsub (fsub (fmul l l) x1) x2
  (x3, fsub (fmul l (fsub x1 x3)) y1)

/-- The group law in affine coordinates. -/
def add (dv : Nat → Nat → Nat) (p q : Nat × Nat) : Nat × Nat :=
  if p = (0, 0) then q
  else if q = (0, 0) then p
  else if p.1 = q.1 then (if fadd p.2 q.2 = 0 then (0, 0) else dbl dv p)
  else chord dv p q

end Spec

/-! ## The runtime, transcribed -/
namespace Rt

/-- `add`: `s = a + b; if s >= P { s - P } else { s }`. -/
def add (a b : Nat) : Nat := let s := a + b; if s ≥ P then s - P else s

/-- `sub`: `if a >= b { a - b } else { a + (P - b) }`. -/
def sub (a b : Nat) : Nat := if a ≥ b then a - b else a + (P - b)

/-- `mul`: `u256_mul_mod_n(a, b, P)`. -/
def mul (a b : Nat) : Nat := a * b % P

/-- `point(x, y)`. -/
def point (x y : Nat) : Option (Nat × Nat) :=
  if x ≥ P ∨ y ≥ P then none
  else if x = 0 ∧ y = 0 then some (0, 0)
  else if mul y y ≠ add (mul (mul x x) x) 3 then none
  else some (x, y)

def double (dv : Nat → Nat → Nat) (p : Nat × Nat) : Nat × Nat :=
  let (x, y) := p
  if y = 0 then (0, 0) else
  let l := dv (mul 3 (mul x x)) (add y y)
  let x3 := sub (sub (mul l l) x) x
  (x3, sub (mul l (sub x x3)) y)

def plus (dv : Nat → Nat → Nat) (p q : Nat × Nat) : Nat × Nat :=
  let (x1, y1) := p
  let (x2, y2) := q
  if x1 = 0 ∧ y1 = 0 then q else
  if x2 = 0 ∧ y2 = 0 then p else
  if x1 = x2 then (if y1 = y2 then double dv p else (0, 0)) else
  let l := dv (sub y2 y1) (sub x2 x1)
  let x3 := sub (sub (mul l l) x1) x2
  (x3, sub (mul l (sub x1 x3)) y1)

/-- `ec_add`: both points valid, then their sum. -/
def ecAdd (dv : Nat → Nat → Nat) (x1 y1 x2 y2 : Nat) : Option (Nat × Nat) :=
  match point x1 y1, point x2 y2 with
  | some p, some q => some (plus dv p q)
  | _, _ => none

end Rt

/-! ## Agreement -/

theorem add_eq (a b : Nat) (ha : a < P) (hb : b < P) : Rt.add a b = fadd a b := by
  unfold Rt.add fadd
  simp only
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem sub_eq (a b : Nat) (ha : a < P) (hb : b < P) : Rt.sub a b = fsub a b := by
  unfold Rt.sub fsub
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem P_pos : 0 < P := by decide

theorem fmul_lt (a b : Nat) : fmul a b < P := Nat.mod_lt _ P_pos
theorem fadd_lt (a b : Nat) : fadd a b < P := Nat.mod_lt _ P_pos
theorem fsub_lt (a b : Nat) : fsub a b < P := Nat.mod_lt _ P_pos

/-- `point` accepts exactly the valid points, unchanged. -/
theorem point_eq (x y : Nat) :
    Rt.point x y = if Spec.valid x y then some (x, y) else none := by
  unfold Rt.point Spec.valid Spec.onCurve
  by_cases h : x ≥ P ∨ y ≥ P
  · rw [if_pos h, if_neg (by omega)]
  rw [if_neg h]
  have hx : x < P := by omega
  have hy : y < P := by omega
  by_cases z : x = 0 ∧ y = 0
  · rw [if_pos z, if_pos ⟨hx, hy, Or.inl z⟩, z.1, z.2]
  rw [if_neg z, Rt.mul, Rt.mul, Rt.mul, add_eq _ _ (Nat.mod_lt _ P_pos) (by decide)]
  show (if fmul y y ≠ fadd (fmul (fmul x x) x) 3 then none else some (x, y)) = _
  by_cases c : fmul y y = fadd (fmul (fmul x x) x) 3
  · rw [if_neg (fun h => h c), if_pos ⟨hx, hy, Or.inr c⟩]
  · rw [if_pos c, if_neg]
    rintro ⟨_, _, h | h⟩
    · exact z h
    · exact c h

theorem P_odd : P % 2 = 1 := by decide

theorem mod_two (a : Nat) (h : a < 2 * P) : a % P = if P ≤ a then a - P else a := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- P is odd, so 2 y is not 0 mod P for 0 < y < P. -/
theorem two_ne (y : Nat) (h0 : y ≠ 0) (h : y < P) : fadd y y ≠ 0 := by
  unfold fadd
  have := P_odd
  rw [mod_two _ (by omega)]
  split <;> omega

theorem opp_aux (y1 y2 : Nat) (h : y1 * y1 % P = y2 * y2 % P)
    (hy1 : y1 < P) (lt : y2 < y1) : (y1 + y2) % P = 0 := by
  have k : (y1 - y2) * (y1 + y2) % P = 0 := by
    have e1 := Nat.div_add_mod (y1 * y1) P
    have e2 := Nat.div_add_mod (y2 * y2) P
    have prod : (y1 - y2) * (y1 + y2) + y2 * y2 = y1 * y1 := by
      obtain ⟨d, rfl⟩ : ∃ d, y1 = y2 + d := ⟨y1 - y2, by omega⟩
      rw [Nat.add_sub_cancel_left]; grind
    have : (y1 - y2) * (y1 + y2) = P * (y1 * y1 / P) - P * (y2 * y2 / P) := by omega
    rw [this, ← Nat.mul_sub, Nat.mul_mod_right]
  rcases euclid _ _ k with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · exact h

/-- On two valid points with x1 = x2 and y1 != y2, y2 = -y1 (P is prime). -/
theorem opposite (x y1 y2 : Nat) (h1 : Spec.onCurve x y1) (h2 : Spec.onCurve x y2)
    (hy1 : y1 < P) (hy2 : y2 < P) (ne : y1 ≠ y2) : fadd y1 y2 = 0 := by
  unfold Spec.onCurve fmul at h1 h2
  rw [← h2] at h1
  unfold fadd
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · rw [Nat.add_comm]; exact opp_aux y2 y1 h1.symm hy2 lt
  · exact opp_aux y1 y2 h1 hy1 lt

/-- ecAdd's sum is the group law on valid points, for any slope division
`dv` (both sides divide the same field elements; with `DivOk` the slope is
the field quotient). -/
theorem plus_eq (dv : Nat → Nat → Nat) (x1 y1 x2 y2 : Nat)
    (h1 : Spec.valid x1 y1) (h2 : Spec.valid x2 y2) :
    Rt.plus dv (x1, y1) (x2, y2) = Spec.add dv (x1, y1) (x2, y2) := by
  obtain ⟨hx1, hy1, c1⟩ := h1
  obtain ⟨hx2, hy2, c2⟩ := h2
  have hm : Rt.mul = fmul := rfl
  unfold Rt.plus Spec.add
  simp only [Prod.mk.injEq, hm]
  by_cases i1 : x1 = 0 ∧ y1 = 0
  · rw [if_pos i1, if_pos i1]
  rw [if_neg i1, if_neg i1]
  by_cases i2 : x2 = 0 ∧ y2 = 0
  · rw [if_pos i2, if_pos i2]
  rw [if_neg i2, if_neg i2]
  have oc1 : Spec.onCurve x1 y1 := c1.resolve_left i1
  have oc2 : Spec.onCurve x2 y2 := c2.resolve_left i2
  by_cases ex : x1 = x2
  · subst ex
    rw [if_pos rfl, if_pos rfl]
    by_cases ey : y1 = y2
    · subst ey
      rw [if_pos rfl]
      unfold Rt.double Spec.dbl
      simp only [hm]
      by_cases y0 : y1 = 0
      · subst y0; simp [fadd]
      rw [if_neg y0, if_neg (two_ne y1 y0 hy1), add_eq _ _ hy1 hy1,
        sub_eq _ _ (fmul_lt _ _) hx1, sub_eq _ _ (fsub_lt _ _) hx1, sub_eq _ _ hx1 (fsub_lt _ _),
        sub_eq _ _ (fmul_lt _ _) hy1]
    · rw [if_neg ey, if_pos (opposite x1 y1 y2 oc1 oc2 hy1 hy2 ey)]
  · rw [if_neg ex, if_neg ex]
    unfold Spec.chord
    simp only
    rw [sub_eq _ _ hy2 hy1, sub_eq _ _ hx2 hx1, sub_eq _ _ (fmul_lt _ _) hx1, sub_eq _ _ (fsub_lt _ _) hx2,
      sub_eq _ _ hx1 (fsub_lt _ _), sub_eq _ _ (fmul_lt _ _) hy1]

/-- ecAdd fails exactly on invalid input points, and otherwise returns the
group-law sum. -/
theorem ecAdd_eq (dv : Nat → Nat → Nat) (x1 y1 x2 y2 : Nat) :
    Rt.ecAdd dv x1 y1 x2 y2 =
      if Spec.valid x1 y1 ∧ Spec.valid x2 y2 then some (Spec.add dv (x1, y1) (x2, y2)) else none := by
  unfold Rt.ecAdd
  rw [point_eq, point_eq]
  by_cases h1 : Spec.valid x1 y1
  · by_cases h2 : Spec.valid x2 y2
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      show some (Rt.plus dv (x1, y1) (x2, y2)) = _
      rw [plus_eq dv _ _ _ _ h1 h2]
    · rw [if_neg (show ¬ (Spec.valid x1 y1 ∧ Spec.valid x2 y2) from fun h => h2 h.2), if_pos h1, if_neg h2]
  · rw [if_neg (show ¬ (Spec.valid x1 y1 ∧ Spec.valid x2 y2) from fun h => h1 h.1), if_neg h1]

end Hyperdrive.PrecompileProof.Bn254
