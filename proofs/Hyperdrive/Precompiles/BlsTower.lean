import Hyperdrive.Precompiles.BlsRef
import Hyperdrive.Precompiles.Tower

/-!
# The bls12-381 circuits compute the tower and curve operations

As BnTower.lean, for rt/bls.cairo (bridges in BlsRef.lean):

- `mul12_eq`: `mul12` is the product of Fp12 = Fp2[w]/(w^6 - (1 + u));
  `conj12_eq`: w -> -w; `frob12_eq`: c_i -> conj(c_i) gamma_i with
  `gamma_eq`: gamma_i = (1 + u)^(i (p - 1)/6) (kernel computation).
- `g1_curve_eq`: y^2 - x^3 - 4; `g2_curve_eq` with `b2_eq` (b2 = 4 (1 + u)):
  the twist equation; `f2_neg_eq`: negation in Fp2.
- `miller_prep_eq`: (1/y_P, -x_P/y_P).
- `g1_d1_eq`, `g1_d0a_eq`: the affine tangent and chord rules on
  y^2 = x^3 + 4; `miller_dbl_eq`, `miller_dbl_sq_eq`, `miller_add_eq`:
  one Miller step: the twist point's tangent/chord rule and f (or f^2)
  times the M-type line (l x_T - y_T) pa + (l pb) w^2 + w^3.

Each theorem assumes the circuit's `ok` (no inverse of zero) and uses that
p is prime (`blsP_prime`) only for the inverse gates.
-/

namespace Hyperdrive.PrecompileProof.BlsTower

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls BlsRef Tower

noncomputable section

/-- Split an equation of Fp12 values into its 12 coordinates. -/
macro "f12_ext" : tactic => `(tactic| (apply F12.ext <;> apply F2.ext))

/-- xi = 1 + u. -/
def X : F2 Fp := ⟨1, 1⟩

@[simp] theorem cst0 : (cst 0 : Fp) = 0 := rfl
@[simp] theorem cst3 : (cst 3 : Fp) = 3 := rfl
@[simp] theorem cst4 : (cst 4 : Fp) = 4 := rfl

/-- The circuits' Frobenius constants. -/
def Γ (i : Nat) : F2 Fp := Ref.cst2 (gamma.getD i (0, 0))

theorem gamma_eq :
    Γ 1 = F2.pow X 384 ((blsP - 1) / 6) ∧ Γ 2 = F2.pow X 384 (2 * (blsP - 1) / 6) ∧
    Γ 3 = F2.pow X 384 (3 * (blsP - 1) / 6) ∧ Γ 4 = F2.pow X 384 (4 * (blsP - 1) / 6) ∧
    Γ 5 = F2.pow X 384 (5 * (blsP - 1) / 6) := by decide +kernel

theorem mul12_eq (f g : F12 Fp) : (mul12 f g).out = F12.mul X f g := by
  rw [mul12_ref]
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := f
  obtain ⟨⟨c0, d0⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩, ⟨c4, d4⟩, ⟨c5, d5⟩⟩ := g
  simp only [Ref.mul12, Ref.mul6, Ref.add6, Ref.sub6, Ref.mulv6, Ref.lo, Ref.hi, Ref.merge, Ref.mul,
    Ref.add, Ref.sub, Ref.mulxi, xi, cst0, cst3, cst4, F12.mul, F12.prodCoeff, F12.coeffs, X]
  simp [List.range, List.range.loop, List.filterMap, List.foldl, F2.add, F2.mul, F2.zero, List.getD]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem conj12_eq (f : F12 Fp) : (Circuits.Bls.conj12 f).out = F12.conj f := by
  rw [conj12_ref]
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := f
  simp only [Ref.conj12, Ref.neg, Ref.fneg, F12.conj, F2.neg, cst0, cst3, cst4]
  f12_ext <;> grind

theorem frob12_eq (f : F12 Fp) : (frob12 f).out = F12.frob Γ f := by
  rw [frob12_ref]
  simp only [Ref.frob12, F12.frob, Γ]
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := f
  simp only [Ref.mul, Ref.conj, Ref.fneg, F2.mul, F2.conj, cst0, cst3, cst4]
  f12_ext <;> grind

theorem g1_curve_eq (p : G1 Fp) : (g1_curve p).out = p.y * p.y - p.x * p.x * p.x - 4 := by
  rw [g1_curve_ref]; rfl

theorem b2_eq : (Ref.cst2 b2 : F2 Fp) = F2.mul (F2.ofF 4) X := by decide +kernel

/-- The twist equation's residual y^2 - x^3 - b2. -/
def twistRes (q : G2 Fp) : F2 Fp := F2.sub (F2.sub (F2.mul q.y q.y) (F2.mul (F2.mul q.x q.x) q.x)) (Ref.cst2 b2)

theorem g2_curve_eq (q : G2 Fp) : (g2_curve q).out = twistRes q := by
  rw [g2_curve_ref]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [Ref.sub, Ref.sq, Ref.mul, twistRes, F2.sub, F2.mul]
  apply F2.ext <;> grind

theorem f2_neg_eq (v : F2 Fp) : (f2_neg v).out = F2.neg v := by
  rw [f2_neg_ref]
  simp only [Ref.neg, Ref.fneg, F2.neg, cst0]
  ext <;> grind

/-! ## Inverses and the curve law -/

theorem inv_mul (a : Fp) (h : a ≠ 0) : a * inv a = 1 := mul_inv blsP_prime a h

/-- To prove x = y from N I = 1, prove the ring identity x = y (N I). -/
theorem of_unit {x y N I : Fp} (hi : N * I = 1) (h : x = y * (N * I)) : x = y := by
  rw [hi] at h; grind

theorem miller_prep_eq (p : G1 Fp) (h : (miller_prep p).ok) :
    (miller_prep p).out.x * p.y = 1 ∧ (miller_prep p).out.y = -(p.x * (miller_prep p).out.x) := by
  rw [miller_prep_ok] at h
  have hi := inv_mul p.y h
  rw [miller_prep_ref]
  simp only [Ref.fneg, cst0]
  gen_inv
  constructor <;> grind

/-- `g1_d1`: the tangent rule on y^2 = x^3 + 4. -/
theorem g1_d1_eq (t : G1 Fp) (h : (g1_d1 t).ok) :
    ∃ l, Tangent1 t.x t.y l ∧ (g1_d1 t).out = ⟨(third1 t.x t.y t.x l).1, (third1 t.x t.y t.x l).2⟩ := by
  rw [g1_d1_ok] at h
  have hi := inv_mul _ h
  refine ⟨cst 3 * (t.x * t.x) * inv (t.y + t.y), ?_, ?_⟩
  · unfold Tangent1; simp only [cst3]; gen_inv; grind
  · rw [g1_d1_ref]; rfl

/-- `g1_d0a`: the chord rule. -/
theorem g1_d0a_eq (t q : G1 Fp) (h : (g1_d0a t q).ok) :
    ∃ l, Chord1 t.x t.y q.x q.y l ∧ (g1_d0a t q).out = ⟨(third1 t.x t.y q.x l).1, (third1 t.x t.y q.x l).2⟩ := by
  rw [g1_d0a_ok] at h
  have hi := inv_mul _ h
  refine ⟨(q.y - t.y) * inv (q.x - t.x), ?_, ?_⟩
  · unfold Chord1; gen_inv; grind
  · rw [g1_d0a_ref]; rfl

theorem tangent_spec (t : G2 Fp) (h : Ref.norm2 (Ref.add t.y t.y) ≠ 0) :
    Tangent2 t (Ref.tangent t).1 ∧ (Ref.tangent t).2 = third2 t t.x (Ref.tangent t).1 := by
  have hi := inv_mul _ h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := t
  simp only [Ref.norm2, Ref.add] at hi
  constructor
  · simp only [Tangent2, Ref.tangent, Ref.mul, Ref.scl, Ref.sq, Ref.inv2, Ref.add, Ref.fneg, cst0, cst3,
      F2.mul, F2.add, F2.ofF]
    gen_inv
    apply F2.ext <;> refine of_unit hi ?_ <;> grind
  · simp only [third2, Ref.tangent, Ref.mul, Ref.sub, Ref.sq, F2.mul, F2.sub]
    gen_inv
    apply G2.ext <;> apply F2.ext <;> grind

theorem chord_spec (t q : G2 Fp) (h : Ref.norm2 (Ref.sub q.x t.x) ≠ 0) :
    Chord2 t q (Ref.chord t q).1 ∧ (Ref.chord t q).2 = third2 t q.x (Ref.chord t q).1 := by
  have hi := inv_mul _ h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := t
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
  simp only [Ref.norm2, Ref.sub] at hi
  constructor
  · simp only [Chord2, Ref.chord, Ref.mul, Ref.sub, Ref.inv2, Ref.fneg, cst0, F2.mul, F2.sub]
    gen_inv
    apply F2.ext <;> refine of_unit hi ?_ <;> grind
  · simp only [third2, Ref.chord, Ref.mul, Ref.sub, Ref.sq, F2.mul, F2.sub]
    gen_inv
    apply G2.ext <;> apply F2.ext <;> grind

/-- The M-type line through T with slope l, evaluated at P and scaled by
w^3/y_P (pa = 1/y_P, pb = -x_P/y_P): (l x_T - y_T) pa + (l pb) w^2 + w^3. -/
def lineAt (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) : F12 Fp :=
  ⟨F2.mul (F2.sub (F2.mul l t.x) t.y) (F2.ofF pa), F2.zero, F2.mul l (F2.ofF pb), F2.one, F2.zero, F2.zero⟩

theorem mulLine_eq (f : F12 Fp) (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) :
    mulLine f l t pa pb = F12.mul X f (lineAt l t pa pb) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := f
  obtain ⟨la, lb⟩ := l
  obtain ⟨⟨c, d⟩, ⟨e, g⟩⟩ := t
  simp only [mulLine, Ref.mulSparse, Ref.reduce, Ref.coef, Ref.sumL, xi, Ref.mulxi, Ref.mul, Ref.add, Ref.sub,
    Ref.scl, Ref.zero2, cst0, cst4, lineAt, F12.mul, F12.prodCoeff, F12.coeffs, X, F2.one, F2.zero,
    F2.mul, F2.ofF, F2.sub]
  simp [List.range, List.range.loop, List.filterMap, List.foldl, List.flatMap, List.filter, List.getD,
    F2.add, F2.mul, F2.zero, Ref.add, Ref.mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem sq12_eq (f : F12 Fp) : Ref.sq12 xi f = F12.mul X f f := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := f
  simp only [Ref.sq12, Ref.mul6, Ref.add6, Ref.sub6, Ref.mulv6, Ref.lo, Ref.hi, Ref.merge, Ref.mul,
    Ref.add, Ref.sub, Ref.mulxi, xi, cst4, F12.mul, F12.prodCoeff, F12.coeffs, X]
  simp [List.range, List.range.loop, List.filterMap, List.foldl, F2.add, F2.mul, F2.zero, List.getD]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- One doubling step of the Miller loop: T doubles by the tangent rule
(slope l) and f becomes f times the tangent line at P. -/
theorem miller_dbl_eq (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (h : (miller_dbl f t p).ok) :
    ∃ l, Tangent2 t l ∧
      (miller_dbl f t p).out = (F12.mul X f (lineAt l t p.x p.y), third2 t t.x l) := by
  rw [miller_dbl_ok] at h
  obtain ⟨h1, h2⟩ := tangent_spec t h
  refine ⟨(Ref.tangent t).1, h1, ?_⟩
  rw [miller_dbl_ref, ← h2, ← mulLine_eq]
  rfl

/-- The first pair's doubling step: f squared, then as `miller_dbl_eq`. -/
theorem miller_dbl_sq_eq (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (h : (miller_dbl_sq f t p).ok) :
    ∃ l, Tangent2 t l ∧
      (miller_dbl_sq f t p).out = (F12.mul X (F12.mul X f f) (lineAt l t p.x p.y), third2 t t.x l) := by
  rw [miller_dbl_sq_ok] at h
  obtain ⟨h1, h2⟩ := tangent_spec t h
  refine ⟨(Ref.tangent t).1, h1, ?_⟩
  rw [miller_dbl_sq_ref, ← h2, ← sq12_eq, ← mulLine_eq]
  rfl

/-- One addition step: T + Q by the chord rule, f times the chord line. -/
theorem miller_add_eq (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) (h : (miller_add f t q p).ok) :
    ∃ l, Chord2 t q l ∧
      (miller_add f t q p).out = (F12.mul X f (lineAt l t p.x p.y), third2 t q.x l) := by
  rw [miller_add_ok] at h
  obtain ⟨h1, h2⟩ := chord_spec t q h
  refine ⟨(Ref.chord t q).1, h1, ?_⟩
  rw [miller_add_ref, ← h2, ← mulLine_eq]
  rfl


/-- `g1_d1` maps a point of y^2 = x^3 + 4 to one. -/
theorem g1_d1_on_curve (t : G1 Fp) (h : (g1_d1 t).ok) (hc : t.y * t.y = t.x * t.x * t.x + 4) :
    (g1_d1 t).out.y * (g1_d1 t).out.y = (g1_d1 t).out.x * (g1_d1 t).out.x * (g1_d1 t).out.x + 4 := by
  have hi := inv_mul _ (by rw [g1_d1_ok] at h; exact h)
  obtain ⟨l, hl, ho⟩ := g1_d1_eq t h
  rw [ho]
  exact tangent_closure t.x t.y l 4 _ hi hl hc

/-- `g1_d0a` maps two points of y^2 = x^3 + 4 to one. -/
theorem g1_d0a_on_curve (t q : G1 Fp) (h : (g1_d0a t q).ok) (hc : t.y * t.y = t.x * t.x * t.x + 4)
    (hq : q.y * q.y = q.x * q.x * q.x + 4) :
    (g1_d0a t q).out.y * (g1_d0a t q).out.y = (g1_d0a t q).out.x * (g1_d0a t q).out.x * (g1_d0a t q).out.x + 4 := by
  have hi := inv_mul _ (by rw [g1_d0a_ok] at h; exact h)
  obtain ⟨l, hl, ho⟩ := g1_d0a_eq t q h
  rw [ho]
  exact chord_closure t.x t.y q.x q.y l 4 _ hi hl hc hq

end

end Hyperdrive.PrecompileProof.BlsTower
