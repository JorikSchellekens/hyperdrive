import Hyperdrive.Precompiles.Field
import Hyperdrive.Precompiles.BnTower
import Hyperdrive.Precompiles.BlsTower

/-!
# The curve law keeps points on the curve, in any commutative ring

`tangent_closure_ring`, `chord_closure_ring`: the affine tangent and chord
rules map points of y^2 = x^3 + b to points of the curve, in every
commutative ring (the chord with x2 - x1 invertible). The proofs are
ideal-membership certificates checked by `lin_comb` (Ring.lean); the
coefficients were found by division in sympy (`reduced`), the check is
the kernel's.

Instantiated to Fp2 (Field.lean makes it a commutative ring), they give
the twist closure that `grind` could not find coordinate-wise:
`BnTwist.dbl_on_twist`, `BnTwist.add_on_twist` (bn254, y^2 = x^3 + 3/xi)
and `BlsTwist.dbl_on_twist`, `BlsTwist.add_on_twist` (bls12-381,
y^2 = x^3 + 4 xi): each G2 step of the Miller loop and of the subgroup
checks keeps T on the twist, given the step's `ok`.
-/

namespace Hyperdrive.PrecompileProof.Twist

open Hyperdrive.PrecompileProof
open Lean.Grind

theorem tangent_closure_ring {α : Type} [CommRing α] (x y l b : α) (hl : l * (y + y) = 3 * (x * x))
    (hc : y * y = x * x * x + b) :
    (l * (x - (l * l - x - x)) - y) * (l * (x - (l * l - x - x)) - y) =
      (l * l - x - x) * (l * l - x - x) * (l * l - x - x) + b := by
  lin_comb (l * l - 3 * x) * hl, hc

theorem chord_closure_ring {α : Type} [CommRing α] (x1 y1 x2 y2 l b I : α) (hI : (x2 - x1) * I = 1)
    (hl : l * (x2 - x1) = y2 - y1) (hc1 : y1 * y1 = x1 * x1 * x1 + b) (hc2 : y2 * y2 = x2 * x2 * x2 + b) :
    (l * (x1 - (l * l - x1 - x2)) - y1) * (l * (x1 - (l * l - x1 - x2)) - y1) =
      (l * l - x1 - x2) * (l * l - x1 - x2) * (l * l - x1 - x2) + b := by
  lin_comb
    (I * (-l^3*x1 + l^3*x2 + l^2*y1 + l^2*y2 + 2*l*x1^2 - l*x1*x2 - l*x2^2 - 2*x1*y1 - 2*x1*y2
      - x2*y1 - x2*y2)) * hl,
    (I * (-l^2 + x1 + 2*x2)) * hc1, (I * (l^2 - 2*x1 - x2)) * hc2,
    (-((l * (x1 - (l * l - x1 - x2)) - y1) * (l * (x1 - (l * l - x1 - x2)) - y1) -
      ((l * l - x1 - x2) * (l * l - x1 - x2) * (l * l - x1 - x2) + b))) * hI

theorem unit_re {α : Type} [CommRing α] (a b i : α) (hi : (a * a + b * b) * i = 1) :
    a * (a * i) - b * -(b * i) = 1 := by
  lin_comb hi

theorem unit_im {α : Type} [CommRing α] (a b i : α) : a * -(b * i) + b * (a * i) = 0 := by
  ring_eq

end Hyperdrive.PrecompileProof.Twist

namespace Hyperdrive.PrecompileProof.BnTwist

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bn254 BnRef Tower Field Twist

noncomputable section

/-- The twist y^2 = x^3 + b2 (b2 = 3/(9 + u), `BnTower.b2_eq`). -/
def OnTwist (q : G2 Fp) : Prop := q.y * q.y = q.x * q.x * q.x + Ref.cst2 b2

theorem onTwist_iff (q : G2 Fp) : OnTwist q ↔ BnTower.twistRes q = F2.zero := by
  unfold OnTwist BnTower.twistRes
  rw [F2.sub_eq, F2.sub_eq, F2.mul_eq, F2.mul_eq, F2.mul_eq, F2.zero_eq]
  constructor
  · intro h; rw [h]; ring_eq
  · intro h; lin_comb h

/-- An inverse in Fp2 from the inverse of the norm. -/
theorem f2_unit (v : F2 Fp) (h : Ref.norm2 v ≠ 0) : ∃ I : F2 Fp, v * I = 1 := by
  have hi := BnTower.inv_mul _ h
  refine ⟨⟨v.a * inv (Ref.norm2 v), -(v.b * inv (Ref.norm2 v))⟩, ?_⟩
  obtain ⟨a, b⟩ := v
  simp only [Ref.norm2] at hi ⊢
  generalize inv (a * a + b * b) = i at hi ⊢
  apply F2.ext
  · exact unit_re a b i hi
  · exact unit_im a b i

/-- A doubling step keeps T on the twist. -/
theorem dbl_on_twist (t : G2 Fp) (h : Ref.norm2 (Ref.add t.y t.y) ≠ 0) (ht : OnTwist t) :
    OnTwist (Ref.tangent t).2 := by
  obtain ⟨hl, he⟩ := BnTower.tangent_spec t h
  rw [he]
  exact tangent_closure_ring t.x t.y _ _ hl ht

/-- An addition step keeps T on the twist. -/
theorem add_on_twist (t q : G2 Fp) (h : Ref.norm2 (Ref.sub q.x t.x) ≠ 0) (ht : OnTwist t) (hq : OnTwist q) :
    OnTwist (Ref.chord t q).2 := by
  obtain ⟨hl, he⟩ := BnTower.chord_spec t q h
  obtain ⟨I, hI⟩ := f2_unit _ h
  rw [he]
  exact chord_closure_ring t.x t.y q.x q.y _ _ I hI hl ht hq

/-- A Miller doubling step keeps T on the twist. -/
theorem miller_dbl_on_twist (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) (h : (miller_dbl f t pa pb).ok)
    (ht : OnTwist t) : OnTwist (miller_dbl f t pa pb).out.2 := by
  rw [miller_dbl_ok] at h
  rw [miller_dbl_ref]
  exact dbl_on_twist t h ht

theorem miller_dbl_sq_on_twist (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) (h : (miller_dbl_sq f t pa pb).ok)
    (ht : OnTwist t) : OnTwist (miller_dbl_sq f t pa pb).out.2 := by
  rw [miller_dbl_sq_ok] at h
  rw [miller_dbl_sq_ref]
  exact dbl_on_twist t h ht

/-- A Miller addition step keeps T on the twist. -/
theorem miller_add_on_twist (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) (h : (miller_add f t q pa pb).ok)
    (ht : OnTwist t) (hq : OnTwist q) : OnTwist (miller_add f t q pa pb).out.2 := by
  rw [miller_add_ok] at h
  rw [miller_add_ref]
  exact add_on_twist t q h ht hq

end

end Hyperdrive.PrecompileProof.BnTwist

namespace Hyperdrive.PrecompileProof.BlsTwist

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls BlsRef Tower Field Twist

noncomputable section

/-- The twist y^2 = x^3 + 4 (1 + u) (`BlsTower.b2_eq`). -/
def OnTwist (q : G2 Fp) : Prop := q.y * q.y = q.x * q.x * q.x + Ref.cst2 b2

theorem onTwist_iff (q : G2 Fp) : OnTwist q ↔ BlsTower.twistRes q = F2.zero := by
  unfold OnTwist BlsTower.twistRes
  rw [F2.sub_eq, F2.sub_eq, F2.mul_eq, F2.mul_eq, F2.mul_eq, F2.zero_eq]
  constructor
  · intro h; rw [h]; ring_eq
  · intro h; lin_comb h

theorem f2_unit (v : F2 Fp) (h : Ref.norm2 v ≠ 0) : ∃ I : F2 Fp, v * I = 1 := by
  have hi := BlsTower.inv_mul _ h
  refine ⟨⟨v.a * inv (Ref.norm2 v), -(v.b * inv (Ref.norm2 v))⟩, ?_⟩
  obtain ⟨a, b⟩ := v
  simp only [Ref.norm2] at hi ⊢
  generalize inv (a * a + b * b) = i at hi ⊢
  apply F2.ext
  · exact unit_re a b i hi
  · exact unit_im a b i

theorem dbl_on_twist (t : G2 Fp) (h : Ref.norm2 (Ref.add t.y t.y) ≠ 0) (ht : OnTwist t) :
    OnTwist (Ref.tangent t).2 := by
  obtain ⟨hl, he⟩ := BlsTower.tangent_spec t h
  rw [he]
  exact tangent_closure_ring t.x t.y _ _ hl ht

theorem add_on_twist (t q : G2 Fp) (h : Ref.norm2 (Ref.sub q.x t.x) ≠ 0) (ht : OnTwist t) (hq : OnTwist q) :
    OnTwist (Ref.chord t q).2 := by
  obtain ⟨hl, he⟩ := BlsTower.chord_spec t q h
  obtain ⟨I, hI⟩ := f2_unit _ h
  rw [he]
  exact chord_closure_ring t.x t.y q.x q.y _ _ I hI hl ht hq

theorem miller_dbl_on_twist (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (h : (miller_dbl f t p).ok)
    (ht : OnTwist t) : OnTwist (miller_dbl f t p).out.2 := by
  rw [miller_dbl_ok] at h
  rw [miller_dbl_ref]
  exact dbl_on_twist t h ht

theorem miller_dbl_sq_on_twist (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (h : (miller_dbl_sq f t p).ok)
    (ht : OnTwist t) : OnTwist (miller_dbl_sq f t p).out.2 := by
  rw [miller_dbl_sq_ok] at h
  rw [miller_dbl_sq_ref]
  exact dbl_on_twist t h ht

theorem miller_add_on_twist (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) (h : (miller_add f t q p).ok)
    (ht : OnTwist t) (hq : OnTwist q) : OnTwist (miller_add f t q p).out.2 := by
  rw [miller_add_ok] at h
  rw [miller_add_ref]
  exact add_on_twist t q h ht hq

end

end Hyperdrive.PrecompileProof.BlsTwist
