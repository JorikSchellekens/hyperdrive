import Hyperdrive.Precompiles.Circuits.Ecdsa
import Hyperdrive.Precompiles.Tower

/-!
# The ecdsa circuits compute the affine curve law

The Straus loop of `k1_mul2` / `r1_mul2` (rt/precompile.cairo, behind
ecrecover and P256VERIFY) runs on five circuits per curve, transcribed in
Circuits/Ecdsa.lean. Here:

- `k1_*_comp`, `r1_*_comp`: each circuit is the chain of single steps
  `dbl` (tangent rule) and `add` (chord rule) that its name says, `ok`
  included (it succeeds exactly when every step does): `dbl4` is four
  doublings, `dbl4_add` four doublings and an addition, `dbl4_add2` four
  doublings and two additions.
- `dbl_spec`, `add_spec`: a step that succeeds is the affine tangent rule
  on y^2 = x^3 + a x + b (slope l with l 2y = 3 x^2 + a; a = 0 for
  secp256k1, a = -3 for secp256r1: `r1_a_eq`) and the chord rule (slope l
  with l (x2 - x1) = y2 - y1), the new point being (l^2 - x1 - x2,
  l (x1 - x3) - y1).
- `dbl_on_curve`, `add_on_curve`: the steps map points of the curve to
  points of the curve (for any b).

Not covered: that the loop's sequence of steps computes u1 G + u2 Q (the
scalar decomposition and table lookups), which stays tested against revm.
-/

namespace Hyperdrive.PrecompileProof.EcdsaCurve

open Hyperdrive.PrecompileProof
open Circuit Circuits.Ecdsa Tower

noncomputable section

variable {n : Nat} [NeZero n]

/-- Run c, then f on its output: succeeds when both do. -/
def bind {α β : Type} (c : Circ α) (f : α → Circ β) : Circ β :=
  ⟨c.ok ∧ (f c.out).ok, (f c.out).out⟩

/-- Tangent step for a = 0. -/
def dbl0 (t : Pt (Fin n)) : Circ (Pt (Fin n)) :=
  let l := (t.x * t.x + t.x * t.x + t.x * t.x) * inv (t.y + t.y)
  let x3 := l * l - t.x - t.x
  ⟨t.y + t.y ≠ 0, ⟨x3, l * (t.x - x3) - t.y⟩⟩

/-- Tangent step with curve coefficient a. -/
def dblA (a : Fin n) (t : Pt (Fin n)) : Circ (Pt (Fin n)) :=
  let l := (t.x * t.x + t.x * t.x + t.x * t.x + a) * inv (t.y + t.y)
  let x3 := l * l - t.x - t.x
  ⟨t.y + t.y ≠ 0, ⟨x3, l * (t.x - x3) - t.y⟩⟩

/-- Chord step. -/
def add (t p : Pt (Fin n)) : Circ (Pt (Fin n)) :=
  let l := (p.y - t.y) * inv (p.x - t.x)
  let x3 := l * l - t.x - p.x
  ⟨p.x - t.x ≠ 0, ⟨x3, l * (t.x - x3) - t.y⟩⟩

def dbl4 (d : Pt (Fin n) → Circ (Pt (Fin n))) (t : Pt (Fin n)) : Circ (Pt (Fin n)) :=
  bind (d t) fun t => bind (d t) fun t => bind (d t) fun t => d t

/-- Four doublings, then k. -/
def dbl4Then (d : Pt (Fin n) → Circ (Pt (Fin n))) (t : Pt (Fin n)) (k : Pt (Fin n) → Circ (Pt (Fin n))) :
    Circ (Pt (Fin n)) :=
  bind (d t) fun t => bind (d t) fun t => bind (d t) fun t => bind (d t) k

/-! ## The circuits are chains of steps -/

/-- The r1 constant is a = -3. -/
def r1A : R1 := cst 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
theorem r1_a_eq : r1A = -3 := by decide +kernel

theorem k1_dbl_comp (t : Pt K1) : k1_dbl t = dbl0 t := by kernel_rfl
theorem k1_add_comp (t p : Pt K1) : k1_add t p = add t p := by kernel_rfl
theorem k1_dbl4_comp (t : Pt K1) : k1_dbl4 t = dbl4 dbl0 t := by kernel_rfl
theorem k1_dbl4_add_comp (t p : Pt K1) :
    k1_dbl4_add t p = dbl4Then dbl0 t fun t => add t p := by kernel_rfl
theorem k1_dbl4_add2_comp (t p q : Pt K1) :
    k1_dbl4_add2 t p q = dbl4Then dbl0 t fun t => bind (add t p) fun t => add t q := by kernel_rfl

theorem r1_dbl_comp (t : Pt R1) : r1_dbl t = dblA r1A t := by kernel_rfl
theorem r1_add_comp (t p : Pt R1) : r1_add t p = add t p := by kernel_rfl
theorem r1_dbl4_comp (t : Pt R1) : r1_dbl4 t = dbl4 (dblA r1A) t := by kernel_rfl
theorem r1_dbl4_add_comp (t p : Pt R1) :
    r1_dbl4_add t p = dbl4Then (dblA r1A) t fun t => add t p := by kernel_rfl
theorem r1_dbl4_add2_comp (t p q : Pt R1) :
    r1_dbl4_add2 t p q = dbl4Then (dblA r1A) t fun t => bind (add t p) fun t => add t q := by
  kernel_rfl

/-! ## The steps are the chord-tangent law -/

/-- y^2 = x^3 + a x + b. -/
def OnCurve (a b : Fin n) (p : Pt (Fin n)) : Prop := p.y * p.y = p.x * p.x * p.x + a * p.x + b

theorem dbl0_eq_dblA (t : Pt (Fin n)) : (dbl0 t).out = (dblA 0 t).out := by
  simp only [dbl0, dblA]; grind

theorem dbl0_ok (t : Pt (Fin n)) : (dbl0 t).ok = (dblA 0 t).ok := rfl

theorem dbl_spec (hp : Prime.IsPrime n) (a : Fin n) (t : Pt (Fin n)) (h : (dblA a t).ok) :
    ∃ l, l * (2 * t.y) = 3 * (t.x * t.x) + a ∧ (dblA a t).out = ⟨(third1 t.x t.y t.x l).1, (third1 t.x t.y t.x l).2⟩ := by
  have hi := mul_inv hp _ h
  refine ⟨(t.x * t.x + t.x * t.x + t.x * t.x + a) * inv (t.y + t.y), ?_, rfl⟩
  gen_inv
  grind

theorem add_spec (hp : Prime.IsPrime n) (t p : Pt (Fin n)) (h : (add t p).ok) :
    ∃ l, Chord1 t.x t.y p.x p.y l ∧ (add t p).out = ⟨(third1 t.x t.y p.x l).1, (third1 t.x t.y p.x l).2⟩ := by
  have hi := mul_inv hp _ h
  refine ⟨(p.y - t.y) * inv (p.x - t.x), ?_, rfl⟩
  unfold Chord1
  gen_inv
  grind

theorem dbl_on_curve (hp : Prime.IsPrime n) (a b : Fin n) (t : Pt (Fin n)) (h : (dblA a t).ok)
    (ht : OnCurve a b t) : OnCurve a b (dblA a t).out := by
  have hi := mul_inv hp _ h
  obtain ⟨x, y⟩ := t
  simp only [OnCurve, dblA] at *
  gen_inv
  grind

theorem add_on_curve (hp : Prime.IsPrime n) (a b : Fin n) (t p : Pt (Fin n)) (h : (add t p).ok)
    (ht : OnCurve a b t) (hq : OnCurve a b p) : OnCurve a b (add t p).out := by
  have hi := mul_inv hp _ h
  obtain ⟨x, y⟩ := t
  obtain ⟨u, v⟩ := p
  simp only [OnCurve, add] at *
  gen_inv
  grind

end

end Hyperdrive.PrecompileProof.EcdsaCurve
