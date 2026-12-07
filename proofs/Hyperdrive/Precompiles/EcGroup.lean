import Hyperdrive.Ring

/-!
# The affine group law of a short Weierstrass curve

Points of y^2 = x^3 + a x + b over a commutative ring `α` with decidable
equality and an inverse for nonzero elements (`Fld`: a field; `Fin p` with
p prime is one, `EcScalar.fld`), plus the point at infinity `O`.

`add` is the textbook chord-tangent law, written with the same formulas
as the runtime circuits: for P1 = (x1, y1), P2 = (x2, y2),

- x1 = x2 and y1 + y2 = 0: O (P2 = -P1);
- x1 = x2 otherwise: the tangent, slope l = (3 x1^2 + a)/(y1 + y1);
- x1 != x2: the chord, slope l = (y2 - y1)/(x2 - x1);

and the sum is (l^2 - x1 - x2, l (x1 - x3) - y1).

This file: the branch equations of `add`, the slope relations, closure
(`add_on`), commutativity (`add_comm`), O and negation, and the chord and
tangent by any slope that satisfies their relation (`add_chord_of`,
`add_dbl_of`: how the circuits are matched to `add`).

Associativity is not proved here: `Assoc` names it, and the theorems that
need it (scalar multiplication) take it as a hypothesis. A proof by case
analysis over the branches of the four additions (51 cases, each closed
by an ideal-membership certificate from Singular, checked by `lin_comb`)
works in principle, but the kernel's check of the generic cases'
certificates (hundreds of terms in 17 variables) takes from 10 s to more
than 8 minutes per case with Lean core's reflective normalizer, measured.
-/

namespace Hyperdrive.PrecompileProof.EcGroup

open Lean.Grind

/-- An inverse for every nonzero element, and 1 != 0. -/
structure Fld (α : Type) [CommRing α] where
  inv : α → α
  mul_inv : ∀ z : α, z ≠ 0 → z * inv z = 1
  one_ne : (1 : α) ≠ 0

inductive Pt (α : Type) where
  | O : Pt α
  | P (x y : α) : Pt α
deriving DecidableEq

set_option linter.unusedSectionVars false

variable {α : Type} [CommRing α] [DecidableEq α]

/-- The x-coordinate of the third point: l^2 - x1 - x2. -/
def tx (l x1 x2 : α) : α := l * l - x1 - x2
/-- Its y-coordinate after reflection: l (x1 - x3) - y1. -/
def ty (l x1 y1 x2 : α) : α := l * (x1 - tx l x1 x2) - y1

section
variable (F : Fld α) (a b : α)

/-- The chord slope (y2 - y1)/(x2 - x1). -/
def slopeC (x1 y1 x2 y2 : α) : α := (y2 - y1) * F.inv (x2 - x1)
/-- The tangent slope (3 x^2 + a)/(y + y). -/
def slopeT (x y : α) : α := (3 * (x * x) + a) * F.inv (y + y)

def add : Pt α → Pt α → Pt α
  | .O, q => q
  | .P x y, .O => .P x y
  | .P x1 y1, .P x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 then .O
      else .P (tx (slopeT F a x1 y1) x1 x2) (ty (slopeT F a x1 y1) x1 y1 x2)
    else .P (tx (slopeC F x1 y1 x2 y2) x1 x2) (ty (slopeC F x1 y1 x2 y2) x1 y1 x2)

/-- On the curve (O included). -/
def OnC : Pt α → Prop
  | .O => True
  | .P x y => y * y = x * x * x + a * x + b

def neg : Pt α → Pt α
  | .O => .O
  | .P x y => .P x (-y)

/-! ## Branches -/

@[simp] theorem add_O_left (q : Pt α) : add F a .O q = q := by cases q <;> rfl
@[simp] theorem add_O_right (p : Pt α) : add F a p .O = p := by cases p <;> rfl

theorem add_opp {x1 y1 x2 y2 : α} (h : x1 = x2) (h' : y1 + y2 = 0) :
    add F a (.P x1 y1) (.P x2 y2) = .O := by
  simp [add, h, h']

theorem add_dbl {x1 y1 x2 y2 : α} (h : x1 = x2) (h' : ¬ y1 + y2 = 0) :
    add F a (.P x1 y1) (.P x2 y2) = .P (tx (slopeT F a x1 y1) x1 x2) (ty (slopeT F a x1 y1) x1 y1 x2) := by
  simp [add, h, h']

theorem add_chord {x1 y1 x2 y2 : α} (h : ¬ x1 = x2) :
    add F a (.P x1 y1) (.P x2 y2) = .P (tx (slopeC F x1 y1 x2 y2) x1 x2) (ty (slopeC F x1 y1 x2 y2) x1 y1 x2) := by
  simp [add, h]

/-! ## Relations -/

theorem sub_ne {u v : α} (h : ¬ u = v) : v - u ≠ 0 := by
  intro e; apply h; have := Ring.sub_eq_zero_iff e; exact this.symm

theorem inv_ne {u v : α} (h : ¬ u = v) : (v - u) * F.inv (v - u) = 1 := F.mul_inv _ (sub_ne h)

theorem inv_ne0 {u : α} (h : ¬ u = 0) : u * F.inv u = 1 := F.mul_inv _ h

theorem slopeC_rel {x1 y1 x2 y2 : α} (h : ¬ x1 = x2) : slopeC F x1 y1 x2 y2 * (x2 - x1) = y2 - y1 := by
  have w := inv_ne F h
  unfold slopeC
  generalize F.inv (x2 - x1) = i at w
  lin_comb (y2 - y1) * w

include F in
theorem no_zero_div {u v : α} (h : u * v = 0) (hv : ¬ v = 0) : u = 0 := by
  have w := inv_ne0 F hv
  lin_comb (F.inv v) * h, (-u) * w

include F in
theorem mul_ne {u v : α} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro h
  exact hu (no_zero_div F h hv)

include F in
/-- N z = 0 with N != 0: z = 0, as an equation. -/
theorem cancelN {N x y : α} (hN : N ≠ 0) (h : N * (x - y) = 0) : x = y := by
  have e : (x - y) * N = 0 := by lin_comb h
  exact Ring.sub_eq_zero_iff (no_zero_div F e hN)

include F in
/-- Equal x on the curve and y1 + y2 != 0: the same point. -/
theorem dbl_y {x1 y1 x2 y2 : α} (hP : OnC a b (.P x1 y1)) (hQ : OnC a b (.P x2 y2)) (h : x1 = x2)
    (h' : ¬ y1 + y2 = 0) : y1 = y2 := by
  simp only [OnC] at hP hQ
  have e : (y1 - y2) * (y1 + y2) = 0 := by lin_comb hP, (-1) * hQ, (x1 * x1 + x1 * x2 + x2 * x2 + a) * h
  exact Ring.sub_eq_zero_iff (no_zero_div F e h')

theorem slopeT_rel {x1 y1 y2 : α} (h' : ¬ y1 + y2 = 0) (hy : y1 = y2) :
    slopeT F a x1 y1 * (y1 + y1) = 3 * (x1 * x1) + a := by
  subst hy
  have w := inv_ne0 F h'
  unfold slopeT
  generalize F.inv (y1 + y1) = i at w
  lin_comb (3 * (x1 * x1) + a) * w

/-! ## Closure -/

theorem on_chord {x1 y1 x2 y2 l w : α} (hl : l * (x2 - x1) = y2 - y1) (hw : (x2 - x1) * w = 1)
    (hP : OnC a b (.P x1 y1)) (hQ : OnC a b (.P x2 y2)) : OnC a b (.P (tx l x1 x2) (ty l x1 y1 x2)) := by
  simp only [OnC, tx, ty] at *
  lin_comb
    (w * (-l^3*x1 + l^3*x2 + l^2*y1 + l^2*y2 + 2*l*x1^2 - l*x1*x2 - l*x2^2 - 2*x1*y1 - 2*x1*y2
      - x2*y1 - x2*y2)) * hl,
    (w * (-l^2 + x1 + 2*x2)) * hP, (w * (l^2 - 2*x1 - x2)) * hQ,
    (-((l * (x1 - (l * l - x1 - x2)) - y1) * (l * (x1 - (l * l - x1 - x2)) - y1) -
      ((l * l - x1 - x2) * (l * l - x1 - x2) * (l * l - x1 - x2) + a * (l * l - x1 - x2) + b))) * hw

theorem on_dbl {x1 y1 x2 l : α} (h : x1 = x2) (hl : l * (y1 + y1) = 3 * (x1 * x1) + a)
    (hP : OnC a b (.P x1 y1)) : OnC a b (.P (tx l x1 x2) (ty l x1 y1 x2)) := by
  subst h
  simp only [OnC, tx, ty] at *
  lin_comb (l * l - 3 * x1) * hl, hP



/-! ## The chord and the tangent by any slope satisfying their relation -/

theorem add_chord_of (F : Fld α) (a : α) {x1 y1 x2 y2 l : α} (h : ¬ x1 = x2) (hl : l * (x2 - x1) = y2 - y1) :
    add F a (.P x1 y1) (.P x2 y2) = .P (tx l x1 x2) (ty l x1 y1 x2) := by
  rw [add_chord F a h]
  have r := slopeC_rel (y1 := y1) (y2 := y2) F h
  have w := inv_ne F h
  generalize slopeC F x1 y1 x2 y2 = m at r ⊢
  generalize F.inv (x2 - x1) = i at w
  have e : m = l := by lin_comb i * r, (-i) * hl, (l - m) * w
  rw [e]

theorem add_dbl_of (F : Fld α) (a : α) {x y l : α} (h : ¬ y + y = 0) (hl : l * (y + y) = 3 * (x * x) + a) :
    add F a (.P x y) (.P x y) = .P (tx l x x) (ty l x y x) := by
  rw [add_dbl F a rfl h]
  have r := slopeT_rel (x1 := x) F a h rfl
  have w := inv_ne0 F h
  generalize slopeT F a x y = m at r ⊢
  generalize F.inv (y + y) = i at w
  have e : m = l := by lin_comb i * r, (-i) * hl, (l - m) * w
  rw [e]

/-! ## Closure, commutativity, negation -/

theorem add_on (F : Fld α) (a b : α) (p q : Pt α) (hp : OnC a b p) (hq : OnC a b q) : OnC a b (add F a p q) := by
  cases p with
  | O => simpa using hq
  | P x1 y1 =>
    cases q with
    | O => simpa using hp
    | P x2 y2 =>
      by_cases e : x1 = x2
      · by_cases o : y1 + y2 = 0
        · rw [add_opp F a e o]; trivial
        · have ey := dbl_y F a b hp hq e o
          rw [add_dbl F a e o]
          exact on_dbl a b e (slopeT_rel F a o ey) hp
      · rw [add_chord F a e]
        exact on_chord a b (slopeC_rel F e) (inv_ne F e) hp hq

theorem add_comm (F : Fld α) (a b : α) (p q : Pt α) (hp : OnC a b p) (hq : OnC a b q) :
    add F a p q = add F a q p := by
  cases p with
  | O => simp
  | P x1 y1 =>
    cases q with
    | O => simp
    | P x2 y2 =>
      by_cases e : x1 = x2
      · by_cases o : y1 + y2 = 0
        · rw [add_opp F a e o, add_opp (y1 := y2) (y2 := y1) F a e.symm (by lin_comb o)]
        · have ey := dbl_y F a b hp hq e o
          subst e ey
          rfl
      · have e' : ¬ x2 = x1 := fun h => e h.symm
        rw [add_chord F a e, add_chord F a e']
        have r1 := slopeC_rel (y1 := y1) (y2 := y2) F e
        have r2 := slopeC_rel (y1 := y2) (y2 := y1) F e'
        have w := inv_ne F e
        generalize slopeC F x1 y1 x2 y2 = l at r1 ⊢
        generalize slopeC F x2 y2 x1 y1 = m at r2 ⊢
        generalize F.inv (x2 - x1) = i at w
        have hlm : l = m := by lin_comb (i) * r1, i * r2, (m - l) * w
        subst hlm
        simp only [tx, ty, Pt.P.injEq]
        exact ⟨by ring_eq, by lin_comb (-1) * r1⟩

theorem neg_on (a b : α) (p : Pt α) (hp : OnC a b p) : OnC a b (neg p) := by
  cases p with
  | O => trivial
  | P x y =>
    have hp' : y * y = x * x * x + a * x + b := hp
    show (-y) * (-y) = x * x * x + a * x + b; lin_comb hp'

theorem add_neg (F : Fld α) (a : α) (p : Pt α) : add F a p (neg p) = .O := by
  cases p with
  | O => rfl
  | P x y => exact add_opp F a rfl (by ring_eq)


/-- Associativity of `add` on the points of y^2 = x^3 + a x + b. Taken as
a hypothesis by the scalar-multiplication theorems (EcScalar.lean,
EcStraus.lean); see the file header for why it is not proved here. -/
def Assoc (F : Fld α) (a b : α) : Prop :=
  ∀ p q r : Pt α, OnC a b p → OnC a b q → OnC a b r → add F a (add F a p q) r = add F a p (add F a q r)

end

end Hyperdrive.PrecompileProof.EcGroup
