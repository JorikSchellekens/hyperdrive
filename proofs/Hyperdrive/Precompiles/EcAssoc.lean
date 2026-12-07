import Hyperdrive.Precompiles.EcGroup

/-!
# Associativity of the affine group law

`assoc`: on a nonsingular curve y^2 = x^3 + a x + b over a field with
2 != 0 (`Ell`), `add` (EcGroup.lean) is associative, the point at infinity
included. With `add_comm`, `add_neg` and `add_on` the points form an
abelian group.

The proof avoids the large polynomial identity of the textbook
computation. Every sum is read through its line (`line_of_add`,
`add_of_line`): P + Q = R with P, Q, -R on y = l x + c, where
x^3 + a x + b - (l x + c)^2 = (x - xP)(x - xQ)(x - xR) (`Vieta`, three
coefficient equations). For (P1 + P2) + P3, with lines L1 (through P1, P2,
-A) and L2 (through A, P3, -B), the function

  f = x^2 + (l1 l2 + xA) x + ((l1 + l2) c1 + x1 x2) - (l1 + l2) y

restricts to (x - x1)(x - x2) on L1 and to (x - x3)(x - xB) on L2
(`fcore`, two short certificates), so it vanishes at P1, P2, P3 and -B,
and xB = s^2 - 2 beta - x1 - x2 - x3 for its coefficients (s, beta). The
same construction for P1 + (P2 + P3) gives g with the same three zeros
P1, P2, P3. The difference f - g is a linear function; vanishing at P1,
P2 (or, when P1 = P2, at P1 with the tangent's direction: `dg`) and at P3
off the line L1 forces f = g (`finish`), hence xB = xD and then yB = yD.
The remaining configurations (an operand is the negative of another or of
a partial sum, P1 = P3, P2 = P3) reduce to the cancellation law
(P + Q) - Q = P (`cancel`) and commutativity.

Each identity here is a certificate of a few terms (checked by
`lin_comb`), found by solving for the multipliers of the hypotheses.
-/

namespace Hyperdrive.PrecompileProof.EcGroup

open Lean.Grind

set_option linter.unusedSectionVars false

variable {α : Type} [CommRing α] [DecidableEq α]

/-- A nonsingular curve over a ring with 2 != 0: no point with y = 0 is
singular (the cubic has no double root). -/
structure Ell (a b : α) : Prop where
  two : (2 : α) ≠ 0
  smooth : ∀ x : α, x * x * x + a * x + b = 0 → 3 * (x * x) + a ≠ 0

/-- The line y = l x + c meets the curve at x1, x2, x3:
x^3 + a x + b - (l x + c)^2 = (x - x1)(x - x2)(x - x3). -/
structure Vieta (a b l c x1 x2 x3 : α) : Prop where
  e1 : x1 + x2 + x3 = l * l
  e2 : x1 * x2 + x1 * x3 + x2 * x3 = a - 2 * l * c
  e3 : x1 * x2 * x3 = c * c - b

namespace Vieta

variable {a b l c x1 x2 x3 : α}

theorem swap12 (h : Vieta a b l c x1 x2 x3) : Vieta a b l c x2 x1 x3 :=
  ⟨(by lin_comb h.e1), (by lin_comb h.e2), (by lin_comb h.e3)⟩

theorem neg (h : Vieta a b l c x1 x2 x3) : Vieta a b (-l) (-c) x1 x2 x3 :=
  ⟨(by lin_comb h.e1), (by lin_comb h.e2), (by lin_comb h.e3)⟩

/-- The first point of the line is on the curve. -/
theorem on1 (h : Vieta a b l c x1 x2 x3) : (l * x1 + c) * (l * x1 + c) = x1 * x1 * x1 + a * x1 + b := by
  lin_comb (-(x1 * x1)) * h.e1, x1 * h.e2, (-1) * h.e3

/-- A point of the line on the curve is one of the three. -/
theorem root (h : Vieta a b l c x1 x2 x3) {x : α} (hx : (l * x + c) * (l * x + c) = x * x * x + a * x + b) :
    (x - x1) * (x - x2) * (x - x3) = 0 := by
  lin_comb (-(x * x)) * h.e1, x * h.e2, (-1) * h.e3, (-1) * hx

end Vieta

section
variable (F : Fld α) (a b : α)

include F in
theorem zero3 {u v w : α} (h : u * v * w = 0) : u = 0 ∨ v = 0 ∨ w = 0 := by
  by_cases hw : w = 0
  · exact Or.inr (Or.inr hw)
  have h' := no_zero_div F h hw
  by_cases hv : v = 0
  · exact Or.inr (Or.inl hv)
  exact Or.inl (no_zero_div F h' hv)

include F in
theorem sub_zero_of {u v : α} (h : u - v = 0) : u = v := Ring.sub_eq_zero_iff h

theorem add_eq_O {x1 y1 x2 y2 : α} (h : add F a (.P x1 y1) (.P x2 y2) = .O) : x1 = x2 ∧ y1 + y2 = 0 := by
  by_cases e : x1 = x2
  · by_cases o : y1 + y2 = 0
    · exact ⟨e, o⟩
    · rw [add_dbl F a e o] at h; cases h
  · rw [add_chord F a e] at h; cases h

/-! ## Sums and lines -/

/-- A sum P + Q = R of points other than O lies on a line: P, Q and -R
are the three points of y = l x + c on the curve. -/
theorem line_of_add {x1 y1 x2 y2 x3 y3 : α} (hP : OnC a b (.P x1 y1)) (hQ : OnC a b (.P x2 y2))
    (h : add F a (.P x1 y1) (.P x2 y2) = .P x3 y3) :
    ∃ l c, y1 = l * x1 + c ∧ y2 = l * x2 + c ∧ y3 = -(l * x3 + c) ∧ Vieta a b l c x1 x2 x3 := by
  have hP' : y1 * y1 = x1 * x1 * x1 + a * x1 + b := hP
  have hQ' : y2 * y2 = x2 * x2 * x2 + a * x2 + b := hQ
  by_cases e : x1 = x2
  · by_cases o : y1 + y2 = 0
    · rw [add_opp F a e o] at h; cases h
    · have ey := dbl_y F a b hP hQ e o
      subst e ey
      have hl := slopeT_rel (x1 := x1) F a o rfl
      rw [add_dbl F a rfl o] at h
      injection h with hx hy
      generalize slopeT F a x1 y1 = l at hl hx hy
      subst hx hy
      have e2 : x1 * x1 + x1 * tx l x1 x1 + x1 * tx l x1 x1 = a - 2 * l * (y1 - l * x1) := by
        simp only [tx]; lin_comb hl
      refine ⟨l, y1 - l * x1, by ring_eq, by ring_eq, by simp only [tx, ty]; ring_eq,
        ⟨by simp only [tx]; ring_eq, e2, ?_⟩⟩
      simp only [tx] at e2 ⊢
      lin_comb (-1) * hP', x1 * e2
  · have r := slopeC_rel (y1 := y1) (y2 := y2) F e
    rw [add_chord F a e] at h
    injection h with hx hy
    generalize slopeC F x1 y1 x2 y2 = l at r hx hy
    subst hx hy
    have e2 : x1 * x2 + x1 * tx l x1 x2 + x2 * tx l x1 x2 = a - 2 * l * (y1 - l * x1) := by
      apply cancelN F (sub_ne e)
      simp only [tx]
      lin_comb (-1) * hP', hQ', (l * (x2 - x1) + y1 + y2) * r
    refine ⟨l, y1 - l * x1, by ring_eq, (by lin_comb (-1) * r), by simp only [tx, ty]; ring_eq,
      ⟨by simp only [tx]; ring_eq, e2, ?_⟩⟩
    simp only [tx] at e2 ⊢
    lin_comb (-1) * hP', x1 * e2

/-- Conversely, two points of a line meeting the curve at x1, x2, x3 add
to the reflection of the third. -/
theorem add_of_line (hE : Ell a b) {l c x1 x2 x3 : α} (h : Vieta a b l c x1 x2 x3) :
    add F a (.P x1 (l * x1 + c)) (.P x2 (l * x2 + c)) = .P x3 (-(l * x3 + c)) := by
  by_cases e : x1 = x2
  · subst e
    have tg : l * ((l * x1 + c) + (l * x1 + c)) = 3 * (x1 * x1) + a := by
      lin_comb (-2 * x1) * h.e1, h.e2
    by_cases o : (l * x1 + c) + (l * x1 + c) = 0
    · exfalso
      have y0 : l * x1 + c = 0 := by
        have : (l * x1 + c) * 2 = 0 := by lin_comb o
        exact no_zero_div F this hE.two
      apply hE.smooth x1
      · lin_comb (-1) * h.on1, (l * x1 + c) * y0
      · lin_comb (-1) * tg, (2 * l) * y0
    · rw [add_dbl_of F a o tg]
      simp only [tx, ty, Pt.P.injEq]
      exact ⟨(by lin_comb (-1) * h.e1), (by lin_comb l * h.e1)⟩
  · rw [add_chord_of F a e (l := l) (by ring_eq)]
    simp only [tx, ty, Pt.P.injEq]
    exact ⟨(by lin_comb (-1) * h.e1), (by lin_comb l * h.e1)⟩

/-! ## The conic through the four points of two lines -/

/-- x^2 + beta x + gamma - s y. -/
def cf (β γ s x y : α) : α := x * x + β * x + γ - s * y

/-- For lines L1 (through x1, x2, w) and L2 (through w, x3, v) with the
point of L1 at w reflected onto L2, the conic with s = l1 + l2,
beta = l1 l2 + w, gamma = s c1 + u1 u2 restricts to (x - u1)(x - u2) on L1
and to (x - u3)(x - v) on L2, and v = s^2 - 2 beta - u1 - u2 - u3. -/
theorem fcore {l1 c1 l2 c2 u1 u2 w u3 v : α} (h1 : Vieta a b l1 c1 u1 u2 w) (h2 : Vieta a b l2 c2 w u3 v)
    (hr : -(l1 * w + c1) = l2 * w + c2) :
    (∀ x, cf (l1 * l2 + w) ((l1 + l2) * c1 + u1 * u2) (l1 + l2) x (l1 * x + c1) = (x - u1) * (x - u2)) ∧
    (∀ x, cf (l1 * l2 + w) ((l1 + l2) * c1 + u1 * u2) (l1 + l2) x (l2 * x + c2) = (x - u3) * (x - v)) ∧
    v = (l1 + l2) * (l1 + l2) - 2 * (l1 * l2 + w) - u1 - u2 - u3 := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · unfold cf; lin_comb x * h1.e1
  · unfold cf; lin_comb (-w) * h1.e1, h1.e2, (w + x) * h2.e1, (-1) * h2.e2, (l1 - l2) * hr
  · lin_comb h1.e1, h2.e1

include F in
/-- Two conics through P1 and P3, with the same slope along L1 at P1 and
P3 off L1, are equal. -/
theorem finish {β γ s β' γ' s' x1 y1 x3 y3 l1 c1 : α}
    (hy1 : y1 = l1 * x1 + c1) (h3 : ¬ y3 = l1 * x3 + c1)
    (f1 : cf β γ s x1 y1 = 0) (g1 : cf β' γ' s' x1 y1 = 0) (f3 : cf β γ s x3 y3 = 0) (g3 : cf β' γ' s' x3 y3 = 0)
    (hd : β - s * l1 = β' - s' * l1) : β = β' ∧ γ = γ' ∧ s = s' := by
  unfold cf at f1 g1 f3 g3
  have e : (s - s') * (l1 * x3 + c1 - y3) = 0 := by
    lin_comb (-s + s') * hy1, (-1) * f1, g1, f3, (-1) * g3, (x1 - x3) * hd
  have hs : s = s' := sub_zero_of F (no_zero_div F e (fun h => h3 (by lin_comb (-1) * h)))
  exact ⟨(by lin_comb hd, l1 * hs), (by lin_comb (s - s') * hy1, f1, (-1) * g1, (-x1) * hd, c1 * hs), hs⟩

include F in
/-- The algebraic core: (P1 + P2) + P3 and P1 + (P2 + P3) through their
lines (L1, L2 and L3, L4) have the same coordinates, when P3 is off L1,
x3 differs from x1 and x2, and either x1 != x2 or P1 = P2 with
x(P2 + P3) != x1. -/
theorem core {x1 y1 x2 y2 x3 y3 l1 c1 xA l2 c2 xB l3 c3 xC l4 c4 xD : α}
    (L1 : Vieta a b l1 c1 x1 x2 xA) (L2 : Vieta a b l2 c2 xA x3 xB) (r12 : -(l1 * xA + c1) = l2 * xA + c2)
    (L3 : Vieta a b l3 c3 x2 x3 xC) (L4 : Vieta a b l4 c4 xC x1 xD) (r34 : -(l3 * xC + c3) = l4 * xC + c4)
    (p1 : y1 = l1 * x1 + c1) (p1' : y1 = l4 * x1 + c4) (p2 : y2 = l1 * x2 + c1) (p2' : y2 = l3 * x2 + c3)
    (p3 : y3 = l2 * x3 + c2) (p3' : y3 = l3 * x3 + c3)
    (n31 : ¬ x3 = x1) (n32 : ¬ x3 = x2) (hn : ¬ y3 = l1 * x3 + c1)
    (hd : ¬ x1 = x2 ∨ (x1 = x2 ∧ ¬ x1 = xC)) :
    xB = xD ∧ l2 * xB + c2 = l4 * xD + c4 := by
  obtain ⟨F1, F2, FB⟩ := fcore a b L1 L2 r12
  obtain ⟨G1, G2, GD⟩ := fcore a b L3 L4 r34
  have hdF : (l1 * l2 + xA) - (l1 + l2) * l1 = -(x1 + x2) := by lin_comb L1.e1
  have hT : x1 = x2 → ¬ x1 = xC → (l3 * l4 + xC) - (l3 + l4) * l1 = -(x1 + x2) := by
    intro e hC
    subst e
    have q2 : y1 = l3 * x1 + c3 := by lin_comb p1, (-1) * p2, p2'
    have dg : (x1 - xC) * ((l3 * l4 + xC) - (l3 + l4) * l1 + 2 * x1) = 0 := by
      lin_comb (2 * x1) * L1.e1, (-1) * L1.e2, (-x1 - xC) * L3.e1, L3.e2, (-l1 + l3) * r34, (-2 * l1) * p1,
        (l1 - l3) * p1', (l1 + l3) * q2
    have := no_zero_div F (by lin_comb dg : ((l3 * l4 + xC) - (l3 + l4) * l1 + 2 * x1) * (x1 - xC) = 0)
      (fun h => hC (sub_zero_of F h))
    lin_comb this
  generalize l1 * l2 + xA = β at F1 F2 FB hdF
  generalize (l1 + l2) * c1 + x1 * x2 = γ at F1 F2 FB
  generalize l1 + l2 = s at F1 F2 FB hdF
  generalize l3 * l4 + xC = β' at G1 G2 GD hT
  generalize (l3 + l4) * c3 + x2 * x3 = γ' at G1 G2 GD
  generalize l3 + l4 = s' at G1 G2 GD hT
  have f1 : cf β γ s x1 y1 = 0 := by rw [p1, F1 x1]; ring_eq
  have f2 : cf β γ s x2 y2 = 0 := by rw [p2, F1 x2]; ring_eq
  have f3 : cf β γ s x3 y3 = 0 := by rw [p3, F2 x3]; ring_eq
  have fB : cf β γ s xB (l2 * xB + c2) = 0 := by rw [F2 xB]; ring_eq
  have g1 : cf β' γ' s' x1 y1 = 0 := by rw [p1', G2 x1]; ring_eq
  have g2 : cf β' γ' s' x2 y2 = 0 := by rw [p2', G1 x2]; ring_eq
  have g3 : cf β' γ' s' x3 y3 = 0 := by rw [p3', G1 x3]; ring_eq
  have gD : cf β' γ' s' xD (l4 * xD + c4) = 0 := by rw [G2 xD]; ring_eq
  have hd' : β - s * l1 = β' - s' * l1 := by
    rcases hd with hd | ⟨e, hC⟩
    · unfold cf at f1 g1 f2 g2
      have : (β - s * l1 - (β' - s' * l1)) * (x1 - x2) = 0 := by
        lin_comb (s - s') * p1, (-s + s') * p2, f1, (-1) * g1, (-1) * f2, g2
      exact sub_zero_of F (no_zero_div F this (fun h => hd (sub_zero_of F h)))
    · rw [hdF, hT e hC]
  obtain ⟨eb, eg, es⟩ := finish F p1 hn f1 g1 f3 g3 hd'
  subst eb eg es
  have exB : xB = xD := by rw [FB, GD]; ring_eq
  refine ⟨exB, ?_⟩
  subst exB
  unfold cf at fB gD
  by_cases s0 : s = 0
  · exfalso
    subst s0
    have h13 := F1 x3
    unfold cf at h13 f3
    have z : (x3 - x1) * (x3 - x2) = 0 := by lin_comb (-1) * h13, f3
    by_cases z1 : x3 - x1 = 0
    · exact n31 (sub_zero_of F z1)
    · exact n32 (sub_zero_of F (no_zero_div F (by lin_comb z : (x3 - x2) * (x3 - x1) = 0) z1))
  · have : (l2 * xB + c2 - (l4 * xB + c4)) * s = 0 := by lin_comb (-1) * fB, gD
    exact sub_zero_of F (no_zero_div F this s0)

end

/-! ## Points -/

section
variable (F : Fld α) (a b : α)

theorem neg_neg (p : Pt α) : neg (neg p) = p := by
  cases p with
  | O => rfl
  | P x y => show Pt.P x (-(-y)) = Pt.P x y; rw [show -(-y) = y by ring_eq]

include F in
/-- Two points with the same x: equal or opposite. -/
theorem same_x {x x' y1 y2 : α} (h1 : OnC a b (.P x y1)) (h2 : OnC a b (.P x' y2)) (e : x' = x) :
    Pt.P x' y2 = .P x y1 ∨ Pt.P x' y2 = neg (.P x y1) := by
  subst e
  by_cases o : y1 + y2 = 0
  · right; show Pt.P x' y2 = .P x' (-y1); rw [show y2 = -y1 by lin_comb o]
  · left; rw [dbl_y F a b h1 h2 rfl o]

theorem neg_add (hE : Ell a b) (p q : Pt α) (hp : OnC a b p) (hq : OnC a b q) :
    neg (add F a p q) = add F a (neg p) (neg q) := by
  cases p with
  | O => show neg q = add F a .O (neg q); rw [add_O_left]
  | P x1 y1 =>
    cases q with
    | O => exact (add_O_right F a _).symm
    | P x2 y2 =>
      cases hs : add F a (.P x1 y1) (.P x2 y2) with
      | O =>
        obtain ⟨e, o⟩ := add_eq_O F a hs
        show Pt.O = add F a (.P x1 (-y1)) (.P x2 (-y2))
        rw [add_opp F a e (by lin_comb (-1) * o)]
      | P x3 y3 =>
        obtain ⟨l, c, h1, h2, h3, hV⟩ := line_of_add F a b hp hq hs
        subst h1 h2 h3
        have := add_of_line F a b hE hV.neg
        show Pt.P x3 (-(-(l * x3 + c))) = add F a (.P x1 (-(l * x1 + c))) (.P x2 (-(l * x2 + c)))
        rw [show -(l * x1 + c) = -l * x1 + -c by ring_eq, show -(l * x2 + c) = -l * x2 + -c by ring_eq, this]
        congr 1; ring_eq

/-- Cancellation: (P + Q) - Q = P. -/
theorem cancel (hE : Ell a b) (p q : Pt α) (hp : OnC a b p) (hq : OnC a b q) :
    add F a (add F a p q) (neg q) = p := by
  cases p with
  | O => simpa using add_neg F a q
  | P x1 y1 =>
    cases q with
    | O => rfl
    | P x2 y2 =>
      cases hs : add F a (.P x1 y1) (.P x2 y2) with
      | O =>
        obtain ⟨e, o⟩ := add_eq_O F a hs
        show Pt.P x2 (-y2) = .P x1 y1
        rw [e, show -y2 = y1 by lin_comb (-1) * o]
      | P x3 y3 =>
        obtain ⟨l, c, h1, h2, h3, hV⟩ := line_of_add F a b hp hq hs
        subst h1 h2 h3
        have hV' : Vieta a b (-l) (-c) x3 x2 x1 :=
          ⟨(by lin_comb hV.e1), (by lin_comb hV.e2), (by lin_comb hV.e3)⟩
        have := add_of_line F a b hE hV'
        show add F a (.P x3 (-(l * x3 + c))) (.P x2 (-(l * x2 + c))) = .P x1 (l * x1 + c)
        rw [show -(l * x3 + c) = -l * x3 + -c by ring_eq, show -(l * x2 + c) = -l * x2 + -c by ring_eq, this]
        congr 1; ring_eq

/-- P + (-P + R) = R. -/
theorem cancel' (hE : Ell a b) (p r : Pt α) (hp : OnC a b p) (hr : OnC a b r) :
    add F a p (add F a (neg p) r) = r := by
  have hn := neg_on a b p hp
  rw [add_comm F a b _ _ hp (add_on F a b _ _ hn hr), add_comm F a b _ _ hn hr]
  have := cancel F a b hE r (neg p) hr hn
  rwa [neg_neg] at this

/-- P + Q = P only for Q = O. -/
theorem add_id (hE : Ell a b) (p q : Pt α) (hp : OnC a b p) (hq : OnC a b q) (h : add F a p q = p) : q = .O := by
  rw [← cancel F a b hE q p hq hp, add_comm F a b _ _ hq hp, h, add_neg]

/-- The configurations without coincidences: all four sums through
their lines (`core`). P1 = P2 is allowed when P2 + P3 != P1. -/
theorem assoc_core {x1 y1 x2 y2 x3 y3 : α}
    (o1 : OnC a b (.P x1 y1)) (o2 : OnC a b (.P x2 y2)) (o3 : OnC a b (.P x3 y3))
    (n12 : add F a (.P x1 y1) (.P x2 y2) ≠ .O) (n31 : ¬ x3 = x1) (n32 : ¬ x3 = x2)
    (hA3 : add F a (.P x1 y1) (.P x2 y2) ≠ neg (.P x3 y3))
    (hC1 : add F a (.P x2 y2) (.P x3 y3) ≠ neg (.P x1 y1))
    (hd : ¬ x1 = x2 ∨ (x1 = x2 ∧ add F a (.P x2 y2) (.P x3 y3) ≠ .P x1 y1)) :
    add F a (add F a (.P x1 y1) (.P x2 y2)) (.P x3 y3) = add F a (.P x1 y1) (add F a (.P x2 y2) (.P x3 y3)) := by
  have o3' : y3 * y3 = x3 * x3 * x3 + a * x3 + b := o3
  cases eA : add F a (.P x1 y1) (.P x2 y2) with
  | O => exact absurd eA n12
  | P xA yA =>
  have oA : OnC a b (.P xA yA) := eA ▸ add_on F a b _ _ o1 o2
  obtain ⟨l1, c1, q1, q2, qA, L1⟩ := line_of_add F a b o1 o2 eA
  rw [eA] at hA3
  cases eC : add F a (.P x2 y2) (.P x3 y3) with
  | O => exact absurd (add_eq_O F a eC).1.symm n32
  | P xC yC =>
  have oC : OnC a b (.P xC yC) := eC ▸ add_on F a b _ _ o2 o3
  obtain ⟨l3, c3, q2', q3', qC, L3⟩ := line_of_add F a b o2 o3 eC
  rw [eC] at hC1 hd
  cases eB : add F a (.P xA yA) (.P x3 y3) with
  | O =>
    obtain ⟨e, o⟩ := add_eq_O F a eB
    exact absurd (show Pt.P xA yA = Pt.P x3 (-y3) by rw [e, show yA = -y3 by lin_comb o]) hA3
  | P xB yB =>
  obtain ⟨l2, c2, qA', q3, qB, L2⟩ := line_of_add F a b oA o3 eB
  cases eD : add F a (.P x1 y1) (.P xC yC) with
  | O =>
    obtain ⟨e, o⟩ := add_eq_O F a eD
    exact absurd (show Pt.P xC yC = Pt.P x1 (-y1) by rw [e, show yC = -y1 by lin_comb o]) hC1
  | P xD yD =>
  obtain ⟨l4, c4, q1', qC', qD, L4⟩ := line_of_add F a b o1 oC eD
  have hn : ¬ y3 = l1 * x3 + c1 := by
    intro h
    have z := L1.root (x := x3) (by rw [← h]; exact o3')
    rcases zero3 F z with z | z | z
    · exact n31 (sub_zero_of F z)
    · exact n32 (sub_zero_of F z)
    · have e := sub_zero_of F z
      apply hA3
      show Pt.P xA yA = .P x3 (-y3)
      rw [e, qA, h, e]
  have hd' : ¬ x1 = x2 ∨ (x1 = x2 ∧ ¬ x1 = xC) := by
    rcases hd with hd | ⟨e, hC⟩
    · exact Or.inl hd
    · refine Or.inr ⟨e, fun ex => ?_⟩
      rcases same_x F a b o1 oC ex.symm with h | h
      · exact hC h
      · exact hC1 h
  obtain ⟨exB, ey⟩ := core F a b L1 L2 (by rw [← qA, ← qA']) L3 L4.swap12 (by rw [← qC, ← qC'])
    q1 q1' q2 q2' q3 q3' n31 n32 hn hd'
  rw [qB, qD, ey, exB]

theorem assoc (hE : Ell a b) : Assoc F a b := by
  intro p q r hp hq hr
  have on := add_on F a b
  have nn := neg_on a b
  by_cases h1 : q = neg p
  · subst h1
    rw [add_neg, add_O_left, cancel' F a b hE p r hp hr]
  by_cases h2 : r = neg q
  · subst h2
    rw [cancel F a b hE p q hp hq, add_neg, add_O_right]
  by_cases h3 : r = neg p
  · subst h3
    rw [add_comm F a b p q hp hq, cancel F a b hE q p hq hp, add_comm F a b q _ hq (nn p hp),
      cancel' F a b hE p q hp hq]
  by_cases h4 : r = p
  · subst h4
    rw [add_comm F a b r (add F a q r) hr (on _ _ hq hr), add_comm F a b q r hq hr]
  by_cases h5 : add F a p q = neg r
  · have e : r = neg (add F a p q) := by rw [h5, neg_neg]
    subst e
    rw [add_neg, neg_add F a b hE p q hp hq, add_comm F a b (neg p) (neg q) (nn p hp) (nn q hq),
      cancel' F a b hE q (neg p) hq (nn p hp), add_neg]
  by_cases h6 : add F a q r = neg p
  · have e : p = neg (add F a q r) := by rw [h6, neg_neg]
    subst e
    have oqr := on _ _ hq hr
    rw [add_comm F a b (neg (add F a q r)) (add F a q r) (nn _ oqr) oqr, add_neg,
      neg_add F a b hE q r hq hr, add_comm F a b _ q (on _ _ (nn q hq) (nn r hr)) hq,
      cancel' F a b hE q (neg r) hq (nn r hr), add_comm F a b (neg r) r (nn r hr) hr, add_neg]
  cases p with
  | O => simp
  | P x1 y1 =>
  cases q with
  | O => simp
  | P x2 y2 =>
  cases r with
  | O => simp
  | P x3 y3 =>
  have n12 : add F a (.P x1 y1) (.P x2 y2) ≠ .O := fun h => by
    obtain ⟨e, o⟩ := add_eq_O F a h
    exact h1 (show Pt.P x2 y2 = .P x1 (-y1) by rw [e, show y2 = -y1 by lin_comb o])
  have n31 : ¬ x3 = x1 := fun e => by rcases same_x F a b hp hr e with h | h; exact h4 h; exact h3 h
  by_cases h7 : Pt.P x2 y2 = .P x1 y1
  · have n32 : ¬ x3 = x2 := fun e => n31 (by injection h7 with e'; rw [e, e'])
    refine assoc_core F a b hp hq hr n12 n31 n32 h5 h6 (Or.inr ⟨by injection h7 with e'; exact e'.symm, ?_⟩)
    intro h
    rw [h7] at h
    exact absurd (add_id F a b hE _ _ hp hr h) (by simp)
  by_cases h8 : Pt.P x3 y3 = .P x2 y2
  · rw [h8] at hr h5 h6 ⊢
    have n21 : ¬ x1 = x2 := fun e => by
      rcases same_x F a b hq hp e with h | h
      · exact h7 h.symm
      · exact h1 (by rw [h, neg_neg])
    have key := assoc_core F a b hq hq hp
      (fun h => by
        obtain ⟨e, o⟩ := add_eq_O F a h
        exact h2 (by rw [h8]; show Pt.P x2 y2 = .P x2 (-y2); congr 1; lin_comb o))
      n21 n21 h6 (by rwa [add_comm F a b _ _ hp hq] at h5)
      (Or.inr ⟨rfl, fun h => by exact absurd (add_id F a b hE _ _ hq hp h) (by simp)⟩)
    rw [add_comm F a b _ _ (on _ _ hp hq) hq, add_comm F a b _ _ hp hq, ← key,
      add_comm F a b _ _ (on _ _ hq hq) hp]
  have n32 : ¬ x3 = x2 := fun e => by
    rcases same_x F a b hq hr e with h | h; exact h8 h; exact h2 h
  have n21 : ¬ x1 = x2 := fun e => by
    rcases same_x F a b hq hp e with h | h
    · exact h7 h.symm
    · exact h1 (by rw [h, neg_neg])
  exact assoc_core F a b hp hq hr n12 n31 n32 h5 h6 (Or.inl n21)


include F in
/-- 2 != 0 and a nonzero discriminant 4 a^3 + 27 b^2: nonsingular. -/
theorem ell_of_disc (two : (2 : α) ≠ 0) (hd : 4 * a * a * a + 27 * b * b ≠ 0) : Ell a b := by
  refine ⟨two, fun x hx h3 => hd ?_⟩
  lin_comb (-9 * (2 * a * x - 3 * b)) * hx, (4 * a * a + 6 * a * x * x - 9 * b * x) * h3

end

end Hyperdrive.PrecompileProof.EcGroup
