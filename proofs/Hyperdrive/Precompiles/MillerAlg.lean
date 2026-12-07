import Hyperdrive.Ring

/-!
# Miller's algorithm over a commutative ring: the textbook reference

The reference for the Miller loop theorems (MillerBnRef.lean,
MillerBlsRef.lean), stated in any commutative ring K (the instance is
Fp12, F12Ring.lean): affine points (X, Y) of K, the textbook slopes

- tangent: 3 X^2 / (2 Y), chord: (Y_B - Y_A) / (X_B - X_A),

with `kinv` the inverse in K (`kinv a` is b with a b = 1 if there is one,
else 0: as `Circuit.inv`, never used at a non-unit by the theorems), the
third point (Λ^2 - X_A - X_B, Λ (X_A - X_3) - Y_A), and the line through A
with slope Λ evaluated at P = (x_P, y_P):

  l_{A,Λ}(P) = (y_P - Y_A) - Λ (x_P - X_A).

`loopS c ds xP yP Q` is Miller's loop over the signed digits ds (most
significant first, the leading 1 dropped): per digit f <- f^2 l_{T,T}(P),
T <- 2T, then for a digit 1 (resp. -1) f <- f l_{T,Q}(P) (resp. l_{T,-Q}),
T <- T + Q (resp. T - Q). Every line is multiplied by the constant c; c = 1
is the textbook loop (`loop`). `loopS_scale`: scaling every line by c
scales the result by c^E, E = `lineExp ds` (the lines counted with the
squarings that follow them), and leaves the points unchanged.
-/

namespace Hyperdrive.PrecompileProof.MillerAlg

open Lean.Grind

variable {K : Type} [CommRing K]

/-- An affine point with coordinates in K. -/
@[ext] structure EPt (K : Type) where
  X : K
  Y : K

/-- The inverse of a when there is one, else 0. -/
noncomputable def kinv (a : K) : K :=
  open Classical in if h : ∃ b : K, a * b = 1 then Classical.choose h else 0

/-- An inverse is unique: a b = 1 gives `kinv a = b`. -/
theorem kinv_eq {a b : K} (h : a * b = 1) : kinv a = b := by
  have hex : ∃ c : K, a * c = 1 := ⟨b, h⟩
  unfold kinv
  split
  · rename_i hex'
    have hc := Classical.choose_spec hex'
    generalize Classical.choose hex' = c at hc ⊢
    have e : c = c * (a * b) := by rw [h, Semiring.mul_one]
    rw [e]
    lin_comb b * hc
  · contradiction

def eneg (A : EPt K) : EPt K := ⟨A.X, -A.Y⟩

/-- The tangent slope 3 X^2 / (2 Y). -/
noncomputable def tanSlope (A : EPt K) : K := 3 * (A.X * A.X) * kinv (A.Y + A.Y)

/-- The chord slope (Y_B - Y_A) / (X_B - X_A). -/
noncomputable def chordSlope (A B : EPt K) : K := (B.Y - A.Y) * kinv (B.X - A.X)

/-- The third point on the line through A with slope Λ and the point with
x-coordinate x2, negated: A + B (A + A for the tangent). -/
def third (A : EPt K) (x2 Λ : K) : EPt K :=
  let X3 := Λ * Λ - A.X - x2
  ⟨X3, Λ * (A.X - X3) - A.Y⟩

/-- The line through A with slope Λ at (xP, yP). -/
def line (A : EPt K) (Λ xP yP : K) : K := (yP - A.Y) - Λ * (xP - A.X)

/-- A doubling step, the line scaled by c. -/
noncomputable def dblS (c xP yP : K) (st : K × EPt K) : K × EPt K :=
  (st.1 * st.1 * (line st.2 (tanSlope st.2) xP yP * c), third st.2 st.2.X (tanSlope st.2))

/-- An addition step with B, the line scaled by c. -/
noncomputable def addS (c xP yP : K) (B : EPt K) (st : K × EPt K) : K × EPt K :=
  (st.1 * (line st.2 (chordSlope st.2 B) xP yP * c), third st.2 B.X (chordSlope st.2 B))

/-- One signed digit: double, then add Q (digit 1) or -Q (digit -1). -/
noncomputable def digitS (c xP yP : K) (Q : EPt K) (st : K × EPt K) (d : Int) : K × EPt K :=
  let st := dblS c xP yP st
  if d = 1 then addS c xP yP Q st else if d = -1 then addS c xP yP (eneg Q) st else st

/-- Miller's loop over the digits, lines scaled by c, from (1, Q). -/
noncomputable def loopS (c : K) (ds : List Int) (xP yP : K) (Q : EPt K) : K × EPt K :=
  ds.foldl (digitS c xP yP Q) (1, Q)

/-- The textbook loop: f_{m,Q}(P) and [m]Q for m = 1 followed by ds. -/
noncomputable def loop (ds : List Int) (xP yP : K) (Q : EPt K) : K × EPt K := loopS 1 ds xP yP Q

/-- How a digit changes the exponent of the scale. -/
def expStep (e : Nat) (d : Int) : Nat := if d = 1 ∨ d = -1 then 2 * e + 2 else 2 * e + 1

/-- The number of lines, each counted 2^k for the k squarings after it. -/
def lineExp (ds : List Int) : Nat := ds.foldl expStep 0

theorem pow_two_mul_add (c : K) (e k : Nat) : c ^ (2 * e + k) = c ^ e * c ^ e * c ^ k := by
  rw [Semiring.pow_add, Nat.two_mul, Semiring.pow_add]

theorem digitS_scale (c xP yP : K) (Q : EPt K) (g : K) (A : EPt K) (e : Nat) (d : Int) :
    digitS c xP yP Q (g * c ^ e, A) d =
      ((digitS 1 xP yP Q (g, A) d).1 * c ^ expStep e d, (digitS 1 xP yP Q (g, A) d).2) := by
  unfold digitS expStep
  by_cases h1 : d = 1
  · simp only [h1, ite_true, true_or, dblS, addS]
    rw [pow_two_mul_add]
    refine Prod.ext ?_ rfl
    show _ = _
    simp only [Semiring.pow_two]
    ring_eq
  · by_cases h2 : d = -1
    · simp only [h2, ite_true, or_true, dblS, addS, show ¬((-1 : Int) = 1) by decide, ite_false]
      rw [pow_two_mul_add]
      refine Prod.ext ?_ rfl
      simp only [Semiring.pow_two]
      ring_eq
    · simp only [h1, h2, ite_false, or_self, dblS]
      rw [pow_two_mul_add]
      refine Prod.ext ?_ rfl
      simp only [Semiring.pow_one]
      ring_eq

theorem foldl_scale (c xP yP : K) (Q : EPt K) :
    ∀ (ds : List Int) (g : K) (A : EPt K) (e : Nat),
      ds.foldl (digitS c xP yP Q) (g * c ^ e, A) =
        ((ds.foldl (digitS 1 xP yP Q) (g, A)).1 * c ^ (ds.foldl expStep e),
         (ds.foldl (digitS 1 xP yP Q) (g, A)).2)
  | [], g, A, e => rfl
  | d :: ds, g, A, e => by
    simp only [List.foldl_cons]
    rw [digitS_scale]
    exact foldl_scale c xP yP Q ds _ _ _

/-- Scaling every line by c scales f by c^E and leaves T unchanged. -/
theorem loopS_scale (c : K) (ds : List Int) (xP yP : K) (Q : EPt K) :
    loopS c ds xP yP Q = ((loop ds xP yP Q).1 * c ^ lineExp ds, (loop ds xP yP Q).2) := by
  unfold loopS loop loopS lineExp
  have h := foldl_scale c xP yP Q ds 1 Q 0
  rw [Semiring.pow_zero, Semiring.mul_one] at h
  exact h

/-- An addition step scaled by c is the textbook one times c. -/
theorem addS_scale (c xP yP : K) (B : EPt K) (g : K) (A : EPt K) :
    addS c xP yP B (g, A) = ((addS 1 xP yP B (g, A)).1 * c, (addS 1 xP yP B (g, A)).2) := by
  unfold addS
  refine Prod.ext ?_ rfl
  show g * (line A (chordSlope A B) xP yP * c) = g * (line A (chordSlope A B) xP yP * 1) * c
  ring_eq

/-! ## Products over lists -/

/-- The product of a list. -/
def prodL : List K → K
  | [] => 1
  | a :: l => a * prodL l

theorem prodL_mul {α : Type} (g h : α → K) :
    ∀ l : List α, prodL (l.map g) * prodL (l.map h) = prodL (l.map (fun r => g r * h r))
  | [] => by simp only [List.map, prodL]; ring_eq
  | a :: l => by
    simp only [List.map, prodL]
    rw [← prodL_mul g h l]
    ring_eq

theorem prodL_sq_mul {α : Type} (g h : α → K) (l : List α) :
    prodL (l.map g) * prodL (l.map g) * prodL (l.map h) = prodL (l.map (fun r => g r * g r * h r)) := by
  rw [prodL_mul g g, prodL_mul (fun r => g r * g r) h]

theorem prodL_one {α : Type} : ∀ l : List α, prodL (l.map (fun _ => (1 : K))) = 1
  | [] => rfl
  | _ :: l => by simp only [List.map, prodL]; rw [prodL_one l]; ring_eq

theorem mul_pow' (a b : K) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; ring_eq
  | k + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, mul_pow' a b k]; ring_eq

theorem prodL_pow {α : Type} (g : α → K) (k : Nat) :
    ∀ l : List α, prodL (l.map (fun r => g r ^ k)) = prodL (l.map g) ^ k
  | [] => by simp only [List.map, prodL]; rw [Semiring.one_pow]
  | a :: l => by
    simp only [List.map, prodL]
    rw [prodL_pow g k l, mul_pow']

end Hyperdrive.PrecompileProof.MillerAlg
