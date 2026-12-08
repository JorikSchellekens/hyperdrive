import Hyperdrive.Precompiles.F12Ring
import Hyperdrive.Precompiles.BlsMapField
import Hyperdrive.Precompiles.EcModule

/-!
# The Fp12 inverse's gate argument is nonzero for nonzero f

`inv12` (CircuitRef.lean) inverts f in Fp12 = Fp2[w]/(w^6 - xi) through
the norms Fp12 -> Fp6 -> Fp2 -> Fp: nn = f conj(f) (in Fp6 = Fp2[v]/(v^3 - xi),
v = w^2), d = N(nn) (the cubic norm), then the inverse of norm2(d) in Fp.
`inv12Arg f` is norm2(d), the argument of that inverse gate.
`inv12Arg_ne`: it is nonzero whenever f != 0, given that N(xi) = norm2(xi)
is neither a square nor a cube in Fp (n = 1 mod 3), which is what makes
the tower polynomials irreducible. No field theory: the argument is
elementary.

- Fp2: `norm2` is multiplicative and nonzero off 0 (`EcModule.norm_ne_zero`),
  so Fp2 has no zero divisors (`f2_mul_eq_zero`).
- `no_cube`: x a2^3 = a1^3 forces a2 = 0 (else N(xi) N(a2)^3 = N(a1)^3,
  and raising to (n - 1)/3 gives N(xi)^((n-1)/3) = 1 by Fermat).
  `no_square`: x b^2 = a^2 forces b = 0, the same way with (n - 1)/2.
- The cubic norm N3(a) = a0 t0 + xi (a2 t1 + a1 t2) with the adjugate
  t = (a0^2 - xi a1 a2, xi a2^2 - a0 a1, a1^2 - a0 a2). If t = 0 then
  xi a2^3 = a1^3 (`adj_zero`), so a = 0. The adjugate of the adjugate is
  N3(a) a (`adj_adj`), so N3(a) = 0 with a != 0 makes t or adj(t) a
  nonzero element with zero adjugate: `n3_ne`.
- Fp12: nn = A^2 - v B^2 for f = A + w B. nn = 0 with B != 0 gives
  N3(A)^2 = xi N3(B)^2 (`n3_sq`, `n3_v`), excluded by `no_square`; with
  B = 0 it gives N3(A)^2 = 0, so A = 0.

The hypotheses on N(xi) are kernel computations (`fpow`) for each curve
(BlsNorm/BnNorm sections at the end).
-/

namespace Hyperdrive.PrecompileProof.F12Norm

open Hyperdrive.PrecompileProof
open Circuit Tower Field F12Ring Ref Lean.Grind

set_option linter.unusedSectionVars false

variable {n : Nat} [NeZero n]

theorem norm2_mul (x y : F2 (Fin n)) : norm2 (x * y) = norm2 x * norm2 y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  show (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) = (a * a + b * b) * (c * c + d * d)
  ring_eq

theorem pow_mul_distrib {α : Type} [CommRing α] (a b : α) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; ring_eq
  | k + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, pow_mul_distrib a b k]; ring_eq

section Field
variable (hp : Prime.IsPrime n) (h3 : n % 4 = 3) (hne : (-1 : Fin n) ≠ 1)

include hp h3 hne

theorem norm2_ne {x : F2 (Fin n)} (h : x ≠ 0) : norm2 x ≠ 0 := EcModule.norm_ne_zero hp h3 hne x h

theorem f2_mul_eq_zero {x y : F2 (Fin n)} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · by_cases hy : y = 0
    · exact Or.inr hy
    · exfalso
      have e := norm2_mul x y
      rw [h] at e
      have z : norm2 (0 : F2 (Fin n)) = 0 := by show (0 : Fin n) * 0 + 0 * 0 = 0; ring_eq
      rw [z] at e
      exact Fermat.mul_ne_zero hp (norm2_ne hp h3 hne hx) (norm2_ne hp h3 hne hy) e.symm

theorem f2_sq_eq_zero {x : F2 (Fin n)} (h : x * x = 0) : x = 0 := by
  rcases f2_mul_eq_zero hp h3 hne h with h | h <;> exact h

end Field

theorem pow_ne (hp : Prime.IsPrime n) {c : Fin n} (hc : c ≠ 0) : ∀ k : Nat, c ^ k ≠ 0
  | 0 => by rw [Semiring.pow_zero]; exact Fermat.one_ne_zero hp
  | k + 1 => by rw [Semiring.pow_succ]; exact Fermat.mul_ne_zero hp (pow_ne hp hc k) hc

/-- The residue argument in Fin n: x c^(k+1) = d^(k+1) with x, c != 0 and
(k + 1) e = n - 1 gives x^e = 1 (Fermat). -/
theorem residue (hp : Prime.IsPrime n) {x c d : Fin n} {k e : Nat} (hke : (k + 1) * e = n - 1) (hx : x ≠ 0)
    (hc : c ≠ 0) (h : x * c ^ (k + 1) = d ^ (k + 1)) : x ^ e = 1 := by
  have hd : d ≠ 0 := by
    intro hd0
    rw [hd0, Fermat.zero_pow'] at h
    exact Fermat.mul_ne_zero hp hx (pow_ne hp hc _) h
  have e1 : (x * c ^ (k + 1)) ^ e = (d ^ (k + 1)) ^ e := by rw [h]
  rw [pow_mul_distrib, ← Fermat.pow_mul', ← Fermat.pow_mul', hke, Fermat.fermat hp c hc,
    Fermat.fermat hp d hd] at e1
  rw [← e1, Semiring.mul_one]

/-! ## The cubic norm -/

section Cubic
variable (X : F2 (Fin n))

def t0 (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) := a0 * a0 - X * (a1 * a2)
def t1 (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) := X * (a2 * a2) - a0 * a1
def t2 (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) := a1 * a1 - a0 * a2
/-- N3(a), the determinant of multiplication by a0 + a1 v + a2 v^2. -/
def n3 (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) :=
  a0 * t0 X a0 a1 a2 + X * (a2 * t1 X a0 a1 a2 + a1 * t2 a0 a1 a2)

theorem adj_adj0 (a0 a1 a2 : F2 (Fin n)) :
    t0 X (t0 X a0 a1 a2) (t1 X a0 a1 a2) (t2 a0 a1 a2) = n3 X a0 a1 a2 * a0 := by
  simp only [t0, t1, t2, n3]; ring_eq
theorem adj_adj1 (a0 a1 a2 : F2 (Fin n)) :
    t1 X (t0 X a0 a1 a2) (t1 X a0 a1 a2) (t2 a0 a1 a2) = n3 X a0 a1 a2 * a1 := by
  simp only [t0, t1, t2, n3]; ring_eq
theorem adj_adj2 (a0 a1 a2 : F2 (Fin n)) :
    t2 (t0 X a0 a1 a2) (t1 X a0 a1 a2) (t2 a0 a1 a2) = n3 X a0 a1 a2 * a2 := by
  simp only [t0, t1, t2, n3]; ring_eq

/-- N3(a^2) = N3(a)^2. -/
theorem n3_sq (a0 a1 a2 : F2 (Fin n)) :
    n3 X (a0 * a0 + 2 * X * (a1 * a2)) (2 * (a0 * a1) + X * (a2 * a2)) (a1 * a1 + 2 * (a0 * a2)) =
      n3 X a0 a1 a2 * n3 X a0 a1 a2 := by
  simp only [t0, t1, t2, n3]; ring_eq

/-- N3(v c) = xi N3(c). -/
theorem n3_v (c0 c1 c2 : F2 (Fin n)) : n3 X (X * c2) c0 c1 = X * n3 X c0 c1 c2 := by
  simp only [t0, t1, t2, n3]; ring_eq

variable (hp : Prime.IsPrime n) (h3 : n % 4 = 3) (hne : (-1 : Fin n) ≠ 1) (hX : norm2 X ≠ 0)

include hp h3 hne hX

theorem no_cube (hc : n % 3 = 1) (hcube : norm2 X ^ ((n - 1) / 3) ≠ 1) {a1 a2 : F2 (Fin n)}
    (h : X * (a2 * a2 * a2) = a1 * a1 * a1) : a2 = 0 := by
  apply Classical.byContradiction
  intro ha2
  have e := congrArg norm2 h
  simp only [norm2_mul] at e
  have e' : norm2 X * norm2 a2 ^ 3 = norm2 a1 ^ 3 := by
    rw [show norm2 a2 ^ 3 = norm2 a2 * norm2 a2 * norm2 a2 by ring_eq,
      show norm2 a1 ^ 3 = norm2 a1 * norm2 a1 * norm2 a1 by ring_eq, ← e]
  exact hcube (residue hp (k := 2) (by omega) hX (norm2_ne hp h3 hne ha2) e')

theorem no_square (hsq : norm2 X ^ ((n - 1) / 2) ≠ 1) {a b : F2 (Fin n)}
    (h : X * (b * b) = a * a) : b = 0 := by
  apply Classical.byContradiction
  intro hb
  have e := congrArg norm2 h
  simp only [norm2_mul] at e
  have e' : norm2 X * norm2 b ^ 2 = norm2 a ^ 2 := by
    rw [show norm2 b ^ 2 = norm2 b * norm2 b by ring_eq, show norm2 a ^ 2 = norm2 a * norm2 a by ring_eq, ← e]
  exact hsq (residue hp (k := 1) (by omega) hX (norm2_ne hp h3 hne hb) e')

variable (hc : n % 3 = 1) (hcube : norm2 X ^ ((n - 1) / 3) ≠ 1)
include hc hcube

/-- A zero adjugate means a = 0. -/
theorem adj_zero {a0 a1 a2 : F2 (Fin n)} (h0 : t0 X a0 a1 a2 = 0) (h1 : t1 X a0 a1 a2 = 0)
    (h2 : t2 a0 a1 a2 = 0) : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  simp only [t0, t1, t2] at h0 h1 h2
  have c : X * (a2 * a2 * a2) = a1 * a1 * a1 := by lin_comb a2 * h1, (-a1) * h2
  have z2 := no_cube X hp h3 hne hX hc hcube c
  subst z2
  have z1 : a1 = 0 := f2_sq_eq_zero hp h3 hne (by lin_comb h2)
  subst z1
  have z0 : a0 = 0 := f2_sq_eq_zero hp h3 hne (by lin_comb h0)
  exact ⟨z0, rfl, rfl⟩

/-- The cubic norm of a nonzero element of Fp6 is nonzero. -/
theorem n3_ne {a0 a1 a2 : F2 (Fin n)} (ha : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0)) : n3 X a0 a1 a2 ≠ 0 := by
  intro hN
  by_cases ht : t0 X a0 a1 a2 = 0 ∧ t1 X a0 a1 a2 = 0 ∧ t2 a0 a1 a2 = 0
  · exact ha (adj_zero X hp h3 hne hX hc hcube ht.1 ht.2.1 ht.2.2)
  · apply ht
    apply adj_zero X hp h3 hne hX hc hcube
    · rw [adj_adj0, hN]; ring_eq
    · rw [adj_adj1, hN]; ring_eq
    · rw [adj_adj2, hN]; ring_eq

variable (hsq : norm2 X ^ ((n - 1) / 2) ≠ 1)
include hsq

/-- f conj(f) = A^2 - v B^2 is nonzero for f = A + w B != 0. -/
theorem nn_ne (c0 c1 c2 c3 c4 c5 : F2 (Fin n))
    (hf : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0)) :
    ¬ (c0 * c0 + X * (2 * (c2 * c4) - 2 * (c1 * c5) - c3 * c3) = 0 ∧
       2 * (c0 * c2) - c1 * c1 + X * (c4 * c4 - 2 * (c3 * c5)) = 0 ∧
       2 * (c0 * c4) - 2 * (c1 * c3) + c2 * c2 - X * (c5 * c5) = 0) := by
  intro ⟨e0, e2, e4⟩
  -- A^2 = v B^2, coordinatewise
  have hA : n3 X (c0 * c0 + 2 * X * (c2 * c4)) (2 * (c0 * c2) + X * (c4 * c4)) (c2 * c2 + 2 * (c0 * c4)) =
      n3 X (X * (c3 * c3 + 2 * (c1 * c5))) (c1 * c1 + 2 * X * (c3 * c5)) (2 * (c1 * c3) + X * (c5 * c5)) := by
    have q0 : c0 * c0 + 2 * X * (c2 * c4) = X * (c3 * c3 + 2 * (c1 * c5)) := by lin_comb e0
    have q1 : 2 * (c0 * c2) + X * (c4 * c4) = c1 * c1 + 2 * X * (c3 * c5) := by lin_comb e2
    have q2 : c2 * c2 + 2 * (c0 * c4) = 2 * (c1 * c3) + X * (c5 * c5) := by lin_comb e4
    rw [q0, q1, q2]
  rw [n3_sq, n3_v, n3_sq] at hA
  by_cases hB : c1 = 0 ∧ c3 = 0 ∧ c5 = 0
  · obtain ⟨r1, r3, r5⟩ := hB
    subst r1 r3 r5
    have z : n3 X c0 c2 c4 * n3 X c0 c2 c4 = 0 := by
      rw [hA]; simp only [n3, t0, t1, t2]; ring_eq
    have := n3_ne X hp h3 hne hX hc hcube (a0 := c0) (a1 := c2) (a2 := c4)
      (fun ⟨z0, z2, z4⟩ => hf ⟨z0, rfl, z2, rfl, z4, rfl⟩)
    exact this (f2_sq_eq_zero hp h3 hne z)
  · have hNB := n3_ne X hp h3 hne hX hc hcube hB
    exact hNB (no_square X hp h3 hne hX hsq (a := n3 X c0 c2 c4) (by rw [hA]))

end Cubic

/-! ## inv12Arg -/

section Inv
variable (X : F2 (Fin n)) (gx : Xi n) (hxi : ∀ x, mulxi gx x = X * x)
  (hp : Prime.IsPrime n) (h3 : n % 4 = 3) (hne : (-1 : Fin n) ≠ 1) (hX : norm2 X ≠ 0)
  (hc : n % 3 = 1) (hcube : norm2 X ^ ((n - 1) / 3) ≠ 1) (hsq : norm2 X ^ ((n - 1) / 2) ≠ 1)

include hxi hp h3 hne hX hc hcube hsq

/-- The argument of `inv12`'s inverse gate is nonzero for f != 0. -/
theorem inv12Arg_ne (f : F12 (Fin n))
    (hf : ¬ (f.c0 = 0 ∧ f.c1 = 0 ∧ f.c2 = 0 ∧ f.c3 = 0 ∧ f.c4 = 0 ∧ f.c5 = 0)) : inv12Arg gx f ≠ 0 := by
  have hnn : mk n X (Ref.mul12 gx f (conj12 f)) = mk n X f * conj (mk n X f) := by
    rw [mul12_eq X gx hxi, conj12_eq X]
  have e0 := congrArg (fun g : R12 n X => g.c.c0) hnn
  have e2 := congrArg (fun g : R12 n X => g.c.c2) hnn
  have e4 := congrArg (fun g : R12 n X => g.c.c4) hnn
  simp only [mul_c, conj_c, c_mk, mulC] at e0 e2 e4
  unfold inv12Arg
  dsimp only
  generalize Ref.mul12 gx f (conj12 f) = nn at e0 e2 e4 ⊢
  have ed : (inv6parts gx nn.c0 nn.c2 nn.c4).2.2.2 = n3 X nn.c0 nn.c2 nn.c4 := by
    simp only [inv6parts, ref_add, ref_sub, ref_mul, hxi, n3, t0, t1, t2] <;> ring_eq
  rw [ed]
  apply norm2_ne hp h3 hne
  apply n3_ne X hp h3 hne hX hc hcube
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := f
  intro ⟨z0, z2, z4⟩
  apply nn_ne X hp h3 hne hX hc hcube hsq c0 c1 c2 c3 c4 c5 hf
  simp only at e0 e2 e4
  refine ⟨?_, ?_, ?_⟩
  · rw [← z0, e0]; ring_eq
  · rw [← z2, e2]; ring_eq
  · rw [← z4, e4]; ring_eq

end Inv

end Hyperdrive.PrecompileProof.F12Norm
