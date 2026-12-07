import Hyperdrive.Precompiles.MillerAlg
import Hyperdrive.Precompiles.Field

/-!
# Untwisting: the circuits' twist steps are the textbook steps in Fp12

The Miller loop circuits work on the twist E'(Fp2) and multiply f by
sparse Fp12 lines; the reference (MillerAlg.lean) works on E(Fp12). The
bridge is an embedding of Fp2 into a commutative ring K (`Emb`: a ring map
`emb`, an element w with w^6 = xi, and `toK`, F12 values as
c0 + c1 w + ... + c5 w^5, multiplicative) and the untwisting map

  psi_s (x, y) = (x s^2, y s^3)

with s = w (D-type twist, bn254) or s = w^-1 (M-type, bls12-381).

`tan_bridge`, `chord_bridge`: if l is the twist tangent (chord) slope at T
(Tower.lean's `Tangent2`, `Chord2`) and the denominator is a unit of Fp2,
the textbook slope at psi(T) in K is l s, and the third point is psi of
the twist's (`third2`). The proofs are ideal-membership certificates
(`lin_comb`) with the hypotheses mapped into K.

The concrete K is Fp12 (F12Ring.lean); every theorem here is stated for an
arbitrary `Emb`.
-/

namespace Hyperdrive.PrecompileProof.MillerTwist

open Hyperdrive.PrecompileProof
open Lean.Grind MillerAlg Circuit Tower Field

set_option linter.unusedSectionVars false

/-- Fp2 inside a commutative ring K, with w^6 = xi and the F12 values as
polynomials in w. -/
structure Emb (n : Nat) [NeZero n] (xi : F2 (Fin n)) (K : Type) [CommRing K] where
  emb : F2 (Fin n) → K
  emb_add : ∀ a b, emb (a + b) = emb a + emb b
  emb_mul : ∀ a b, emb (a * b) = emb a * emb b
  emb_neg : ∀ a, emb (-a) = -emb a
  emb_one : emb 1 = 1
  w : K
  w6 : w ^ 6 = emb xi
  toK : F12 (Fin n) → K
  toK_mul : ∀ f g, toK (F12.mul xi f g) = toK f * toK g
  toK_eq : ∀ f : F12 (Fin n),
    toK f = emb f.c0 + emb f.c1 * w + emb f.c2 * w ^ 2 + emb f.c3 * w ^ 3 + emb f.c4 * w ^ 4 + emb f.c5 * w ^ 5

variable {n : Nat} [NeZero n] {xi : F2 (Fin n)} {K : Type} [CommRing K] (U : Emb n xi K)

theorem Emb.emb_zero : U.emb 0 = 0 := by
  have h : U.emb (0 + 0) = U.emb 0 + U.emb 0 := U.emb_add 0 0
  have e : (0 : F2 (Fin n)) + 0 = 0 := by ring_eq
  rw [e] at h
  lin_comb (-1 : K) * h

theorem Emb.emb_sub (a b : F2 (Fin n)) : U.emb (a - b) = U.emb a - U.emb b := by
  have e : a - b = a + -b := by ring_eq
  rw [e, U.emb_add, U.emb_neg]
  ring_eq

theorem Emb.emb_three : U.emb 3 = 3 := by
  have e : (3 : F2 (Fin n)) = 1 + 1 + 1 := by ring_eq
  rw [e, U.emb_add, U.emb_add, U.emb_one]
  ring_eq

/-- The base field in K. -/
def Emb.e (a : Fin n) : K := U.emb (F2.ofF a)

/-- The untwisting map (x, y) -> (x s^2, y s^3). -/
def psi (s : K) (t : G2 (Fin n)) : EPt K := ⟨U.emb t.x * s ^ 2, U.emb t.y * s ^ 3⟩

/-- Negation on the twist is negation on E. -/
theorem psi_neg (s : K) (t : G2 (Fin n)) : psi U s ⟨t.x, -t.y⟩ = eneg (psi U s t) := by
  unfold psi eneg
  dsimp only
  rw [U.emb_neg]
  congr 1
  ring_eq

/-- psi maps the twist's third point to E's, for any slope (a ring identity). -/
theorem third_bridge (s : K) (t : G2 (Fin n)) (x2 l : F2 (Fin n)) :
    third (psi U s t) (U.emb x2 * s ^ 2) (U.emb l * s) = psi U s (third2 t x2 l) := by
  unfold third third2 psi
  dsimp only
  simp only [F2.sub_eq, F2.mul_eq, U.emb_sub, U.emb_mul]
  congr 1
  · ring_eq
  · ring_eq

/-- The tangent step at psi(T): slope l s, and 2 psi(T) = psi(2 T). -/
theorem tan_bridge (s s' : K) (hs : s * s' = 1) (t : G2 (Fin n)) (l I : F2 (Fin n))
    (hl : Tangent2 t l) (hI : (t.y + t.y) * I = 1) :
    tanSlope (psi U s t) = U.emb l * s ∧
      third (psi U s t) (psi U s t).X (U.emb l * s) = psi U s (third2 t t.x l) := by
  refine ⟨?_, third_bridge U s t t.x l⟩
  unfold Tangent2 at hl
  rw [F2.mul_eq, F2.add_eq, F2.mul_eq, F2.mul_eq] at hl
  have hl' := congrArg U.emb hl
  rw [U.emb_mul, U.emb_add, U.emb_mul, U.emb_mul, show F2.ofF (3 : Fin n) = 3 from rfl, U.emb_three] at hl'
  have hI' := congrArg U.emb hI
  rw [U.emb_mul, U.emb_add, U.emb_one] at hI'
  generalize U.emb l = a at hl' ⊢
  generalize U.emb I = i at hI'
  have hk : kinv ((psi U s t).Y + (psi U s t).Y) = i * s' ^ 3 := by
    apply kinv_eq
    simp only [psi]
    generalize U.emb t.y = y at hI' ⊢
    lin_comb ((s * s') ^ 3) * hI', ((s * s') ^ 2 + s * s' + 1) * hs
  unfold tanSlope
  rw [hk]
  simp only [psi]
  generalize U.emb t.y = y at hI' hl' ⊢
  generalize U.emb t.x = x at hl' ⊢
  lin_comb (-(s ^ 4 * i * s' ^ 3)) * hl', (a * s * (s * s') ^ 3) * hI',
    (a * s * ((s * s') ^ 2 + s * s' + 1)) * hs

/-- The chord step at psi(T), psi(Q): slope l s, and psi(T) + psi(Q) =
psi(T + Q). -/
theorem chord_bridge (s s' : K) (hs : s * s' = 1) (t q : G2 (Fin n)) (l I : F2 (Fin n))
    (hl : Chord2 t q l) (hI : (q.x - t.x) * I = 1) :
    chordSlope (psi U s t) (psi U s q) = U.emb l * s ∧
      third (psi U s t) (psi U s q).X (U.emb l * s) = psi U s (third2 t q.x l) := by
  refine ⟨?_, third_bridge U s t q.x l⟩
  unfold Chord2 at hl
  rw [F2.mul_eq, F2.sub_eq, F2.sub_eq] at hl
  have hl' := congrArg U.emb hl
  rw [U.emb_mul, U.emb_sub, U.emb_sub] at hl'
  have hI' := congrArg U.emb hI
  rw [U.emb_mul, U.emb_sub, U.emb_one] at hI'
  generalize U.emb l = a at hl' ⊢
  generalize U.emb I = i at hI'
  have hk : kinv ((psi U s q).X - (psi U s t).X) = i * s' ^ 2 := by
    apply kinv_eq
    simp only [psi]
    generalize U.emb t.x = x1 at hI' ⊢
    generalize U.emb q.x = x2 at hI' ⊢
    lin_comb ((s * s') ^ 2) * hI', (s * s' + 1) * hs
  unfold chordSlope
  rw [hk]
  simp only [psi]
  generalize U.emb t.x = x1 at hI' hl' ⊢
  generalize U.emb q.x = x2 at hI' hl' ⊢
  generalize U.emb t.y = y1 at hl' ⊢
  generalize U.emb q.y = y2 at hl' ⊢
  lin_comb (-(s ^ 3 * i * s' ^ 2)) * hl', (a * s * (s * s') ^ 2) * hI', (a * s * (s * s' + 1)) * hs

end Hyperdrive.PrecompileProof.MillerTwist
