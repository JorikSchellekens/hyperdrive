import Hyperdrive.Precompiles.MillerBnRef
import Hyperdrive.Precompiles.MillerBlsRef
import Hyperdrive.Precompiles.FinalFrob

/-!
# The Miller loop theorems in Fp12

MillerBnRef.lean and MillerBlsRef.lean state the Miller loop theorems for
any embedding of Fp2 in a commutative ring (`MillerTwist.Emb`). Here the
ring is Fp12 itself, `F12Ring.R12 p xi` = Fp2[w]/(w^6 - xi): `emb12` (Fp2
as the constants, w = `FinalFrob.W`, an F12 value read as its element).

- `bn_frobHyp`: for bn254 the p-power map g -> g^p satisfies
  MillerBnRef's `FrobHyp` (from `FinalFrob.FrobData.pow_p`: Frobenius is
  the p-power map), given the curve's Frobenius data `D` with the
  circuits' constants (`BnFinal.frobData` is one, Γ = `BnTower.Γ`).
- `bn_miller`: the Cairo bn254 `miller` value times prod y_P^(E + 2) is
  the product of Aranha et al.'s Algorithm 1 values in Fp12, with pi(Q)
  computed as Q^p coordinatewise.
- `bls_miller`: the Cairo bls12-381 `miller` value times prod y_P^E is
  the product of f_{|x|,Q}(P) w^(3E) in Fp12.
-/

namespace Hyperdrive.PrecompileProof.MillerFp12

open Hyperdrive.PrecompileProof
open Lean.Grind Circuit Tower Field MillerAlg MillerTwist F12Ring FinalFrob

set_option linter.unusedSectionVars false

section Emb12

variable {p : Nat} [NeZero p] {xi : F2 (Fin p)}

theorem emb_neg (a : F2 (Fin p)) : (emb (-a) : R12 p xi) = -emb a := by
  apply F12Ring.ext <;> simp only [neg_c, emb_c] <;> ring_eq

/-- Fp2 inside Fp12 = Fp2[w]/(w^6 - xi). -/
def emb12 (p : Nat) [NeZero p] (xi : F2 (Fin p)) : Emb p xi (R12 p xi) where
  emb := emb
  emb_add := FinalFrob.emb_add
  emb_mul := FinalFrob.emb_mul
  emb_neg := emb_neg
  emb_one := FinalFrob.emb_one
  w := W
  w6 := W6
  toK := mk p xi
  toK_mul := fun _ _ => rfl
  toK_eq := fun f => by rw [decomp f, Semiring.pow_one]

theorem emb12_w : (emb12 p xi).w = W := rfl
theorem emb12_emb (a : F2 (Fin p)) : (emb12 p xi).emb a = emb a := rfl
theorem emb12_toK (f : F12 (Fin p)) : (emb12 p xi).toK f = mk p xi f := rfl

theorem conj_zero : F2.conj (0 : F2 (Fin p)) = 0 := by
  apply F2.ext <;> simp [F2.conj] <;> ring_eq

/-- emb v w^k as an F12 value with one nonzero coefficient. -/
theorem emb_W2 (v : F2 (Fin p)) : (emb v : R12 p xi) * (W : R12 p xi) ^ 2 = mk p xi ⟨0, 0, v, 0, 0, 0⟩ := by
  rw [W2]; apply F12Ring.ext <;> simp only [mul_c, emb_c, c_mk, mulC] <;> ring_eq
theorem emb_W3 (v : F2 (Fin p)) : (emb v : R12 p xi) * (W : R12 p xi) ^ 3 = mk p xi ⟨0, 0, 0, v, 0, 0⟩ := by
  rw [W3]; apply F12Ring.ext <;> simp only [mul_c, emb_c, c_mk, mulC] <;> ring_eq

end Emb12

/-! ## The factors die in the final exponentiation -/

section Kill

variable {p : Nat} [NeZero p] {xi : F2 (Fin p)}

/-- Fermat in Fp12: a nonzero a of Fp has a^(p - 1) = 1. -/
theorem fermat_unit (hp : Prime.IsPrime p) (a : Fin p) (ha : a ≠ 0) :
    (emb (F2.ofF a) : R12 p xi) ^ (p - 1) = 1 := by
  have h1 : (emb (F2.ofF a) : R12 p xi) ^ p = emb (F2.ofF a) := by
    rw [← emb_pow, ← ofF_pow, fermat hp a]
  have hu : (emb (F2.ofF a) : R12 p xi) * emb (F2.ofF (inv a)) = 1 := by
    rw [← FinalFrob.emb_mul, ← Field.ofF_mul, mul_inv hp a ha]
    rfl
  have e : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.le_trans (by decide) hp.two_le)
  have h2 : (emb (F2.ofF a) : R12 p xi) ^ (p - 1) * emb (F2.ofF a) = emb (F2.ofF a) := by
    rw [← Semiring.pow_succ, e, h1]
  generalize (emb (F2.ofF a) : R12 p xi) ^ (p - 1) = A at h2 ⊢
  generalize (emb (F2.ofF a) : R12 p xi) = B at h2 hu
  lin_comb (emb (F2.ofF (inv a))) * h2, (1 - A) * hu

/-- If X^m = 1 and m divides N then (X^E)^N = 1. -/
theorem kill {α : Type} [CommRing α] (X : α) (m E N : Nat) (hX : X ^ m = 1) (hN : N % m = 0) :
    (X ^ E) ^ N = 1 := by
  have e : N = m * (N / m) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hN)).symm
  rw [← pow_mul', Nat.mul_comm, pow_mul', e, pow_mul', hX, Semiring.one_pow, Semiring.one_pow]

/-- If out Y = R and Y^N = 1 then out^N = R^N. -/
theorem final_eq {α : Type} [CommRing α] (o Y R : α) (N : Nat) (h : o * Y = R) (hY : Y ^ N = 1) :
    o ^ N = R ^ N := by
  rw [← h, mul_pow', hY]
  ring_eq

theorem prodL_kill {α β : Type} [CommRing α] (g : β → α) (N : Nat) (l : List β) (h : ∀ b ∈ l, g b ^ N = 1) :
    prodL (l.map g) ^ N = 1 := by
  rw [← prodL_pow]
  have e : l.map (fun b => g b ^ N) = l.map (fun _ => (1 : α)) := List.map_congr_left h
  rw [e, prodL_one]

end Kill

/-! ## bn254 -/

section Bn

open BnTower Circuits.Bn254

/-- The p-power map satisfies `FrobHyp`. -/
theorem bn_frobHyp (D : FrobData bnP X) (hΓ : D.Γ = BnTower.Γ) :
    MillerBnRef.FrobHyp (emb12 bnP X) (fun g => g ^ bnP) := by
  intro v
  simp only [emb12_w, emb12_emb]
  rw [emb_W2, emb_W3, D.pow_p, D.pow_p, emb_W2, emb_W3, hΓ]
  constructor
  · apply F12Ring.ext <;> simp only [c_mk, F12.frob, F2.mul_eq, conj_zero] <;> ring_eq
  · apply F12Ring.ext <;> simp only [c_mk, F12.frob, F2.mul_eq, conj_zero] <;> ring_eq

/-- The bn254 Miller loop in Fp12: if the Cairo `miller` succeeds on the
pairs `pairing` builds from (x_P, y_P, Q), its value times
prod y_P^(E + 2) is the product of Aranha et al.'s Algorithm 1 values,
pi being the p-power map. -/
theorem bn_miller (D : FrobData bnP X) (hΓ : D.Γ = BnTower.Γ) (ins : List (Fp × Fp × G2 Fp))
    (h : (MillerBnRef.cairoMillerOf ins).ok) :
    mk bnP X (MillerBnRef.cairoMillerOf ins).out *
        prodL (ins.map (fun i => (emb (F2.ofF i.2.1) : R12 bnP X) ^ (lineExp MillerBnRef.ateDigits + 2))) =
      prodL (ins.map (fun i => MillerBnRef.refMiller (emb12 bnP X) (fun g => g ^ bnP) i.1 i.2.1 i.2.2)) :=
  MillerBnRef.miller_eq_ref (emb12 bnP X) _ (bn_frobHyp D hΓ) ins h

/-- The final exponent (p^12 - 1)/r. -/
abbrev bnN : Nat := (bnP ^ 12 - 1) / MillerBnRef.bnR

/-- After the final exponentiation the Cairo bn254 Miller value is the
product of the Algorithm 1 values: the factor prod y_P^-(E + 2) dies. -/
theorem bn_final (D : FrobData bnP X) (hΓ : D.Γ = BnTower.Γ) (ins : List (Fp × Fp × G2 Fp))
    (h : (MillerBnRef.cairoMillerOf ins).ok) :
    mk bnP X (MillerBnRef.cairoMillerOf ins).out ^ bnN =
      prodL (ins.map (fun i => MillerBnRef.refMiller (emb12 bnP X) (fun g => g ^ bnP) i.1 i.2.1 i.2.2)) ^ bnN := by
  have hy := (MillerBnRef.mapA_pairs ins).2 h.1
  refine final_eq _ _ _ _ (bn_miller D hΓ ins h) (prodL_kill _ _ _ (fun i hi => ?_))
  exact kill _ _ _ _ (fermat_unit bnP_prime i.2.1 (hy i hi)) MillerBnRef.fp_killed.2

end Bn

/-! ## bls12-381 -/

section Bls

open BlsTower Circuits.Bls

/-- The bls12-381 Miller loop in Fp12: if the Cairo `miller` succeeds on
the pairs `pairing` builds from (P, Q), its value times prod y_P^E is the
product of f_{|x|,Q}(P) w^(3E). -/
theorem bls_miller (ins : List (G1 Fp × G2 Fp)) (h : (MillerBlsRef.cairoMillerOf ins).ok) :
    mk blsP X (MillerBlsRef.cairoMillerOf ins).out *
        prodL (ins.map (fun i => (emb (F2.ofF i.1.y) : R12 blsP X) ^ lineExp MillerBlsRef.blsDigits)) =
      prodL (ins.map (fun i => MillerBlsRef.refMiller (emb12 blsP X) i.1 i.2 *
        ((W : R12 blsP X) ^ 3) ^ lineExp MillerBlsRef.blsDigits)) :=
  MillerBlsRef.miller_eq_ref (emb12 blsP X) ins h

/-- w^3 is a unit of Fp4: (w^3)^(p^4 - 1) = 1. -/
theorem w3_fp4 (D : FrobData blsP X) : ((W : R12 blsP X) ^ 3) ^ (blsP ^ 4 - 1) = 1 := by
  have z3 := D.z3
  have hp2 : (((W : R12 blsP X) ^ 3) ^ (blsP ^ 2 : Nat) : R12 blsP X) = -((W : R12 blsP X) ^ 3) := by
    rw [D.pow_p2, W3]
    apply F12Ring.ext <;> simp only [sig_c, neg_c, c_mk]
    · ring_eq
    · ring_eq
    · ring_eq
    · lin_comb (1 : F2 Fp) * z3
    · ring_eq
    · ring_eq
  have hp4 : ((W : R12 blsP X) ^ 3) ^ (blsP ^ 4) = (W : R12 blsP X) ^ 3 := by
    have e : blsP ^ 4 = blsP ^ 2 * blsP ^ 2 := by rw [← Nat.pow_add]
    rw [e, pow_mul', hp2, D.pow_p2, W3]
    apply F12Ring.ext <;> simp only [sig_c, neg_c, c_mk]
    · ring_eq
    · ring_eq
    · ring_eq
    · lin_comb (-1 : F2 Fp) * z3
    · ring_eq
    · ring_eq
  have hu : (W : R12 blsP X) ^ 3 * ((W : R12 blsP X) ^ 3 * emb MillerBlsRef.Xi) = 1 := by
    have h6 := W6 (p := blsP) (xi := X)
    have h2 := congrArg (fun a => (emb a : R12 blsP X)) MillerBlsRef.X_Xi
    simp only [FinalFrob.emb_mul, FinalFrob.emb_one] at h2
    lin_comb (emb MillerBlsRef.Xi : R12 blsP X) * h6, h2
  have e : blsP ^ 4 - 1 + 1 = blsP ^ 4 := Nat.sub_add_cancel (by decide)
  have h2 : ((W : R12 blsP X) ^ 3) ^ (blsP ^ 4 - 1) * (W : R12 blsP X) ^ 3 = (W : R12 blsP X) ^ 3 := by
    rw [← Semiring.pow_succ, e, hp4]
  generalize ((W : R12 blsP X) ^ 3) ^ (blsP ^ 4 - 1) = A at h2 ⊢
  generalize (W : R12 blsP X) ^ 3 = B at h2 hu
  lin_comb (B * emb MillerBlsRef.Xi) * h2, (1 - A) * hu

/-- The final exponent (p^12 - 1)/r. -/
abbrev blsN : Nat := (blsP ^ 12 - 1) / MillerBlsRef.blsR

theorem blsN_fp : blsN % (blsP - 1) = 0 := by decide

/-- After the final exponentiation the Cairo bls12-381 Miller value is the
product of the f_{|x|,Q}(P): the factor prod y_P^-E w^(3E) dies. -/
theorem bls_final (D : FrobData blsP X) (ins : List (G1 Fp × G2 Fp)) (h : (MillerBlsRef.cairoMillerOf ins).ok) :
    mk blsP X (MillerBlsRef.cairoMillerOf ins).out ^ blsN =
      prodL (ins.map (fun i => MillerBlsRef.refMiller (emb12 blsP X) i.1 i.2)) ^ blsN := by
  have hy := (MillerBlsRef.mapA_pairs ins).2 h.1
  have e := bls_miller ins h
  have e2 : prodL (ins.map (fun i => MillerBlsRef.refMiller (emb12 blsP X) i.1 i.2)) *
      prodL (ins.map (fun _ => ((W : R12 blsP X) ^ 3) ^ lineExp MillerBlsRef.blsDigits)) =
      prodL (ins.map (fun i => MillerBlsRef.refMiller (emb12 blsP X) i.1 i.2 *
        ((W : R12 blsP X) ^ 3) ^ lineExp MillerBlsRef.blsDigits)) := prodL_mul _ _ _
  rw [← e2] at e
  have hW : prodL (ins.map (fun _ => ((W : R12 blsP X) ^ 3) ^ lineExp MillerBlsRef.blsDigits)) ^ blsN = 1 :=
    prodL_kill _ _ _ (fun _ _ => kill _ _ _ _ (w3_fp4 D) MillerBlsRef.fp4_killed.2)
  have hY : prodL (ins.map (fun i => (emb (F2.ofF i.1.y) : R12 blsP X) ^ lineExp MillerBlsRef.blsDigits)) ^ blsN = 1 :=
    prodL_kill _ _ _ (fun i hi => kill _ _ _ _ (fermat_unit blsP_prime i.1.y (hy i hi)) blsN_fp)
  have f1 := final_eq _ _ _ _ e hY
  rw [f1, mul_pow', hW]
  ring_eq

end Bls

end Hyperdrive.PrecompileProof.MillerFp12
