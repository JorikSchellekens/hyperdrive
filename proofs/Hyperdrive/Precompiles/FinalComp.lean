import Hyperdrive.Precompiles.MillerCore
import Hyperdrive.Precompiles.BlsMapField
import Hyperdrive.Precompiles.BnFinal
import Hyperdrive.Precompiles.BlsFinal

/-!
# Computable final exponentiations (for the differential test)

The circuits with an inverse gate (`easy`, and bls12-381's `kdec`) use the
noncomputable `inv`, so `BnFinal.finalExp`, `BlsFinal.cycPow` and what
calls them cannot run. Their twins here compute the inverse as
a^(p - 2) (`invC`) and are proved equal to the transcriptions:

- `invC_eq`: for p prime and a != 0, `inv a = invC a` (Fermat).
- `easyW`, `kdecW`: `Ref.easy` and `F12Ring.kdec` with the inverse as a
  parameter (`easy_eqW`, `kdec_eqW`: definitional).
- `BnFinal.compFinal f`: none when `easy`'s inverse gate meets zero, else
  `hard` (the transcription itself, already computable) after `easyC`.
  `comp_sound`: `compFinal f = some r` gives `(easy f).ok` and
  `finalExp f = r`.
- `BlsFinal.cycPowC`, `expXC`, `hardC`: `cycPow`, `expX`, `hard` with the
  decompression computed; `cycPowC_eq`, `expXC_eq`, `hardC_eq` are
  equalities. `comp_sound` as for bn254.

FinalDiff.lean runs these against the Cairo runtime
(crates/hd-cairo/tests/final_diff.rs).
-/

namespace Hyperdrive.PrecompileProof.FinalComp

open Hyperdrive.PrecompileProof Circuit Ref Miller

variable {n : Nat} [NeZero n]

theorem powF_eq_fpow (a : Fin n) : ∀ (k e : Nat), powF a k e = Fermat.fpow a k e
  | 0, _ => rfl
  | k + 1, e => by simp only [powF, Fermat.fpow, powF_eq_fpow a k (e / 2)]

/-- For n prime, `invC` is the inverse of a nonzero a. -/
theorem invC_eq (hp : Prime.IsPrime n) (hn : n - 2 < 2 ^ 512) (a : Fin n) (ha : a ≠ 0) : inv a = invC a := by
  have h2 := hp.two_le
  have hc : invC a = a ^ (n - 2) := by
    unfold invC; rw [powF_eq_fpow, Fermat.fpow_eq _ _ _ hn]
  rw [hc]
  apply inv_eq_of_mul
  rw [Lean.Grind.CommSemiring.mul_comm, ← Lean.Grind.Semiring.pow_succ,
    show n - 2 + 1 = n - 1 by omega]
  exact Fermat.fermat hp a ha

/-- `Ref.inv12` with the inverse of its gate's argument as a parameter. -/
def inv12W (xi : Xi n) (i : Fin n) (f : F12 (Fin n)) : F12 (Fin n) :=
  let cj := conj12 f
  let nn := mul12 xi f cj
  let (t0, t1, t2, d) := inv6parts xi nn.c0 nn.c2 nn.c4
  let di := inv2W i d
  mul12s xi (toL cj) [some (mul t0 di), none, some (mul t1 di), none, some (mul t2 di), none]

/-- `Ref.easy` with the inverse as a parameter. -/
def easyW (xi : Xi n) (gamma : List (Nat × Nat)) (i : Fin n) (f : F12 (Fin n)) : F12 (Fin n) :=
  let g := mul12 xi (conj12 f) (inv12W xi i f)
  mul12 xi (frob12 gamma (frob12 gamma g)) g

/-- `inv12Arg`, computable. -/
def inv12ArgC (xi : Xi n) (f : F12 (Fin n)) : Fin n :=
  let nn := mul12 xi f (conj12 f)
  norm2 (inv6parts xi nn.c0 nn.c2 nn.c4).2.2.2

theorem inv12ArgC_eq (xi : Xi n) (f : F12 (Fin n)) : inv12ArgC xi f = F12Ring.inv12Arg xi f := rfl

theorem easy_eqW (xi : Xi n) (gamma : List (Nat × Nat)) (f : F12 (Fin n)) :
    Ref.easy xi gamma f = easyW xi gamma (inv (inv12ArgC xi f)) f := rfl

/-- `F12Ring.kdec` with the inverse as a parameter. -/
def kdecW (gx : Xi n) (i : Fin n) (g : K4 (Fin n)) : F12 (Fin n) :=
  let dbl := fun x : F2 (Fin n) => add x x
  let t0 := sq g.g1
  let num := add (mulxi gx (sq g.g5)) (add (dbl (sub t0 g.g2)) t0)
  let g4 := mul num (inv2W i (dbl (dbl g.g3)))
  let t1 := mul g.g2 g.g1
  let t2 := sub (dbl (sub (sq g4) t1)) t1
  let g0 := mulxi gx (add t2 (mul g.g3 g.g5))
  let g0 : F2 (Fin n) := ⟨g0.a + cst 1, g0.b⟩
  ⟨g0, g.g3, g.g1, g4, g.g2, g.g5⟩

theorem kdec_eqW (gx : Xi n) (g : K4 (Fin n)) :
    F12Ring.kdec gx g = kdecW gx (inv (F12Ring.kdecArg g)) g := rfl

end Hyperdrive.PrecompileProof.FinalComp

/-! ## bn254 -/

namespace Hyperdrive.PrecompileProof.BnFinal

open Hyperdrive.PrecompileProof Circuit Circuits.Bn254 BnRef FinalComp

/-- `easy`, computable: none exactly when its inverse gate meets zero. -/
def easyC (f : F12 Fp) : Option (F12 Fp) :=
  let a := inv12ArgC xi f
  if a = 0 then none else some (easyW xi gamma (Miller.invC a) f)

theorem easyC_sound (f g : F12 Fp) (h : easyC f = some g) : (easy f).ok ∧ (easy f).out = g := by
  simp only [easyC] at h
  split at h
  · cases h
  · rename_i ha
    injection h with h
    subst h
    refine ⟨by rw [easy_ok, ← inv12ArgC_eq]; exact ha, ?_⟩
    rw [easy_ref, easy_eqW, invC_eq (n := bnP) bnP_prime (by decide +kernel) _ ha]

/-- `final_exp`, computable: `hard` (the transcription) after `easyC`. -/
def compFinal (f : F12 Fp) : Option (F12 Fp) := (easyC f).map hard

/-- A computable run that returns `some r` certifies the Cairo `final_exp`:
`easy`'s inverse gate is nonzero and the result is r. -/
theorem comp_sound (f r : F12 Fp) (h : compFinal f = some r) : (easy f).ok ∧ finalExp f = r := by
  simp only [compFinal, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨hok, hout⟩ := easyC_sound f g hg
  exact ⟨hok, by rw [finalExp, hout]⟩

end Hyperdrive.PrecompileProof.BnFinal

/-! ## bls12-381 -/

namespace Hyperdrive.PrecompileProof.BlsFinal

open Hyperdrive.PrecompileProof Circuit Circuits.Bls BlsRef FinalComp

/-- `cyc_pow`, computable. -/
def cycPowC (r : F12 Fp) (k : Nat) : F12 Fp :=
  if k = 1 then (cyc1 r).out else
  let g := kloop4 k ⟨r.c2, r.c4, r.c1, r.c5⟩
  let a := F12Ring.kdecArg g
  if a = 0 then loop1 k r else kdecW xi (Miller.invC a) g

theorem cycPowC_eq (r : F12 Fp) (k : Nat) : cycPowC r k = cycPow r k := by
  unfold cycPowC cycPow
  split
  · rfl
  · dsimp only
    generalize kloop4 k ⟨r.c2, r.c4, r.c1, r.c5⟩ = g
    by_cases ha : F12Ring.kdecArg g = 0
    · have hok : ¬ (kdec g).ok := by rw [kdec_ok]; exact fun h => h ha
      simp only [ha, hok, ↓reduceIte]
    · have hok : (kdec g).ok := by rw [kdec_ok]; exact ha
      simp only [ha, hok, ↓reduceIte]
      rw [kdec_ref, kdec_eqW, invC_eq (n := blsP) blsP_prime (by decide +kernel) _ ha]

/-- `exp_x`, computable. -/
def expXC (f : F12 Fp) : F12 Fp :=
  let r := xsegs.foldl (fun r s => let r := cycPowC r s.1; if s.2 then (mul12 r f).out else r) f
  (Circuits.Bls.conj12 r).out

theorem expXC_eq (f : F12 Fp) : expXC f = expX f := by
  have : cycPowC = cycPow := funext fun r => funext fun k => cycPowC_eq r k
  unfold expXC expX; rw [this]

/-- The hard part, computable. -/
def hardC (f : F12 Fp) : F12 Fp :=
  let fx := expXC f
  let t3 := (mul12 (mul12 (expXC fx) (cyc1 (Circuits.Bls.conj12 fx).out).out).out f).out
  let t2 := expXC t3
  let t1 := (mul12 (expXC t2) (Circuits.Bls.conj12 t3).out).out
  let t0 := (mul12 (expXC t1) (mul12 (cyc1 f).out f).out).out
  (mul12 (mul12 t0 (frob12 t1).out).out
    (mul12 (frob12 (frob12 t2).out).out (frob12 (frob12 (frob12 t3).out).out).out).out).out

theorem hardC_eq (f : F12 Fp) : hardC f = hard f := by
  have : expXC = expX := funext expXC_eq
  unfold hardC hard; rw [this]

/-- `easy`, computable: none exactly when its inverse gate meets zero. -/
def easyC (f : F12 Fp) : Option (F12 Fp) :=
  let a := inv12ArgC xi f
  if a = 0 then none else some (easyW xi gamma (Miller.invC a) f)

theorem easyC_sound (f g : F12 Fp) (h : easyC f = some g) : (easy f).ok ∧ (easy f).out = g := by
  simp only [easyC] at h
  split at h
  · cases h
  · rename_i ha
    injection h with h
    subst h
    refine ⟨by rw [easy_ok, ← inv12ArgC_eq]; exact ha, ?_⟩
    rw [easy_ref, easy_eqW, invC_eq (n := blsP) blsP_prime (by decide +kernel) _ ha]

/-- `final_exp`, computable. -/
def compFinal (f : F12 Fp) : Option (F12 Fp) := (easyC f).map hardC

/-- A computable run that returns `some r` certifies the Cairo `final_exp`:
`easy`'s inverse gate is nonzero and the result is r. -/
theorem comp_sound (f r : F12 Fp) (h : compFinal f = some r) : (easy f).ok ∧ finalExp f = r := by
  simp only [compFinal, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨hok, hout⟩ := easyC_sound f g hg
  exact ⟨hok, by rw [finalExp, hout, hardC_eq]⟩

end Hyperdrive.PrecompileProof.BlsFinal
