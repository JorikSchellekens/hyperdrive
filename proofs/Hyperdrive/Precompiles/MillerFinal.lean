import Hyperdrive.Precompiles.MillerFp12
import Hyperdrive.Precompiles.BnFinal
import Hyperdrive.Precompiles.BlsFinal

/-!
# The pairing check: Miller loop and final exponentiation together

`MillerFp12.bn_final` and `bls_final` take the Fp12 Frobenius data as a
parameter; BnFinal.lean and BlsFinal.lean construct it (constants checked
by the kernel). With both:

- `bn_check`: when the Cairo `miller` and the inverse in `easy` succeed,
  the Cairo `final_exp(miller(pairs))` is 1 exactly when the product of
  the textbook (Aranha et al. Algorithm 1) Miller values, raised to
  (p^12 - 1)/r, is 1: the EIP-197 pairing check.
- `bls_check`: the same for bls12-381 with f_{|x|,Q}(P) (EIP-2537, KZG).
-/

namespace Hyperdrive.PrecompileProof.MillerFinal

open Hyperdrive.PrecompileProof
open Lean.Grind Circuit Tower Field MillerAlg MillerTwist F12Ring FinalFrob

section Bn
open BnTower Circuits.Bn254

theorem bn_check (ins : List (Fp × Fp × G2 Fp)) (h : (MillerBnRef.cairoMillerOf ins).ok)
    (hok : (easy (MillerBnRef.cairoMillerOf ins).out).ok) :
    BnFinal.M (BnFinal.finalExp (MillerBnRef.cairoMillerOf ins).out) = 1 ↔
      prodL (ins.map (fun i => MillerBnRef.refMiller (MillerFp12.emb12 bnP X) (fun g => g ^ bnP) i.1 i.2.1 i.2.2))
        ^ MillerFp12.bnN = 1 := by
  rw [BnFinal.finalExp_one_iff _ hok, ← MillerFp12.bn_final BnFinal.frobData rfl ins h]
  rfl

end Bn

section Bls
open BlsTower Circuits.Bls

theorem bls_check (ins : List (G1 Fp × G2 Fp)) (h : (MillerBlsRef.cairoMillerOf ins).ok)
    (hok : (easy (MillerBlsRef.cairoMillerOf ins).out).ok) :
    BlsFinal.M (BlsFinal.finalExp (MillerBlsRef.cairoMillerOf ins).out) = 1 ↔
      prodL (ins.map (fun i => MillerBlsRef.refMiller (MillerFp12.emb12 blsP X) i.1 i.2)) ^ MillerFp12.blsN = 1 := by
  rw [BlsFinal.finalExp_one_iff _ hok, ← MillerFp12.bls_final BlsFinal.frobData ins h]
  rfl

end Bls

end Hyperdrive.PrecompileProof.MillerFinal
