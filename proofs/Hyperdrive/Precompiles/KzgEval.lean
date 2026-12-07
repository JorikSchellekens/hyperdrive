import Hyperdrive.Precompiles.G1Smul
import Hyperdrive.Precompiles.MillerFinal

/-!
# KZG point evaluation (0x0a): the pairing check end to end

After its input checks (Guards.lean `Kzg.kzg_pre_eq`, `compressed_eq`;
the points C and W pass `g1_member`, so r C = r W = O by
`G1Bls.inG1_iff` / `inG1R_iff`), `kzg` (runtime/rt/bls.cairo) computes

  pmy = g1_add(C, g1_neg(g1_smul(G1, y)))
  xmz = g2_add([tau]G2, g2_neg(g2_smul(G2, z)))

and accepts when the pairs (-G2, pmy) and (xmz, W) whose points are not
infinity pass `final_exp(miller(pairs)) == 1` (or none is left).

- `g1Gen_eq`, `gG2_r`, `gTau_r`: the constants `g1_gen()`, `g2_gen()`
  and `tau_g2()` (transcribed from their u384 limbs) are the bls12-381
  generators and a point of G2; r G2 = O and r [tau]G2 = O are computed
  by the kernel in Jacobian coordinates (`EcCount.smulJ`).
- `pmy_eq`, `xmz_eq`: pmy is C - [y] G1 and xmz is [tau]G2 - [z] G2, by
  `G1Bls.g1Smul_eq`, `BlsG2.g2Smul_eq` and the group laws `g1_add`,
  `g2_add`, `g1_neg`, `g2_neg`.
- `accepts_iff`: when the Miller loop and the final exponentiation's
  inverse succeed on these pairs (`MillerFinal.bls_check`'s hypotheses),
  `kzg` accepts exactly when the pairs are all at infinity or the
  product of f_{|x|,Q}(P) over (C - [y] G1, -G2) and (W, [tau - z] G2),
  raised to (p^12 - 1)/r, is 1: EIP-4844's
  e(C - [y] G1, -G2) e(W, [tau - z] G2) = 1 with the reduced Tate/ate
  pairing written through its Miller functions.
-/

namespace Hyperdrive.PrecompileProof.KzgProof

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcGroup EcCount
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

/-! ## The constants, from their u384 limbs -/

/-- The value of a Cairo `u384 { limb0, limb1, limb2, limb3 }`. -/
def u384v (l0 l1 l2 l3 : Nat) : Nat := l0 + l1 * 2 ^ 96 + l2 * 2 ^ 192 + l3 * 2 ^ 288

/-- `g1_gen()`. -/
def g1Gen : G1 Fp :=
  ⟨cst (u384v 0xf97a1aeffb3af00adb22c6bb 0xa14e3a3f171bac586c55e83f 0x4fa9ac0fc3688c4f9774b905 0x17f1d3a73197d7942695638c),
   cst (u384v 0xa2888ae40caa232946c5e7e1 0xdb18cb2c04b3edd03cc744 0x741d8ae4fcf5e095d5d00af6 0x8b3f481e3aaa0f1a09e30ed)⟩

/-- `g2_gen()`. -/
def g2Gen : G2 Fp :=
  ⟨⟨cst (u384v 0xa805bbefd48056c8c121bdb8 0xb4510b647ae3d1770bac0326 0x2dc51051c6e47ad4fa403b02 0x24aa2b2f08f0a9126080527),
    cst (u384v 0x13945d57e5ac7d055d042b7e 0xb5da61bbdc7f5049334cf112 0x88274f65596bd0d09920b61a 0x13e02b6052719f607dacd3a0)⟩,
   ⟨cst (u384v 0x3baca289e193548608b82801 0x6d429a695160d12c923ac9cc 0xda2e351aadfd9baa8cbdd3a7 0xce5d527727d6e118cc9cdc6),
    cst (u384v 0x5cec1da1aaa9075ff05f79be 0x267492ab572e99ab3f370d27 0x2bc28b99cb3e287e85a763af 0x606c4a02ea734cc32acd2b0)⟩⟩

/-- `tau_g2()`: [tau]G2 of the Ethereum KZG ceremony. -/
def tauG2 : G2 Fp :=
  ⟨⟨cst (u384v 0x621000edc98edada20c1def2 0xa36851477ba4c60b087041de 0xb38608e23926c911cceceac9 0x185cbfee53492714734429b7),
    cst (u384v 0xcb452d2afaaab24f3499f72 0x1009a2ce615ac53d2914e587 0x230af38926187075cbfbefa8 0x15bfd7dd8cdeb128843bc287)⟩,
   ⟨cst (u384v 0x5941f383ee689bfbbb832a99 0xe82451a496a9c9794ce26d10 0x99d1fca2131569490e28de18 0x14353bdb96b626dd7d5ee85),
    cst (u384v 0x3d7ac9cd23048ef30d0a154f 0xda5ed1ba9bfa07899495346f 0xe0181b4bef79de09fc63671f 0x1666c54b0a32529503432fca)⟩⟩

/-- `g1_gen()` is the generator G1 of G1Order.lean (r G1 = O: `G1Bls.gG_r`). -/
theorem g1Gen_eq : g1Gen = ⟨G1Bls.gx, G1Bls.gy⟩ := by decide +kernel

theorem ofE_gG1 : G1Bls.ofE G1Bls.gG = some g1Gen := by rw [g1Gen_eq]; rfl

theorem g2Gen_on : OnC (0 : F2 Fp) BlsG2.bT (.P g2Gen.x g2Gen.y) := by
  show g2Gen.y * g2Gen.y = g2Gen.x * g2Gen.x * g2Gen.x + 0 * g2Gen.x + BlsG2.bT; decide +kernel

theorem tau_on : OnC (0 : F2 Fp) BlsG2.bT (.P tauG2.x tauG2.y) := by
  show tauG2.y * tauG2.y = tauG2.x * tauG2.x * tauG2.x + 0 * tauG2.x + BlsG2.bT; decide +kernel

/-- G2 as a point of the twist. -/
abbrev gG2 : BlsG2.G := mkP BlsG2.F2fld BlsG2.bT g2Gen.x g2Gen.y g2Gen_on

/-- [tau]G2 as a point of the twist. -/
abbrev gTau : BlsG2.G := mkP BlsG2.F2fld BlsG2.bT tauG2.x tauG2.y tau_on

/-- r G2 = O (kernel computation). -/
theorem gG2_r : G2SubBls.rB • gG2 = 0 :=
  nsmulJ_O BlsG2.F2fld BlsG2.bT BlsG2.ellT g2Gen_on 255 _ (by decide +kernel) (by decide +kernel)

/-- r [tau]G2 = O: the ceremony's point is in G2 (kernel computation). -/
theorem gTau_r : G2SubBls.rB • gTau = 0 :=
  nsmulJ_O BlsG2.F2fld BlsG2.bT BlsG2.ellT tau_on 255 _ (by decide +kernel) (by decide +kernel)

theorem ofE_gG2 : BlsG2.ofE gG2 = some g2Gen := rfl
theorem ofE_gTau : BlsG2.ofE gTau = some tauG2 := rfl

/-! ## `g1_neg` -/

/-- `g1_neg`, 1:1. -/
def g1Neg (p : Option (G1 Fp)) : Option (G1 Fp) :=
  match p with
  | some p => some ⟨p.x, (fp_neg p.y).out⟩
  | none => none

theorem g1Neg_eq (P : G1Bls.G) : g1Neg (G1Bls.ofE P) = G1Bls.ofE (-P) := by
  obtain ⟨p, hp⟩ := P
  show g1Neg (G1Bls.ofPt p) = G1Bls.ofPt (EcGroup.neg p)
  cases p with
  | O => rfl
  | P x y =>
    show some (⟨x, (fp_neg y).out⟩ : G1 Fp) = some ⟨x, -y⟩
    rw [BlsMapDriver.fp_neg_eq]

/-! ## `kzg` after its input checks, 1:1 -/

/-- `pmy = g1_add(c, g1_neg(g1_smul(Some(g1_gen()), y)))`. -/
def pmy (c : Option (G1 Fp)) (y : Nat) : Option (G1 Fp) := G1Bls.g1Add c (g1Neg (G1Bls.g1Smul (some g1Gen) y))

/-- `xmz = g2_add(Some(tau_g2()), g2_neg(g2_smul(Some(g2_gen()), z)))`. -/
def xmz (z : Nat) : Option (G2 Fp) := BlsG2.g2Add (some tauG2) (BlsG2.g2Neg (BlsG2.g2Smul (some g2Gen) z))

/-- `if let (Some(p), Some(q)) = (a, b) { pairs.append((q, miller_prep(p))) }`
(the Miller loop's input as `MillerBlsRef.cairoMillerOf` takes it). -/
def pairOf (a : Option (G1 Fp)) (b : Option (G2 Fp)) : List (G1 Fp × G2 Fp) :=
  match a, b with
  | some p, some q => [(p, q)]
  | _, _ => []

/-- The pairs: (pmy, -G2), then (w, xmz). -/
def ins (c w : Option (G1 Fp)) (z y : Nat) : List (G1 Fp × G2 Fp) :=
  pairOf (pmy c y) (BlsG2.g2Neg (some g2Gen)) ++ pairOf w (xmz z)

/-- `kzg` accepts (returns the EIP-4844 output) exactly when no pair is
left or `final_exp(miller(pairs)) == f12_one()`. -/
def accepts (c w : Option (G1 Fp)) (z y : Nat) : Prop :=
  ins c w z y = [] ∨ BlsFinal.finalExp (MillerBlsRef.cairoMillerOf (ins c w z y)).out = Tower.F12.one

/-! ## The points -/

/-- pmy is C - [y] G1. -/
theorem pmy_eq (C : G1Bls.G) (y : Nat) : pmy (G1Bls.ofE C) y = G1Bls.ofE (C + -(y • G1Bls.gG)) := by
  unfold pmy
  rw [← ofE_gG1, G1Bls.g1Smul_eq _ G1Bls.gG_r, g1Neg_eq, G1Bls.g1Add_eq]

/-- xmz is [tau]G2 - [z] G2. -/
theorem xmz_eq (z : Nat) : xmz z = BlsG2.ofE (gTau + -(z • gG2)) := by
  unfold xmz
  rw [← ofE_gG2, BlsG2.g2Smul_eq _ gG2_r, BlsG2.g2Neg_eq, ← ofE_gTau, BlsG2.g2Add_eq]

/-- The pairs are those of EIP-4844's equation without the points at
infinity: (C - [y] G1, -G2) and (W, [tau - z] G2). -/
theorem ins_eq (C W : G1Bls.G) (z y : Nat) :
    ins (G1Bls.ofE C) (G1Bls.ofE W) z y =
      pairOf (G1Bls.ofE (C + -(y • G1Bls.gG))) (BlsG2.ofE (-gG2)) ++
        pairOf (G1Bls.ofE W) (BlsG2.ofE (gTau + -(z • gG2))) := by
  unfold ins
  rw [pmy_eq, xmz_eq, ← ofE_gG2, BlsG2.g2Neg_eq]

/-- KZG point evaluation: when the Miller loop and the final
exponentiation's inverse succeed (`MillerFinal.bls_check`), `kzg`
accepts exactly when no pair is left or the product of the textbook
Miller values f_{|x|,Q}(P) over (C - [y] G1, -G2) and
(W, [tau]G2 - [z] G2), raised to (p^12 - 1)/r, is 1. -/
theorem accepts_iff (C W : G1Bls.G) (z y : Nat)
    (hm : (MillerBlsRef.cairoMillerOf (ins (G1Bls.ofE C) (G1Bls.ofE W) z y)).ok)
    (he : (easy (MillerBlsRef.cairoMillerOf (ins (G1Bls.ofE C) (G1Bls.ofE W) z y)).out).ok) :
    accepts (G1Bls.ofE C) (G1Bls.ofE W) z y ↔
      ins (G1Bls.ofE C) (G1Bls.ofE W) z y = [] ∨
        MillerAlg.prodL ((pairOf (G1Bls.ofE (C + -(y • G1Bls.gG))) (BlsG2.ofE (-gG2)) ++
            pairOf (G1Bls.ofE W) (BlsG2.ofE (gTau + -(z • gG2)))).map
          (fun i => MillerBlsRef.refMiller (MillerFp12.emb12 blsP BlsTower.X) i.1 i.2)) ^ MillerFp12.blsN = 1 := by
  unfold accepts
  rw [← ins_eq, ← MillerFinal.bls_check _ hm he]
  exact Iff.rfl

/-! ## Decompression: `read_compressed` after its header checks

`Guards.Kzg.compressed_eq` proves the header (flags, infinity, x < p).
For a finite point `read_compressed` computes `(y, check) =
fp_sqrt(g1_rhs(x))`, rejects when check != 0, and keeps y or takes
`fp_neg(y)` so that "y > (p - 1)/2" (compared on `from_u384(y)`'s two
words against HALF_HI, HALF_LO) equals the sign flag. -/

/-- `HALF_HI * 2^256 + HALF_LO` is (p - 1)/2. -/
theorem half_eq : 0xd0088f51cbff34d258dd3db21a5d66b * 2 ^ 256 +
    0xb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555 = (blsP - 1) / 2 := by decide +kernel

/-- Cairo: `let (yh, yl) = from_u384(y); yh > HALF_HI || (yh == HALF_HI && yl > HALF_LO)`. -/
def Rt.big (x : BlsMapDriver.Limbs) : Bool :=
  (Guards.Bls.Rt.fromU384 x).1 > 0xd0088f51cbff34d258dd3db21a5d66b ||
    ((Guards.Bls.Rt.fromU384 x).1 == 0xd0088f51cbff34d258dd3db21a5d66b &&
      (Guards.Bls.Rt.fromU384 x).2 > 0xb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555)

/-- On reduced limbs (`BlsMapDriver.Rep`: every circuit output, by the
corelib guarantee of Circuit.lean) the comparison is y > (p - 1)/2. -/
theorem big_rep {x : BlsMapDriver.Limbs} {v : Fp} (h : BlsMapDriver.Rep x v) :
    Rt.big x = decide (v.val > (blsP - 1) / 2) := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨ha, hb, hc, hd, hv⟩ := h
  have h1 : (Guards.Bls.Rt.fromU384 (a, b, c, d)).1 = c / 2 ^ 64 + d * 2 ^ 32 := rfl
  have h2 : (Guards.Bls.Rt.fromU384 (a, b, c, d)).2 = a + b * 2 ^ 96 + c % 2 ^ 64 * 2 ^ 96 * 2 ^ 96 := rfl
  unfold Rt.big
  generalize (Guards.Bls.Rt.fromU384 (a, b, c, d)).1 = hi at h1 ⊢
  generalize (Guards.Bls.Rt.fromU384 (a, b, c, d)).2 = lo at h2 ⊢
  simp only [Guards.Bls.limbsVal] at hv
  dsimp only at ha hb hc hd
  rw [← half_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-- What `decompress` does with fp_sqrt's (root, check) pair r. -/
def decompressOf (x : Fp) (largest : Bool) (r : Fp × Fp) : Option (G1 Fp) :=
  if r.2 ≠ 0 then none
  else some ⟨x, if decide (r.1.val > (blsP - 1) / 2) = largest then r.1 else (fp_neg r.1).out⟩

/-- `read_compressed` for a finite point with x < p and sign flag
`largest`, 1:1 (big on the canonical value: `big_rep`). -/
def decompress (x : Fp) (largest : Bool) : Option (G1 Fp) :=
  decompressOf x largest (fp_sqrt (g1_rhs x).out).out

theorem decompress_eq (x : Fp) (largest : Bool) :
    decompress x largest = decompressOf x largest (fp_sqrt (x * x * x + 4)).out := by
  show decompressOf x largest (fp_sqrt (g1_rhs x).out).out = _
  rw [BlsMapRef.g1_rhs_ref, show (cst 4 : Fp) = 4 from rfl]

/-- No point is returned exactly when x^3 + 4 is not a square: no point
of the curve has this x. -/
theorem decompress_none (x : Fp) (largest : Bool) :
    decompress x largest = none ↔ ¬ ∃ y : Fp, y * y = x * x * x + 4 := by
  rw [decompress_eq, ← BlsMap.fp_sqrt_iff]
  generalize (fp_sqrt (x * x * x + 4)).out = r
  unfold decompressOf
  by_cases h : r.2 = 0
  · rw [ite_eq_right (fun c => c h)]
    exact ⟨fun e => (by cases e), fun e => absurd h e⟩
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- A returned point is (x, y) on y^2 = x^3 + 4 whose y is above (p - 1)/2
exactly when the sign flag is set (y = 0 has no sign; ZCash's
"lexicographically largest" y, as EIP-4844's KZG library reads it). -/
theorem decompress_some (x : Fp) (largest : Bool) (q : G1 Fp) (h : decompress x largest = some q) :
    q.x = x ∧ q.y * q.y = x * x * x + 4 ∧ (q.y ≠ 0 → decide (q.y.val > (blsP - 1) / 2) = largest) := by
  rw [decompress_eq] at h
  have hroot := BlsMap.fp_sqrt_root (x * x * x + 4)
  generalize (fp_sqrt (x * x * x + 4)).out = r at h hroot
  unfold decompressOf at h
  by_cases hc : r.2 = 0
  · rw [ite_eq_right (fun c => c hc)] at h
    have e := Option.some.inj h
    subst e
    have hr := hroot hc
    generalize r.1 = r1 at hr ⊢
    by_cases hb : decide (r1.val > (blsP - 1) / 2) = largest
    · rw [ite_eq_left hb]
      exact ⟨rfl, hr, fun _ => hb⟩
    · rw [ite_eq_right hb, BlsMapDriver.fp_neg_eq]
      refine ⟨rfl, by dsimp only; rw [← hr]; ring_eq, fun hn => ?_⟩
      dsimp only at hn ⊢
      have r0 : r1.val ≠ 0 := by
        intro e; apply hn; rw [show r1 = 0 from Fin.ext e]; decide +kernel
      have hl := r1.isLt
      have hp : blsP % 2 = 1 := by decide +kernel
      rw [Fin.coe_neg, Nat.mod_eq_of_lt (by omega)]
      revert hb
      cases largest <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> intro hb <;> omega
  · rw [ite_eq_left hc] at h; cases h

end

end Hyperdrive.PrecompileProof.KzgProof
