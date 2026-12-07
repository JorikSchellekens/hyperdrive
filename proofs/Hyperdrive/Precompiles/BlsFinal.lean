import Hyperdrive.Precompiles.BlsTower
import Hyperdrive.Precompiles.FinalFrob

/-!
# The bls12-381 final exponentiation is f -> f^(3 (p^12 - 1)/r)

`cyc_pow`, `exp_x` and `final_exp` of runtime/rt/bls.cairo, transcribed
1:1 over the circuits (`cycPow`, `expX`, `finalExp`), and proved in the
ring `R12 blsP X` = Fp2[w]/(w^6 - (1 + u)) of F12Ring.lean:

- `frobData`: the Frobenius constants (kernel computations), so `frob12`
  is the p-power map and `conj12` the p^6-power map.
- `easy_eq`: when `easy`'s inverse gate has a nonzero argument (its
  `ok`), `easy f` = f^((p^6 - 1)(p^2 + 1)).
- `P_cycPow`: on the cyclotomic subgroup, `cycPow r k` = r^(2^k) on both
  paths: k compressed squarings (Karabina) and a decompression when its
  inverse gate's argument is nonzero, else k Granger-Scott squarings.
- `P_expX`: `expX g` = g^(|x| p^6) with |x| = 0xd201000000010000 (x < 0,
  and conj is the inverse on the cyclotomic subgroup).
- `finalExp_eq`: `finalExp f` = f^(3 (p^12 - 1)/r) when `easy f` is ok.
- `finalExp_one_iff`: `finalExp f` = 1 iff f^((p^12 - 1)/r) = 1
  (gcd(3, r) = 1: 3 a = 1 + 2 r).

The hard part's exponent is tracked step by step (`P h r e`: r is h^e)
and reduced mod p^4 - p^2 + 1 by a kernel computation.
-/

namespace Hyperdrive.PrecompileProof.BlsFinal

open Hyperdrive.PrecompileProof F12Ring FinalFrob
open Circuit Circuits.Bls BlsRef Tower Field

noncomputable section

set_option maxRecDepth 1000000

/-- The subgroup order. -/
def blsR : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- |x| for the BLS parameter x = -0xd201000000010000. -/
def blsX : Nat := 0xd201000000010000

/-- The ring Fp12 = Fp2[w]/(w^6 - (1 + u)). -/
abbrev G := R12 blsP BlsTower.X

/-- An `F12 Fp` value as a ring element. -/
def M (f : F12 Fp) : G := mk blsP BlsTower.X f

theorem hxi (x : F2 Fp) : Ref.mulxi xi x = BlsTower.X * x := by
  obtain ⟨a, b⟩ := x
  apply F2.ext <;> simp [Ref.mulxi, xi, BlsTower.X, Field.mul_def] <;> ring_eq

/-- z = conj(gamma_1) gamma_1, a primitive 6th root of unity. -/
def z : F2 Fp := F2.conj (BlsTower.Γ 1) * BlsTower.Γ 1

/-- The Frobenius data of bls12-381 (all kernel computations). -/
def frobData : FrobData blsP BlsTower.X where
  prime := blsP_prime
  mod4 := by decide
  mod6 := by decide
  Γ := BlsTower.Γ
  g1 := by rw [Nat.one_mul, BlsTower.gamma_eq.1, f2pow_eq _ _ _ (by decide +kernel)]
  g2 := by rw [BlsTower.gamma_eq.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g3 := by rw [BlsTower.gamma_eq.2.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g4 := by rw [BlsTower.gamma_eq.2.2.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g5 := by rw [BlsTower.gamma_eq.2.2.2.2, f2pow_eq _ _ _ (by decide +kernel)]
  z := z
  hz := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d3 := by decide +kernel
  d4 := by decide +kernel
  d5 := by decide +kernel

/-! ## The circuits as ring operations -/

theorem M_mulR (f g : F12 Fp) : M (Ref.mul12 xi f g) = M f * M g := mul12_eq BlsTower.X xi hxi f g

theorem M_mul (f g : F12 Fp) : M (mul12 f g).out = M f * M g := by
  rw [mul12_ref]; exact M_mulR f g

theorem M_conjR (f : F12 Fp) : M (Ref.conj12 f) = M f ^ (blsP ^ 6) := by
  rw [frobData.pow_p6]; exact conj12_eq BlsTower.X f

theorem M_conj (f : F12 Fp) : M (Circuits.Bls.conj12 f).out = M f ^ (blsP ^ 6) := by
  rw [conj12_ref]; exact M_conjR f

theorem M_frob (f : F12 Fp) : M (frob12 f).out = M f ^ blsP := by
  rw [BlsTower.frob12_eq]; exact (frobData.pow_p f).symm

theorem M_frobR (f : F12 Fp) : M (Ref.frob12 gamma f) = M f ^ blsP := by
  rw [← frob12_ref]; exact M_frob f

theorem M_cyc1 (f : F12 Fp) (hf : Cyc z (M f)) : M (cyc1 f).out = M f * M f := by
  rw [cyc1_ref]; exact cycSq_eq BlsTower.X xi hxi z frobData.hz f hf.frob2

theorem mul12_ok (f g : F12 Fp) : (mul12 f g).ok = True := by kernel_rfl
theorem cyc1_ok (f : F12 Fp) : (cyc1 f).ok = True := by kernel_rfl
theorem frob12_ok (f : F12 Fp) : (frob12 f).ok = True := by kernel_rfl
theorem conj12_ok (f : F12 Fp) : (Circuits.Bls.conj12 f).ok = True := by kernel_rfl
theorem ksq1_ok (g : K4 Fp) : (ksq1 g).ok = True := by kernel_rfl
theorem ksq4_ok (g : K4 Fp) : (ksq4 g).ok = True := by kernel_rfl
theorem ksq1_ref (g : K4 Fp) : (ksq1 g).out = ksq xi g := by kernel_rfl
theorem ksq4_ref (g : K4 Fp) : (ksq4 g).out = ksqN xi 4 g := by kernel_rfl
theorem kdec_ref (g : K4 Fp) : (kdec g).out = F12Ring.kdec xi g := by kernel_rfl
/-- `kdec` returns None exactly when its inverse gate's argument is zero. -/
theorem kdec_ok (g : K4 Fp) : (kdec g).ok = (kdecArg g ≠ 0) := by kernel_rfl
/-- `easy` panics exactly when its inverse gate's argument is zero. -/
theorem easy_ok (f : F12 Fp) : (easy f).ok = (inv12Arg xi f ≠ 0) := by kernel_rfl

/-! ## `easy` -/

/-- The easy part: f^((p^6 - 1)(p^2 + 1)) for invertible f. -/
theorem easy_eq (f : F12 Fp) (hok : (easy f).ok) :
    M (easy f).out = M f ^ ((blsP ^ 6 - 1) * (blsP ^ 2 + 1)) := by
  rw [easy_ok] at hok
  have hu : M (Ref.inv12 xi f) * M f = 1 := inv12_mul BlsTower.X xi hxi blsP_prime f hok
  have e1 : M f ^ (blsP ^ 6) = M f ^ (blsP ^ 6 - 1) * M f := by
    rw [← Lean.Grind.Semiring.pow_succ, Nat.sub_add_cancel (by decide +kernel : 1 ≤ blsP ^ 6)]
  have hg : M (Ref.mul12 xi (Ref.conj12 f) (Ref.inv12 xi f)) = M f ^ (blsP ^ 6 - 1) := by
    rw [M_mulR, M_conjR, e1, Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (M f), hu,
      Lean.Grind.Semiring.mul_one]
  rw [easy_ref]
  show M (Ref.mul12 xi (Ref.frob12 gamma (Ref.frob12 gamma (Ref.mul12 xi (Ref.conj12 f) (Ref.inv12 xi f))))
    (Ref.mul12 xi (Ref.conj12 f) (Ref.inv12 xi f))) = _
  rw [M_mulR, M_frobR, M_frobR, hg, ← pow_mul', ← pow_mul', ← Lean.Grind.Semiring.pow_add]
  exact congrArg _ (by rw [Nat.pow_two, Nat.mul_add, Nat.mul_one])

/-! ## Exponent tracking -/

/-- r is h^e. -/
def P (h : G) (r : F12 Fp) (e : Nat) : Prop := M r = h ^ e

section Track

variable {h : G}

theorem P_congr {r : F12 Fp} {e e' : Nat} (p : P h r e) (he : e = e') : P h r e' := he ▸ p

theorem P_mul {a b : F12 Fp} {e1 e2 : Nat} (pa : P h a e1) (pb : P h b e2) :
    P h (mul12 a b).out (e1 + e2) := by
  unfold P at *; rw [M_mul, pa, pb, Lean.Grind.Semiring.pow_add]

theorem P_conj {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (Circuits.Bls.conj12 a).out (e * blsP ^ 6) := by
  unfold P at *; rw [M_conj, pa, pow_mul']

theorem P_frob {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (frob12 a).out (e * blsP) := by
  unfold P at *; rw [M_frob, pa, pow_mul']

theorem P_cyc1 (hc : Cyc z h) {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (cyc1 a).out (e * 2) := by
  have hca : Cyc z (M a) := by rw [pa]; exact hc.pow frobData.hz e
  unfold P at *; rw [M_cyc1 a hca, pa, ← Lean.Grind.Semiring.pow_add]; congr 1; omega

end Track

/-! ## `cyc_pow`, transcribed -/

/-- `while j > 0 { r = cyc1(r); j -= 1; }`. -/
def loop1 : Nat → F12 Fp → F12 Fp
  | 0, r => r
  | k + 1, r => loop1 k (cyc1 r).out

/-- `while j > 0 { g = ksq1(g); j -= 1; }`. -/
def kloop1 : Nat → K4 Fp → K4 Fp
  | 0, g => g
  | k + 1, g => kloop1 k (ksq1 g).out

/-- `while j >= 4 { g = ksq4(g); j -= 4; }`, then `kloop1`. -/
def kloop4 (k : Nat) (g : K4 Fp) : K4 Fp :=
  if 4 ≤ k then kloop4 (k - 4) (ksq4 g).out else kloop1 k g
termination_by k
decreasing_by omega

open Classical in
/-- `cyc_pow`: r^(2^k). -/
def cycPow (r : F12 Fp) (k : Nat) : F12 Fp :=
  if k = 1 then (cyc1 r).out else
  let g := kloop4 k ⟨r.c2, r.c4, r.c1, r.c5⟩
  if (kdec g).ok then (kdec g).out else loop1 k r

theorem ksqN_add (g : K4 Fp) (b : Nat) : ∀ a, ksqN xi (a + b) g = ksqN xi a (ksqN xi b g)
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    rw [Nat.add_right_comm]
    show ksq xi (ksqN xi (a + b) g) = ksq xi (ksqN xi a (ksqN xi b g))
    rw [ksqN_add g b a]

theorem kloop1_eq : ∀ (k : Nat) (g : K4 Fp), kloop1 k g = ksqN xi k g
  | 0, _ => rfl
  | k + 1, g => by
    rw [kloop1, kloop1_eq k, ksq1_ref]
    exact (ksqN_add g 1 k).symm

theorem kloop4_eq (k : Nat) (g : K4 Fp) : kloop4 k g = ksqN xi k g := by
  induction k using Nat.strongRecOn generalizing g with
  | _ k ih =>
    unfold kloop4
    split
    · rw [ih (k - 4) (by omega), ksq4_ref, ← ksqN_add, Nat.sub_add_cancel (by omega)]
    · exact kloop1_eq k g

section CycPow

variable {h : G} (hc : Cyc z h)
include hc

theorem P_loop1 : ∀ (k : Nat) {r : F12 Fp} {e : Nat}, P h r e → P h (loop1 k r) (e * 2 ^ k)
  | 0, r, e, pr => P_congr pr (by rw [Nat.pow_zero, Nat.mul_one])
  | k + 1, r, e, pr => P_congr (P_loop1 k (P_cyc1 hc pr)) (by rw [Nat.pow_succ]; grind)

/-- `cyc_pow` is r^(2^k) on the cyclotomic subgroup, on either path. -/
theorem P_cycPow {r : F12 Fp} {e : Nat} (pr : P h r e) (k : Nat) : P h (cycPow r k) (e * 2 ^ k) := by
  unfold cycPow
  split
  · rename_i hk; subst hk; exact P_congr (P_cyc1 hc pr) (by rw [Nat.pow_one])
  · dsimp only
    split
    · rename_i hok
      have hcr : Cyc z (M r) := by rw [pr]; exact hc.pow frobData.hz e
      have hk := ksq_iter BlsTower.X xi hxi z frobData.hz (M r) hcr k
      have hg : kloop4 k ⟨r.c2, r.c4, r.c1, r.c5⟩ = compress (M r ^ 2 ^ k).c := by
        rw [kloop4_eq]; exact hk
      rw [hg] at hok ⊢
      rw [kdec_ok] at hok
      have hc2 : Cyc z (mk blsP BlsTower.X (M r ^ 2 ^ k).c) := hcr.pow frobData.hz _
      unfold P
      rw [kdec_ref, kdec_compress BlsTower.X xi hxi blsP_prime z frobData.hz _ hc2 hok]
      show M r ^ 2 ^ k = _
      rw [pr, ← pow_mul']
    · exact P_loop1 hc k pr

end CycPow

/-! ## `exp_x`, transcribed -/

/-- `xsegs`: (k, a): k squarings, then a product with f if a. -/
def xsegs : List (Nat × Bool) := [(1, true), (2, true), (3, true), (9, true), (32, true), (16, false)]

/-- `exp_x`. -/
def expX (f : F12 Fp) : F12 Fp :=
  let r := xsegs.foldl (fun r s => let r := cycPow r s.1; if s.2 then (mul12 r f).out else r) f
  (Circuits.Bls.conj12 r).out

/-- The exponent of the segments, starting from f^c. -/
def segExp (ss : List (Nat × Bool)) (c : Nat) : Nat :=
  ss.foldl (fun c s => c * 2 ^ s.1 + (if s.2 then 1 else 0)) c

section ExpX

variable {h : G} (hc : Cyc z h)
include hc

theorem P_fold (f : F12 Fp) (e : Nat) (pf : P h f e) :
    ∀ (ss : List (Nat × Bool)) (r : F12 Fp) (c : Nat), P h r (e * c) →
      P h (ss.foldl (fun r s => let r := cycPow r s.1; if s.2 then (mul12 r f).out else r) r) (e * segExp ss c)
  | [], r, c, pr => pr
  | s :: ss, r, c, pr => by
    have step := P_cycPow hc pr s.1
    apply P_fold f e pf ss _ (c * 2 ^ s.1 + (if s.2 then 1 else 0))
    dsimp only
    cases s.2
    · exact P_congr step (by simp [Nat.mul_assoc])
    · exact P_congr (P_mul step pf) (by simp [Nat.mul_add, Nat.mul_assoc])

omit hc in
theorem segExp_x : segExp xsegs 1 = blsX := by decide

/-- On the cyclotomic subgroup, `exp_x` is the (|x| p^6)-th power. -/
theorem P_expX {f : F12 Fp} {e : Nat} (pf : P h f e) : P h (expX f) (e * blsX * blsP ^ 6) := by
  rw [← segExp_x]
  exact P_conj (P_fold hc f e pf xsegs f 1 (P_congr pf (Nat.mul_one e).symm))

end ExpX

/-! ## `final_exp`, transcribed -/

/-- The hard part of `final_exp`, after `easy`. -/
def hard (f : F12 Fp) : F12 Fp :=
  let fx := expX f
  let t3 := (mul12 (mul12 (expX fx) (cyc1 (Circuits.Bls.conj12 fx).out).out).out f).out
  let t2 := expX t3
  let t1 := (mul12 (expX t2) (Circuits.Bls.conj12 t3).out).out
  let t0 := (mul12 (expX t1) (mul12 (cyc1 f).out f).out).out
  (mul12 (mul12 t0 (frob12 t1).out).out
    (mul12 (frob12 (frob12 t2).out).out (frob12 (frob12 (frob12 t3).out).out).out).out).out

/-- `final_exp`. -/
def finalExp (f : F12 Fp) : F12 Fp := hard (easy f).out

/-- p^4 - p^2 + 1. -/
def Φ : Nat := blsP ^ 4 - blsP ^ 2 + 1

theorem P_hard {h : G} (hΦ : h ^ Φ = 1) {f : F12 Fp} (pf : P h f 1) : P h (hard f) (3 * (Φ / blsR)) := by
  have hc : Cyc z h := frobData.cyc_of_pow hΦ
  have fx := P_expX hc pf
  have t3 := P_mul (P_mul (P_expX hc fx) (P_cyc1 hc (P_conj fx))) pf
  have t2 := P_expX hc t3
  have t1 := P_mul (P_expX hc t2) (P_conj t3)
  have t0 := P_mul (P_expX hc t1) (P_mul (P_cyc1 hc pf) pf)
  have res := P_mul (P_mul t0 (P_frob t1)) (P_mul (P_frob (P_frob t2)) (P_frob (P_frob (P_frob t3))))
  unfold P at res ⊢
  refine res.trans ?_
  rw [pow_mod hΦ]
  exact congrArg _ (by decide +kernel)

/-- `final_exp` is f^(3 (p^12 - 1)/r) when `easy` does not panic. -/
theorem finalExp_eq (f : F12 Fp) (hok : (easy f).ok) :
    M (finalExp f) = M f ^ (3 * ((blsP ^ 12 - 1) / blsR)) := by
  have hE := easy_eq f hok
  have hu : M (Ref.inv12 xi f) * M f = 1 := inv12_mul BlsTower.X xi hxi blsP_prime f (by rwa [easy_ok] at hok)
  have hΦ : (M f ^ ((blsP ^ 6 - 1) * (blsP ^ 2 + 1))) ^ Φ = 1 := by
    rw [← pow_mul', show (blsP ^ 6 - 1) * (blsP ^ 2 + 1) * Φ = blsP ^ 12 - 1 by decide +kernel]
    exact frobData.pow_sub_one hu
  have := P_hard hΦ (P_congr (h := M f ^ _) (hE.trans (Lean.Grind.Semiring.pow_one _).symm) rfl)
  unfold P at this
  rw [finalExp, this, ← pow_mul']
  exact congrArg _ (by decide +kernel)

/-- `final_exp f` = 1 iff f^((p^12 - 1)/r) = 1, when `easy` does not panic. -/
theorem finalExp_one_iff (f : F12 Fp) (hok : (easy f).ok) :
    M (finalExp f) = 1 ↔ M f ^ ((blsP ^ 12 - 1) / blsR) = 1 := by
  have hu : M (Ref.inv12 xi f) * M f = 1 := inv12_mul BlsTower.X xi hxi blsP_prime f (by rwa [easy_ok] at hok)
  rw [finalExp_eq f hok, Nat.mul_comm 3, pow_mul']
  constructor
  · intro h3
    have hr : (M f ^ ((blsP ^ 12 - 1) / blsR)) ^ blsR = 1 := by
      rw [← pow_mul', show (blsP ^ 12 - 1) / blsR * blsR = blsP ^ 12 - 1 by decide +kernel]
      exact frobData.pow_sub_one hu
    exact eq_one_of_bezout hr h3
      (show 3 * 34957250116750793652965160338790643891793701667018425215069105799959054123009 = 1 + 2 * blsR
        by decide)
  · intro h1; rw [h1, Lean.Grind.Semiring.one_pow]

end

end Hyperdrive.PrecompileProof.BlsFinal
