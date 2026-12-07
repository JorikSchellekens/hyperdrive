import Hyperdrive.Precompiles.BnTower
import Hyperdrive.Precompiles.FinalFrob

/-!
# The bn254 final exponentiation is f -> f^((p^12 - 1)/r)

`exp_x` and `final_exp` of runtime/rt/pairing.cairo, transcribed 1:1 over
the circuits (`expX`, `finalExp`), and proved in the ring
`R12 bnP X` = Fp2[w]/(w^6 - (9 + u)) of F12Ring.lean:

- `frobData`: the Frobenius constants of the circuits are
  xi^(i (p - 1)/6), and z = conj(gamma_1) gamma_1 has z^2 = z - 1 and
  conj(gamma_i) gamma_i = z^i (kernel computations). With FinalFrob.lean
  this makes `frob12` the p-power map and `conj12` the p^6-power map.
- `easy_eq`: when `easy`'s inverse gate has a nonzero argument (its
  `ok`), `easy f` = f^((p^6 - 1)(p^2 + 1)).
- `expX_eq`: on the cyclotomic subgroup, `expX g` = g^x with
  x = 4965661367192848881 (the windows multiply out to x).
- `finalExp_eq`: `finalExp f` = f^((p^12 - 1)/r) when `easy f` is ok.
- `finalExp_one_iff`: `finalExp f` = 1 iff f^((p^12 - 1)/r) = 1.

The hard part's exponent is tracked step by step (`P h r e`: r is h^e)
and reduced mod p^4 - p^2 + 1 by a kernel computation.
-/

namespace Hyperdrive.PrecompileProof.BnFinal

open Hyperdrive.PrecompileProof F12Ring FinalFrob
open Circuit Circuits.Bn254 BnRef Tower Field

noncomputable section

/-- The subgroup order. -/
def bnR : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

/-- The BN parameter x. -/
def bnX : Nat := 4965661367192848881

/-- The ring Fp12 = Fp2[w]/(w^6 - (9 + u)). -/
abbrev G := R12 bnP BnTower.X

/-- An `F12 Fp` value as a ring element. -/
def M (f : F12 Fp) : G := mk bnP BnTower.X f

theorem hxi (x : F2 Fp) : Ref.mulxi xi x = BnTower.X * x := by
  obtain ⟨a, b⟩ := x
  apply F2.ext <;> simp [Ref.mulxi, xi, BnTower.X, Field.mul_def, BnTower.cst9] <;> ring_eq

/-- z = conj(gamma_1) gamma_1, a primitive 6th root of unity. -/
def z : F2 Fp := F2.conj (BnTower.Γ 1) * BnTower.Γ 1

theorem f2pow (i : Nat) (h : i * (bnP - 1) / 6 < 2 ^ 256) :
    F2.pow BnTower.X 256 (i * (bnP - 1) / 6) = BnTower.X ^ (i * (bnP - 1) / 6) := f2pow_eq _ _ _ h

/-- The Frobenius data of bn254 (all kernel computations). -/
def frobData : FrobData bnP BnTower.X where
  prime := bnP_prime
  mod4 := by decide
  mod6 := by decide
  Γ := BnTower.Γ
  g1 := by rw [Nat.one_mul, BnTower.gamma_eq.1, f2pow_eq _ _ _ (by decide +kernel)]
  g2 := by rw [BnTower.gamma_eq.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g3 := by rw [BnTower.gamma_eq.2.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g4 := by rw [BnTower.gamma_eq.2.2.2.1, f2pow_eq _ _ _ (by decide +kernel)]
  g5 := by rw [BnTower.gamma_eq.2.2.2.2, f2pow_eq _ _ _ (by decide +kernel)]
  z := z
  hz := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel
  d3 := by decide +kernel
  d4 := by decide +kernel
  d5 := by decide +kernel

/-! ## The circuits as ring operations -/

theorem M_mul (f g : F12 Fp) : M (mul12 f g).out = M f * M g := by
  rw [mul12_ref]; exact mul12_eq BnTower.X xi hxi f g

theorem M_conj (f : F12 Fp) : M (Circuits.Bn254.conj12 f).out = M f ^ (bnP ^ 6) := by
  rw [conj12_ref, frobData.pow_p6]; exact conj12_eq BnTower.X f

theorem M_frob (f : F12 Fp) : M (frob12 f).out = M f ^ bnP := by
  rw [BnTower.frob12_eq]; exact (frobData.pow_p f).symm

theorem M_cyc1 (f : F12 Fp) (hf : Cyc z (M f)) : M (cyc1 f).out = M f * M f := by
  rw [cyc1_ref]; exact cycSq_eq BnTower.X xi hxi z frobData.hz f hf.frob2

theorem mul12_ok (f g : F12 Fp) : (mul12 f g).ok = True := by kernel_rfl
theorem cyc1_ok (f : F12 Fp) : (cyc1 f).ok = True := by kernel_rfl
theorem cyc4_ok (f : F12 Fp) : (cyc4 f).ok = True := by kernel_rfl
theorem frob12_ok (f : F12 Fp) : (frob12 f).ok = True := by kernel_rfl
theorem conj12_ok (f : F12 Fp) : (Circuits.Bn254.conj12 f).ok = True := by kernel_rfl
/-- `easy` panics exactly when its inverse gate's argument is zero. -/
theorem easy_ok (f : F12 Fp) : (easy f).ok = (inv12Arg xi f ≠ 0) := by kernel_rfl

theorem M_mulR (f g : F12 Fp) : M (Ref.mul12 xi f g) = M f * M g := mul12_eq BnTower.X xi hxi f g

theorem M_conjR (f : F12 Fp) : M (Ref.conj12 f) = M f ^ (bnP ^ 6) := by
  rw [frobData.pow_p6]; exact conj12_eq BnTower.X f

theorem M_frobR (f : F12 Fp) : M (Ref.frob12 gamma f) = M f ^ bnP := by
  rw [← frob12_ref]; exact M_frob f

/-! ## `easy` -/

/-- The easy part: f^((p^6 - 1)(p^2 + 1)) for invertible f. -/
theorem easy_eq (f : F12 Fp) (hok : (easy f).ok) :
    M (easy f).out = M f ^ ((bnP ^ 6 - 1) * (bnP ^ 2 + 1)) := by
  rw [easy_ok] at hok
  have hu : M (Ref.inv12 xi f) * M f = 1 := inv12_mul BnTower.X xi hxi bnP_prime f hok
  have e1 : M f ^ (bnP ^ 6) = M f ^ (bnP ^ 6 - 1) * M f := by
    rw [← Lean.Grind.Semiring.pow_succ, Nat.sub_add_cancel (by decide +kernel : 1 ≤ bnP ^ 6)]
  have hg : M (Ref.mul12 xi (Ref.conj12 f) (Ref.inv12 xi f)) = M f ^ (bnP ^ 6 - 1) := by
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

variable {h : G} (hc : Cyc z h)
include hc

omit hc in
theorem P_congr {r : F12 Fp} {e e' : Nat} (p : P h r e) (he : e = e') : P h r e' := he ▸ p

omit hc in
theorem P_mul {a b : F12 Fp} {e1 e2 : Nat} (pa : P h a e1) (pb : P h b e2) :
    P h (mul12 a b).out (e1 + e2) := by
  unfold P at *; rw [M_mul, pa, pb, Lean.Grind.Semiring.pow_add]

omit hc in
theorem P_conj {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (Circuits.Bn254.conj12 a).out (e * bnP ^ 6) := by
  unfold P at *; rw [M_conj, pa, pow_mul']

omit hc in
theorem P_frob {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (frob12 a).out (e * bnP) := by
  unfold P at *; rw [M_frob, pa, pow_mul']

theorem P_cyc1 {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (cyc1 a).out (e * 2) := by
  have hca : Cyc z (M a) := by rw [pa]; exact hc.pow frobData.hz e
  unfold P at *; rw [M_cyc1 a hca, pa, ← Lean.Grind.Semiring.pow_add]; congr 1; omega

theorem P_cyc4 {a : F12 Fp} {e : Nat} (pa : P h a e) : P h (cyc4 a).out (e * 2 * 2 * 2 * 2) := by
  have := P_cyc1 hc (P_cyc1 hc (P_cyc1 hc (P_cyc1 hc pa)))
  unfold P at *; rw [BnTower.cyc4_comp]; exact this

end Track

/-! ## `exp_x`, transcribed -/

/-- `x_windows`: (k, i): k squarings, then a product with f^(2 i + 1). -/
def xWindows : List (Nat × Nat) :=
  [(4, 0), (5, 3), (2, 0), (4, 1), (3, 0), (5, 2), (3, 1), (2, 0), (4, 0), (5, 2), (4, 1), (2, 0), (3, 0),
    (5, 0), (5, 3), (2, 1), (4, 0)]

/-- `while k > 0 { r = cyc1(r); k -= 1; }`. -/
def loop1 : Nat → F12 Fp → F12 Fp
  | 0, r => r
  | k + 1, r => loop1 k (cyc1 r).out

/-- `while k >= 4 { r = cyc4(r); k -= 4; }`, then `loop1`. -/
def loop4 (k : Nat) (r : F12 Fp) : F12 Fp :=
  if 4 ≤ k then loop4 (k - 4) (cyc4 r).out else loop1 k r
termination_by k
decreasing_by omega

/-- `exp_x`. -/
def expX (f : F12 Fp) : F12 Fp :=
  let f2 := (cyc1 f).out
  let f3 := (mul12 f f2).out
  let f5 := (mul12 f3 f2).out
  let table := [f, f3, f5, (mul12 f5 f2).out]
  xWindows.foldl (fun r w => (mul12 (loop4 w.1 r) (table.getD w.2 f)).out) f

/-- The exponent of the windows, starting from the leading f^c. -/
def winExp (ws : List (Nat × Nat)) (c : Nat) : Nat := ws.foldl (fun c w => c * 2 ^ w.1 + (2 * w.2 + 1)) c

section ExpX

variable {h : G} (hc : Cyc z h)
include hc

theorem P_loop1 : ∀ (k : Nat) {r : F12 Fp} {e : Nat}, P h r e → P h (loop1 k r) (e * 2 ^ k)
  | 0, r, e, pr => P_congr pr (by rw [Nat.pow_zero, Nat.mul_one])
  | k + 1, r, e, pr => P_congr (P_loop1 k (P_cyc1 hc pr)) (by rw [Nat.pow_succ]; grind)

theorem P_loop4 (k : Nat) {r : F12 Fp} {e : Nat} (pr : P h r e) : P h (loop4 k r) (e * 2 ^ k) := by
  induction k using Nat.strongRecOn generalizing r e with
  | _ k ih =>
    unfold loop4
    split
    · have := ih (k - 4) (by omega) (P_cyc4 hc pr)
      refine P_congr this ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rw [Nat.add_sub_cancel, Nat.pow_add]; grind
    · exact P_loop1 hc k pr

theorem P_table {f : F12 Fp} {e : Nat} (pf : P h f e) (i : Nat) (hi : i < 4) :
    P h ([f, (mul12 f (cyc1 f).out).out, (mul12 (mul12 f (cyc1 f).out).out (cyc1 f).out).out,
      (mul12 (mul12 (mul12 f (cyc1 f).out).out (cyc1 f).out).out (cyc1 f).out).out].getD i f) (e * (2 * i + 1)) := by
  have p2 := P_cyc1 hc pf
  have p3 := P_mul pf p2
  have p5 := P_mul p3 p2
  have p7 := P_mul p5 p2
  match i, hi with
  | 0, _ => exact P_congr pf (by omega)
  | 1, _ => exact P_congr p3 (by omega)
  | 2, _ => exact P_congr p5 (by omega)
  | 3, _ => exact P_congr p7 (by omega)

theorem P_fold (f : F12 Fp) (e : Nat) (pf : P h f e) (table : List (F12 Fp))
    (ht : ∀ i, i < 4 → P h (table.getD i f) (e * (2 * i + 1))) :
    ∀ (ws : List (Nat × Nat)), (∀ w ∈ ws, w.2 < 4) → ∀ (r : F12 Fp) (c : Nat), P h r (e * c) →
      P h (ws.foldl (fun r w => (mul12 (loop4 w.1 r) (table.getD w.2 f)).out) r) (e * winExp ws c)
  | [], _, r, c, pr => pr
  | w :: ws, hw, r, c, pr => by
    have step := P_mul (P_loop4 hc w.1 pr) (ht w.2 (hw w (List.mem_cons_self ..)))
    exact P_fold f e pf table ht ws (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _ _
      (P_congr step (by simp only [Nat.mul_add, Nat.mul_assoc]))

omit hc in
theorem xWindows_lt : ∀ w ∈ xWindows, w.2 < 4 := by decide

omit hc in
theorem winExp_x : winExp xWindows 1 = bnX := by decide

/-- On the cyclotomic subgroup, `exp_x` is the x-th power. -/
theorem P_expX {f : F12 Fp} {e : Nat} (pf : P h f e) : P h (expX f) (e * bnX) := by
  rw [← winExp_x]
  exact P_fold hc f e pf _ (P_table hc pf) xWindows xWindows_lt f 1 (P_congr pf (Nat.mul_one e).symm)

end ExpX

/-! ## `final_exp`, transcribed -/

/-- The hard part of `final_exp`, after `easy`. -/
def hard (f : F12 Fp) : F12 Fp :=
  let fx := expX f
  let fx2 := expX fx
  let fx3 := expX fx2
  let fp := (frob12 f).out
  let fp2 := (frob12 fp).out
  let fp3 := (frob12 fp2).out
  let y0 := (mul12 (mul12 fp fp2).out fp3).out
  let y1 := (Circuits.Bn254.conj12 f).out
  let y2 := (frob12 (frob12 fx2).out).out
  let y3 := (Circuits.Bn254.conj12 (frob12 fx).out).out
  let y4 := (Circuits.Bn254.conj12 (mul12 fx (frob12 fx2).out).out).out
  let y5 := (Circuits.Bn254.conj12 fx2).out
  let y6 := (Circuits.Bn254.conj12 (mul12 fx3 (frob12 fx3).out).out).out
  let t0 := (mul12 (mul12 (cyc1 y6).out y4).out y5).out
  let t1 := (mul12 (mul12 y3 y5).out t0).out
  let t0 := (mul12 t0 y2).out
  let t1 := (cyc1 (mul12 (cyc1 t1).out t0).out).out
  let t0 := (mul12 t1 y1).out
  let t1 := (mul12 t1 y0).out
  (mul12 (cyc1 t0).out t1).out

/-- `final_exp`. -/
def finalExp (f : F12 Fp) : F12 Fp := hard (easy f).out

/-- p^4 - p^2 + 1. -/
def Φ : Nat := bnP ^ 4 - bnP ^ 2 + 1

theorem P_hard {h : G} (hΦ : h ^ Φ = 1) {f : F12 Fp} (pf : P h f 1) : P h (hard f) (Φ / bnR) := by
  have hc : Cyc z h := frobData.cyc_of_pow hΦ
  have fx := P_expX hc pf
  have fx2 := P_expX hc fx
  have fx3 := P_expX hc fx2
  have fp := P_frob pf
  have fp2 := P_frob fp
  have fp3 := P_frob fp2
  have y0 := P_mul (P_mul fp fp2) fp3
  have y1 := P_conj pf
  have y2 := P_frob (P_frob fx2)
  have y3 := P_conj (P_frob fx)
  have y4 := P_conj (P_mul fx (P_frob fx2))
  have y5 := P_conj fx2
  have y6 := P_conj (P_mul fx3 (P_frob fx3))
  have t0 := P_mul (P_mul (P_cyc1 hc y6) y4) y5
  have t1 := P_mul (P_mul y3 y5) t0
  have t0' := P_mul t0 y2
  have t1' := P_cyc1 hc (P_mul (P_cyc1 hc t1) t0')
  have t0'' := P_mul t1' y1
  have t1'' := P_mul t1' y0
  have res := P_mul (P_cyc1 hc t0'') t1''
  unfold P at res ⊢
  refine res.trans ?_
  rw [pow_mod hΦ]
  exact congrArg _ (by decide +kernel)

/-- `final_exp` is f^((p^12 - 1)/r) when `easy` does not panic. -/
theorem finalExp_eq (f : F12 Fp) (hok : (easy f).ok) :
    M (finalExp f) = M f ^ ((bnP ^ 12 - 1) / bnR) := by
  have hE := easy_eq f hok
  have hu : M (Ref.inv12 xi f) * M f = 1 := inv12_mul BnTower.X xi hxi bnP_prime f (by rwa [easy_ok] at hok)
  have hΦ : (M f ^ ((bnP ^ 6 - 1) * (bnP ^ 2 + 1))) ^ Φ = 1 := by
    rw [← pow_mul', show (bnP ^ 6 - 1) * (bnP ^ 2 + 1) * Φ = bnP ^ 12 - 1 by decide +kernel]
    exact frobData.pow_sub_one hu
  have := P_hard hΦ (P_congr (h := M f ^ _) (hE.trans (Lean.Grind.Semiring.pow_one _).symm) rfl)
  unfold P at this
  rw [finalExp, this, ← pow_mul']
  exact congrArg _ (by decide +kernel)

/-- `final_exp f` = 1 iff f^((p^12 - 1)/r) = 1, when `easy` does not panic. -/
theorem finalExp_one_iff (f : F12 Fp) (hok : (easy f).ok) :
    M (finalExp f) = 1 ↔ M f ^ ((bnP ^ 12 - 1) / bnR) = 1 := by
  rw [finalExp_eq f hok]

end

end Hyperdrive.PrecompileProof.BnFinal
