import Hyperdrive.Precompiles.ProvedMode

/-!
# The default subgroup checks are [r] q = O

The default mode's endomorphism checks, proved equal to the definition
of the order-r subgroup with no cited theorem:

- bls12-381 G2 (`in_g2`, Scott 2021): `G2SubBls.inG2_iff`: true exactly
  when r q = O. From the Frobenius relation and the group order of E2
  (BlsE2Order.lean) and psi^4 - psi^2 + 1 = 0 (`BlsG2.psi4`):
  (1 - psi)(psi + |x|) = p + |x| and gcd(p + |x|, h2 r) = r give r q = O
  when psi(q) = [x] q; (psi - 1)(psi + |x|) = -(p + |x|), r | p + |x|
  and psi - 1 injective (psi4) give psi(q) = [x] q when r q = O. When r
  q = O, `g2_xmul` never fails (`g2Xmul_total`): its doublings and
  additions only meet multiples k q with 0 < k <= |x| < r.

Each linear step is a certificate in the psi-atoms checked by
`EcModule.cert` (integer vectors, `decide +kernel`).
-/

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcCount
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

/-! ## g2_xmul never fails on a point of order r -/

/-- No multiple k q with 0 < k <= K is O. -/
def NoSmall (Q : G) (K : Nat) : Prop := ∀ k, 0 < k → k ≤ K → k • Q ≠ 0

/-- t is m Q, m >= 1. -/
def RM (Q : G) (m : Nat) (t : G2 Fp) : Prop := pt t = (m • Q).1 ∧ 1 ≤ m

theorem tan_step {Q : G} {K m : Nat} {t : G2 Fp} (hK : NoSmall Q K) (hr : RM Q m t) (hm : 2 * m ≤ K) :
    TanOk t ∧ RM Q (2 * m) (tan t) := by
  have hy : ¬ t.y + t.y = 0 := by
    intro e
    apply hK (2 * m) (by have := hr.2; omega) hm
    apply EcModule.ext
    rw [Nat.two_mul, add_nsmul]
    show EcGroup.add F2fld 0 (m • Q).1 (m • Q).1 = .O
    rw [← hr.1]
    exact EcGroup.add_opp F2fld 0 rfl e
  have ok : TanOk t := norm_of_ne hy
  refine ⟨ok, ?_, by have := hr.2; omega⟩
  rw [← tan_add t ok, hr.1, Nat.two_mul, add_nsmul]
  rfl

theorem chd_step {Q : G} {K m : Nat} {t q : G2 Fp} (hK : NoSmall Q K) (hr : RM Q m t) (hq : pt q = Q.1)
    (h2 : 2 ≤ m) (hm : m + 1 ≤ K) : ChOk t q ∧ RM Q (m + 1) (chd t q) := by
  have hx : ¬ q.x - t.x = 0 := by
    intro e
    have ex : t.x = q.x := (Ring.sub_eq_zero_iff e).symm
    have ht : EcGroup.OnC (0 : F2 Fp) bT (pt t) := by rw [hr.1]; exact (m • Q).2
    have hq' : EcGroup.OnC (0 : F2 Fp) bT (pt q) := by rw [hq]; exact Q.2
    by_cases hy : t.y + q.y = 0
    · apply hK (m + 1) (by omega) hm
      apply EcModule.ext
      rw [add_one_nsmul]
      show EcGroup.add F2fld 0 (m • Q).1 Q.1 = .O
      rw [← hr.1, ← hq]
      exact EcGroup.add_opp F2fld 0 ex hy
    · have ey := EcGroup.dbl_y F2fld 0 bT ht hq' ex hy
      have e1 : m • Q = 1 • Q := by
        apply EcModule.ext
        rw [one_nsmul, ← hr.1, ← hq]
        show EcGroup.Pt.P t.x t.y = EcGroup.Pt.P q.x q.y
        rw [ex, ey]
      exact hK (m - 1) (by omega) (by omega) (sub_nsmul_zero (by omega) e1.symm)
  have ok : ChOk t q := norm_of_ne hx
  refine ⟨ok, ?_, by omega⟩
  rw [← chd_add t q ok, hr.1, hq, add_one_nsmul]
  rfl

/-- The numeric chain with a bound: a step fails past |x|. -/
def bnd (f : Nat → Nat) (m : Nat) : Option Nat := if f m ≤ X0 then some (f m) else none

theorem chainB_x : chain (bnd (2 * ·)) (bnd (16 * ·)) (bnd (2 * · + 1)) (bnd (16 * · + 1)) xsegs 1 = some X0 := by
  decide +kernel

section Tot
variable {Q : G} (hK : NoSmall Q X0)

theorem bnd_some {f : Nat → Nat} {m m' : Nat} (h : bnd f m = some m') : f m = m' ∧ f m ≤ X0 := by
  unfold bnd at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

include hK in
theorem d1_tot : Sim (fun m t => RM Q m t) (bnd (2 * ·)) (fun t => opt (g2_d1 t)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr hm
  refine ⟨_, ?_, r1⟩
  dsimp only; rw [opt_ok (by rw [g2_d1_ok]; exact o1), g2_d1_out]

include hK in
theorem d4_tot : Sim (fun m t => RM Q m t) (bnd (16 * ·)) (fun t => opt (g2_d4 t)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := tan_step hK r3 (by omega)
  refine ⟨_, ?_, show RM Q (16 * m) _ by rwa [show 16 * m = 2 * (2 * (2 * (2 * m))) by omega]⟩
  dsimp only; rw [opt_ok (by rw [g2_d4_ok]; exact ⟨o1, o2, o3, o4⟩), g2_d4_out]

include hK in
theorem d1a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    Sim (fun m t => RM Q m t) (bnd (2 * · + 1)) (fun t => opt (g2_d1a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := chd_step hK r1 hq (by have := hr.2; omega) hm
  refine ⟨_, ?_, r2⟩
  dsimp only; rw [opt_ok (by rw [g2_d1a_ok]; exact ⟨o1, o2⟩), g2_d1a_out]

include hK in
theorem d4a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    Sim (fun m t => RM Q m t) (bnd (16 * · + 1)) (fun t => opt (g2_d4a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := tan_step hK r3 (by omega)
  obtain ⟨o5, r5⟩ := chd_step hK r4 hq (by have := hr.2; omega) (by omega)
  refine ⟨_, ?_, show RM Q (16 * m + 1) _ by rwa [show 16 * m = 2 * (2 * (2 * (2 * m))) by omega]⟩
  dsimp only; rw [opt_ok (by rw [g2_d4a_ok]; exact ⟨o1, o2, o3, o4, o5⟩), g2_d4a_out]

end Tot

/-- r is prime and above |x|: a point q != O with r q = O has no small
multiple at O. -/
theorem noSmall_of_r {Q : G} (hQ : Q ≠ 0) (hr : G2SubBls.rB • Q = 0) : NoSmall Q X0 := by
  have o : Order Q (Prime.prod [G2SubBls.rB]) :=
    order_of_cert Q [G2SubBls.rB] (Prime.all_cons Prime.bls12_r_prime Prime.all_nil) (by
      rw [show Prime.prod [G2SubBls.rB] = G2SubBls.rB by decide]; exact hr) (by
      intro l hl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      subst hl
      rw [show Prime.prod [G2SubBls.rB] / G2SubBls.rB = 1 by decide, one_nsmul]
      exact hQ)
  intro k hk hkx e
  have := Nat.le_of_dvd hk (o.dvd k e)
  have : Prime.prod [G2SubBls.rB] > X0 := by decide
  omega

/-- On a point of order r, `g2_xmul` returns a point. -/
theorem g2Xmul_total (q : G2 Fp) (hq : BlsTwist.OnTwist q) (hr : G2SubBls.rB • mkE q hq = 0) :
    ∃ t, g2Xmul q = some t := by
  have hK := noSmall_of_r (Q := mkE q hq) (fun e => by cases congrArg Subtype.val e) hr
  have r0 : RM (mkE q hq) 1 q := ⟨by rw [one_nsmul], Nat.le_refl 1⟩
  obtain ⟨t, ht, _⟩ := chain_sim (fun m t => RM (mkE q hq) m t) (d1_tot hK) (d4_tot hK)
    (d1a_tot hK q rfl) (d4a_tot hK q rfl) xsegs 1 q X0 r0 chainB_x
  exact ⟨t, ht⟩

/-! ## psi(q) = [x] q exactly on the order-r points -/

/-- [p + |x|, ...]: the combination certificates. -/
def relH (i : Nat) : List Int := List.replicate i 0 ++ [(X0 : Int), 1]
def relR (i : Nat) : List Int := List.replicate i 0 ++ [(G2SubBls.rB : Int)]

/-- Bezout: r = u (p + |x|) + n. -/
abbrev bezU : Int :=
  -4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129000531661671330917036

/-- r = u ((psi^2 + (|x| - 1) psi + p) - psi (psi + |x|) + (psi + |x|)) + n. -/
theorem fwd_cert : [(G2SubBls.rB : Int), 0, 0] = lin [bezU, -bezU, bezU, 1] [relF 0, relH 1, relH 0, relN 0] := by
  decide +kernel

/-- psi + |x| = (psi + |x|)(psi^4 - psi^2 + 1) - (psi^3 + psi^2)(psi^2 + (|x| - 1) psi + p)
+ (psi^3 + psi^2) k r with p + |x| = k r. -/
theorem bwd_cert : relH 0 ++ List.replicate 4 0 =
    lin [-1, -1, (X0 : Int), 1, 76329603384216526031706109802092473003, 76329603384216526031706109802092473003]
      [relF 2, relF 3, relG 0, relG 1, relR 2, relR 3] := by
  decide +kernel

theorem relF_zero (R : G) (i : Nat) : EcModule.ev (relF i) (atoms R) = 0 := by
  rw [relF, ev_rep _]
  generalize iter psiE i R = S
  simp only [EcModule.ev, one_zsmul, add_zero]
  exact psiFrob S

theorem relG_zero (R : G) (i : Nat) : EcModule.ev (relG i) (atoms R) = 0 := by
  rw [relG, ev_rep _]
  generalize iter psiE i R = S
  simp only [EcModule.ev, one_zsmul, zero_zsmul, add_zero, zero_add, neg_zsmul]
  show S + (-(psiE (psiE S)) + psiE (psiE (psiE (psiE S)))) = 0
  rw [add_left_comm, add_comm S, psi4, neg_add_cancel]

theorem relN_zero (R : G) (i : Nat) : EcModule.ev (relN i) (atoms R) = 0 := by
  rw [relN, ev_rep _]
  generalize iter psiE i R = S
  simp only [EcModule.ev, add_zero]
  exact orderE2 S

theorem relH_ev (S : G) : EcModule.ev (relH 0) (atoms S) = X0 • S + psiE S := by
  simp only [relH, List.replicate, List.nil_append, EcModule.ev, one_zsmul, add_zero]
  rfl

/-- psi(Q) = [x] Q (x = -|x|) exactly when r Q = O. -/
theorem psi_eig (Q : G) : psiE Q = -(X0 • Q) ↔ G2SubBls.rB • Q = 0 := by
  have hH : ∀ S : G, psiE S = -(X0 • S) → EcModule.ev (relH 0) (atoms S) = 0 := by
    intro S h; rw [relH_ev, h, add_neg_cancel]
  constructor
  · intro h
    have h1 : psiE (psiE Q) = -(X0 • psiE Q) := by rw [h, psiE_neg, psiE_nsmul, h]
    have e := cert (atoms Q) [relF 0, relH 1, relH 0, relN 0] (by
      intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact relF_zero Q 0
      · rw [relH, ev_rep _]; exact hH _ h1
      · exact hH Q h
      · exact relN_zero Q 0) _ _ fwd_cert
    simp only [EcModule.ev, zero_zsmul, add_zero] at e
    exact e
  · intro h
    have hR : ∀ i, EcModule.ev (relR i) (atoms Q) = 0 := by
      intro i
      rw [relR, ev_rep _]
      simp only [EcModule.ev, add_zero]
      show G2SubBls.rB • iter psiE i Q = 0
      induction i generalizing Q with
      | zero => exact h
      | succ i ih => exact ih (psiE Q) (by rw [← psiE_nsmul, h]; rfl)
    have e := cert (atoms Q) [relF 2, relF 3, relG 0, relG 1, relR 2, relR 3] (by
      intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact relF_zero Q 2
      · exact relF_zero Q 3
      · exact relG_zero Q 0
      · exact relG_zero Q 1
      · exact hR 2
      · exact hR 3) _ _ bwd_cert
    rw [ev_pad, relH_ev] at e
    exact eq_neg_of_add e

end

end Hyperdrive.PrecompileProof.BlsG2

namespace Hyperdrive.PrecompileProof.G2SubBls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule BlsG2
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

/-- The default `in_g2` is true exactly when r q = O: Scott's psi(q) =
[x] q check, proved equivalent to the definition of G2. -/
theorem inG2_iff (Q : G) : inG2 (ofE Q) = true ↔ rB • Q = 0 := by
  obtain ⟨p, hp⟩ := Q
  cases p with
  | O =>
    show inG2 none = true ↔ _
    rw [inG2_none]
    exact ⟨fun _ => NatModule.nsmul_zero _, fun _ => rfl⟩
  | P x y =>
    have hq : BlsTwist.OnTwist ⟨x, y⟩ := (onC_iff ⟨x, y⟩).1 hp
    show inG2 (some ⟨x, y⟩) = true ↔ rB • mkE ⟨x, y⟩ hq = 0
    cases h : g2Xmul ⟨x, y⟩ with
    | none =>
      rw [inG2_xmul_none _ h]
      constructor
      · intro e; cases e
      · intro hr
        obtain ⟨t, ht⟩ := g2Xmul_total _ hq hr
        rw [h] at ht; cases ht
    | some t =>
      rw [inG2_spec _ hq t h]
      exact psi_eig _

end

end Hyperdrive.PrecompileProof.G2SubBls
