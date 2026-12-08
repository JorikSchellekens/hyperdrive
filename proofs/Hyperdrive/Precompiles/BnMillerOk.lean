import Hyperdrive.Precompiles.MillerFinal
import Hyperdrive.Precompiles.BnE2Order
import Hyperdrive.Precompiles.BlsMillerOk
import Hyperdrive.Precompiles.F12Norm

/-!
# The bn254 Miller loop and Fp12 inverse never fail on valid inputs

`MillerFinal.bn_check` assumes that the Cairo `miller` succeeds (every
`miller_prep`, an inverse of y_P; every doubling, an inverse of 2 y_T;
every addition, an inverse of x_Q - x_T) and that `easy` succeeds (its
Fp12 inverse gate's argument `inv12Arg` is nonzero). Both hold when every
P has y_P != 0 (`y_ne`: every point of y^2 = x^3 + 3 has, as -3 is not a
cube mod p) and every Q is on the twist with [r] Q = O (what
`G2SubBn.inSubgroup_iff` gives).

- The driver lemmas (`dblPass_spec` .. `miller_spec`) are generic over the
  step functions and an invariant, as in BlsMillerOk.lean, now over the
  NAF digits of 6u + 2 (1: T + Q, 2: T - Q) and the final Frobenius pass.
  No proof unfolds a circuit.
- Invariant (`PR k`): T = [k] Q with 1 <= k. The digits' prefixes k stay
  below 2^70 < r (`kRun`, a kernel computation, ending at 6u + 2), so
  2k, k + 1 and k - 1 are nonzero mod r and no tangent is vertical and no
  chord meets T = Q or T = -Q (`dbl_step`, `add_step`, `sub_step`).
- Frobenius lines: Q1 = pi(Q) = psi(Q) = [mu] Q and Q2 = -pi^2(Q) =
  [r - mu^2 mod r] Q (`G2SubBn.psi_r`, mu = lam mod r = p mod r); the
  chords through [6u + 2] Q and Q1, then [6u + 2 + mu] Q and Q2, are
  defined (`frob_cert`, kernel computation).
- `miller_unit`: the loop's value is a unit of Fp12 (lines have constant
  coefficient 1); `unit_arg`: `F12Norm.inv12Arg_ne` with N(xi) = 82,
  neither a square nor a cube mod p (p = 1 mod 3).

`bn_check_valid`: ECPAIRING's equation with no hypothesis beyond the
inputs' validity.
-/

namespace Hyperdrive.PrecompileProof.BnMillerOk

open Hyperdrive.PrecompileProof
open Circuit Miller BnMiller BlsMillerOk
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

set_option linter.unusedSectionVars false

/-- A bound on the loop's multiples, below r. -/
abbrev KB : Nat := 2 ^ 70

/-- 6u + 2. -/
abbrev nN : Nat := 6 * MillerBnRef.bnU + 2

/-- The multiple k after one digit (0, 1, or 2 for -1), bounded by KB. -/
def kStep (k d : Nat) : Option Nat :=
  if 1 ≤ k ∧ 2 * k + 1 ≤ KB then some (if d = 0 then 2 * k else if d = 1 then 2 * k + 1 else 2 * k - 1)
  else none

/-- The prefixes of the NAF of 6u + 2 stay below KB and end at 6u + 2. -/
theorem kRun : ateNaf.foldlM kStep 1 = some nN := by decide +kernel

theorem kStep_some {k d k' : Nat} (h : kStep k d = some k') :
    1 ≤ k ∧ 2 * k + 1 ≤ KB ∧ k' = (if d = 0 then 2 * k else if d = 1 then 2 * k + 1 else 2 * k - 1) := by
  unfold kStep at h
  split at h
  · rename_i c; exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · cases h

section Gen

/-! The driver over any steps `o` and invariants: `PF` on the accumulator
f, `PR k` on a pair and its running point (T = [k] Q). -/

variable {F G E : Type} (o : Ops Circ F G E) (PF : F → Prop) (PR : Nat → Pair G E → G → Prop)
  (hsq : ∀ k pr t f, 1 ≤ k → 2 * k + 1 ≤ KB → PR k pr t →
    (o.dblSq f t pr.2.2.1 pr.2.2.2).ok ∧ PR (2 * k) pr (o.dblSq f t pr.2.2.1 pr.2.2.2).out.2)
  (hdb : ∀ k pr t f, 1 ≤ k → 2 * k + 1 ≤ KB → PR k pr t →
    (o.dbl f t pr.2.2.1 pr.2.2.2).ok ∧ PR (2 * k) pr (o.dbl f t pr.2.2.1 pr.2.2.2).out.2)
  (had : ∀ k pr t f, 2 ≤ k → k + 1 ≤ KB → PR k pr t →
    (o.add f t pr.1 pr.2.2.1 pr.2.2.2).ok ∧ PR (k + 1) pr (o.add f t pr.1 pr.2.2.1 pr.2.2.2).out.2)
  (hsb : ∀ k pr t f, 2 ≤ k → k + 1 ≤ KB → PR k pr t →
    (o.add f t pr.2.1 pr.2.2.1 pr.2.2.2).ok ∧ PR (k - 1) pr (o.add f t pr.2.1 pr.2.2.1 pr.2.2.2).out.2)
  (hfr : ∀ pr t f f', PR nN pr t → (o.frobPts pr.1).ok ∧
    (o.add f t (o.frobPts pr.1).out.1 pr.2.2.1 pr.2.2.2).ok ∧
    (o.add f' (o.add f t (o.frobPts pr.1).out.1 pr.2.2.1 pr.2.2.2).out.2 (o.frobPts pr.1).out.2
      pr.2.2.1 pr.2.2.2).ok)
  (fsq : ∀ f t pa pb, PF f → PF (o.dblSq f t pa pb).out.1)
  (fdb : ∀ f t pa pb, PF f → PF (o.dbl f t pa pb).out.1)
  (fad : ∀ f t q pa pb, PF f → PF (o.add f t q pa pb).out.1)

include hsq hdb fsq fdb in
theorem dblPass_spec (k : Nat) (h1 : 1 ≤ k) (hk : 2 * k + 1 ≤ KB) :
    ∀ (prs : List (Pair G E)) (i : Nat) (f : F) (ts : List G), PF f → All2 (PR k) prs ts →
      (dblPass o i f prs ts).ok ∧ PF (dblPass o i f prs ts).out.1 ∧
        All2 (PR (2 * k)) prs (dblPass o i f prs ts).out.2
  | [], _, _, [], hf, .nil => ⟨trivial, hf, .nil⟩
  | (q, nq, pa, pb) :: prs, i, f, t :: ts, hf, .cons h hs => by
    simp only [dblPass]
    by_cases c : i = 0
    · rw [ite_eq_left c]
      have hX := hsq k (q, nq, pa, pb) t f h1 hk h
      obtain ⟨d1, d2, d3⟩ := dblPass_spec k h1 hk prs (i + 1) (o.dblSq f t pa pb).out.1 ts (fsq f t pa pb hf) hs
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2 d3⟩
    · rw [ite_eq_right c]
      have hX := hdb k (q, nq, pa, pb) t f h1 hk h
      obtain ⟨d1, d2, d3⟩ := dblPass_spec k h1 hk prs (i + 1) (o.dbl f t pa pb).out.1 ts (fdb f t pa pb hf) hs
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2 d3⟩

/-- The multiple after a nonzero digit's addition. -/
def kAdd (d k : Nat) : Nat := if d = 1 then k + 1 else k - 1

include had hsb fad in
theorem addPass_spec (d k : Nat) (h2 : 2 ≤ k) (hk : k + 1 ≤ KB) :
    ∀ (prs : List (Pair G E)) (f : F) (ts : List G), PF f → All2 (PR k) prs ts →
      (addPass o d f prs ts).ok ∧ PF (addPass o d f prs ts).out.1 ∧
        All2 (PR (kAdd d k)) prs (addPass o d f prs ts).out.2
  | [], _, [], hf, .nil => ⟨trivial, hf, .nil⟩
  | (q, nq, pa, pb) :: prs, f, t :: ts, hf, .cons h hs => by
    simp only [addPass]
    by_cases c : d = 1
    · simp only [c, ite_true, kAdd] at ⊢
      have hX := had k (q, nq, pa, pb) t f h2 hk h
      obtain ⟨d1, d2, d3⟩ := addPass_spec d k h2 hk prs (o.add f t q pa pb).out.1 ts (fad f t q pa pb hf) hs
      simp only [c, ite_true, kAdd] at d3
      subst c
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2 d3⟩
    · simp only [c, ite_false, kAdd] at ⊢
      have hX := hsb k (q, nq, pa, pb) t f h2 hk h
      obtain ⟨d1, d2, d3⟩ := addPass_spec d k h2 hk prs (o.add f t nq pa pb).out.1 ts (fad f t nq pa pb hf) hs
      simp only [c, ite_false, kAdd] at d3
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2 d3⟩

include hsq hdb had hsb fsq fdb fad in
theorem step_spec (prs : List (Pair G E)) (st : F × List G) (k d k' : Nat)
    (hs : kStep k d = some k') (hf : PF st.1) (h : All2 (PR k) prs st.2) :
    (step o prs st d).ok ∧ PF (step o prs st d).out.1 ∧ All2 (PR k') prs (step o prs st d).out.2 := by
  obtain ⟨h1, hb, rfl⟩ := kStep_some hs
  obtain ⟨d1, d2, d3⟩ := dblPass_spec o PF PR hsq hdb fsq fdb k h1 hb prs 0 st.1 st.2 hf h
  simp only [step]
  by_cases c : d = 0
  · subst c
    simp only [ne_eq, not_true_eq_false, ite_false, ite_true]
    exact ⟨⟨d1, trivial⟩, d2, d3⟩
  · simp only [ne_eq, c, not_false_eq_true, ite_true, ite_false]
    obtain ⟨a1, a2, a3⟩ := addPass_spec o PF PR had hsb fad d (2 * k) (by omega) (by omega) prs _ _ d2 d3
    refine ⟨⟨d1, a1⟩, a2, ?_⟩
    unfold kAdd at a3
    exact a3

include hsq hdb had hsb fsq fdb fad in
theorem fold_spec (prs : List (Pair G E)) :
    ∀ (ds : List Nat) (st : F × List G) (k ke : Nat), ds.foldlM kStep k = some ke →
      PF st.1 → All2 (PR k) prs st.2 →
        (ds.foldlM (step o prs) st : Circ _).ok ∧ PF (ds.foldlM (step o prs) st : Circ _).out.1 ∧
          All2 (PR ke) prs (ds.foldlM (step o prs) st : Circ _).out.2
  | [], st, k, ke, hs, hf, h => by
    simp only [List.foldlM_nil] at hs
    cases hs
    exact ⟨trivial, hf, h⟩
  | d :: ds, st, k, ke, hs, hf, h => by
    simp only [List.foldlM_cons] at hs
    cases e : kStep k d with
    | none => rw [e] at hs; cases hs
    | some k' =>
      rw [e] at hs
      obtain ⟨o1, o2, o3⟩ := step_spec o PF PR hsq hdb had hsb fsq fdb fad prs st k d k' e hf h
      obtain ⟨r1, r2, r3⟩ := fold_spec prs ds _ k' ke hs o2 o3
      exact ⟨⟨o1, r1⟩, r2, r3⟩

include hfr fad in
theorem frobPass_spec :
    ∀ (prs : List (Pair G E)) (f : F) (ts : List G), PF f → All2 (PR nN) prs ts →
      (frobPass o f prs ts).ok ∧ PF (frobPass o f prs ts).out
  | [], f, [], hf, .nil => ⟨trivial, hf⟩
  | (q, nq, pa, pb) :: prs, f, t :: ts, hf, .cons h hs => by
    simp only [frobPass]
    obtain ⟨o1, o2, o3⟩ := hfr (q, nq, pa, pb) t f (o.add f t (o.frobPts q).out.1 pa pb).out.1 h
    have p1 := fad f t (o.frobPts q).out.1 pa pb hf
    have p2 := fad _ (o.add f t (o.frobPts q).out.1 pa pb).out.2 (o.frobPts q).out.2 pa pb p1
    obtain ⟨r1, r2⟩ := frobPass_spec prs _ ts p2 hs
    exact ⟨⟨o1, o2, o3, r1⟩, r2⟩

include hsq hdb had hsb hfr fsq fdb fad in
/-- The driver succeeds, and its result satisfies `PF`, when `PF` holds of
`one` and the invariant holds at k = 1 for every pair. -/
theorem miller_spec (prs : List (Pair G E)) (h1 : PF o.one)
    (h0 : All2 (PR 1) prs (prs.map (fun pr => pr.1))) :
    (miller o prs).ok ∧ PF (miller o prs).out := by
  obtain ⟨r1, r2, r3⟩ := fold_spec o PF PR hsq hdb had hsb fsq fdb fad prs ateNaf
    (o.one, prs.map (fun pr => pr.1)) 1 nN kRun h1 h0
  obtain ⟨s1, s2⟩ := frobPass_spec o PF PR hfr fad prs _ _ r2 r3
  exact ⟨⟨r1, s1⟩, s2⟩

end Gen

/-! ## The bn254 steps -/

section Bn
open Circuits.Bn254 BnRef G2SubBn EcModule EcCount

/-- Pair state: q on the twist with [r] q = O, the pair's second point is
-q, and t = [k] q. -/
def PR (k : Nat) (pr : Pair (G2 Fp) Fp) (t : G2 Fp) : Prop :=
  ∃ hq : BnTwist.OnTwist pr.1, rr • mkE pr.1 hq = 0 ∧ pr.2.1 = ⟨pr.1.x, Ref.neg pr.1.y⟩ ∧
    pt t = (k • mkE pr.1 hq).1

theorem KB_lt : KB < rr := by decide

theorem order_of {q : G2 Fp} (hq : BnTwist.OnTwist q) (hr : rr • mkE q hq = 0) :
    Order (mkE q hq) (Prime.prod [rr]) :=
  order_r (fun e => by cases congrArg Subtype.val e) hr

theorem lt_r {k : Nat} (h : k < rr) (h0 : 0 < k) : k % rr ≠ 0 := by
  rw [Nat.mod_eq_of_lt h]; omega

/-- A tangent at [k] Q, 0 < 2k < r, is defined and gives [2k] Q. -/
theorem dbl_core {Q : G} (o : Order Q (Prime.prod [rr])) {k : Nat} {t : G2 Fp} (ht : pt t = (k • Q).1)
    (h1 : 1 ≤ k) (hk : 2 * k + 1 ≤ KB) : TanOk t ∧ pt (tan t) = ((2 * k) • Q).1 := by
  have hK := KB_lt
  have ok : TanOk t := tan_ok_of ht (by
    rw [← add_nsmul, ← Nat.two_mul]; exact ne_zero_r o (lt_r (by omega) (by omega)))
  refine ⟨ok, ?_⟩
  rw [← tan_add t ok, ht, Nat.two_mul, add_nsmul]
  rfl

/-- A chord through [i] Q and [j] Q, [i] Q != [j] Q and r not dividing
i + j, is defined and gives [i + j] Q. -/
theorem chd_core {Q : G} (o : Order Q (Prime.prod [rr])) {i j : Nat} {t q : G2 Fp} (ht : pt t = (i • Q).1)
    (hq : pt q = (j • Q).1) (h1 : i • Q ≠ j • Q) (h2 : (i + j) % rr ≠ 0) :
    ChOk t q ∧ pt (chd t q) = ((i + j) • Q).1 := by
  have ok : ChOk t q := chd_ok_of ht hq h1 (by rw [← add_nsmul]; exact ne_zero_r o h2)
  refine ⟨ok, ?_⟩
  rw [← chd_add t q ok, ht, hq, ← add_val, ← add_nsmul]

theorem pt_neg (q : G2 Fp) (hq : BnTwist.OnTwist q) : pt ⟨q.x, Ref.neg q.y⟩ = (-(mkE q hq)).1 := by
  rw [MillerBnRef.ref_neg]; rfl

theorem neg_r {Q : G} (hr : rr • Q = 0) (k : Nat) : -(k • Q) = (rr - k % rr) • Q :=
  neg_mult (by decide) hr k

/-! The circuits' `ok` and points, through their proved specs. -/

theorem dblSq_ok (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) : (circOps.dblSq f t pa pb).ok = TanOk t :=
  miller_dbl_sq_ok f t pa pb
theorem dbl_ok (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) : (circOps.dbl f t pa pb).ok = TanOk t :=
  miller_dbl_ok f t pa pb
theorem add_ok (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) : (circOps.add f t q pa pb).ok = ChOk t q :=
  miller_add_ok f t q pa pb

theorem dblSq_out (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (circOps.dblSq f t pa pb).out = (mulLine (Ref.sq12 xi f) (Ref.tangent t).1 t pa pb, tan t) := by
  show (miller_dbl_sq f t pa pb).out = _
  rw [miller_dbl_sq_ref]; rfl
theorem dbl_out (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (circOps.dbl f t pa pb).out = (mulLine f (Ref.tangent t).1 t pa pb, tan t) := by
  show (miller_dbl f t pa pb).out = _
  rw [miller_dbl_ref]; rfl
theorem add_out (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) :
    (circOps.add f t q pa pb).out = (mulLine f (Ref.chord t q).1 t pa pb, chd t q) := by
  show (miller_add f t q pa pb).out = _
  rw [miller_add_ref]; rfl
theorem frobPts_ok (q : G2 Fp) : (circOps.frobPts q).ok := by
  show (frob_pts q).ok
  rw [frob_pts_ok]; trivial
theorem frobPts_out (q : G2 Fp) : (circOps.frobPts q).out = frobPts q := frob_pts_ref q

/-- A doubling step (squaring or not) keeps the invariant, T = [2k] Q. -/
theorem dbl_step (sq : Bool) (k : Nat) (pr : Pair (G2 Fp) Fp) (t : G2 Fp) (f : F12 Fp)
    (h1 : 1 ≤ k) (hk : 2 * k + 1 ≤ KB) (h : PR k pr t) :
    (if sq then circOps.dblSq f t pr.2.2.1 pr.2.2.2 else circOps.dbl f t pr.2.2.1 pr.2.2.2).ok ∧
      PR (2 * k) pr (if sq then circOps.dblSq f t pr.2.2.1 pr.2.2.2 else circOps.dbl f t pr.2.2.1 pr.2.2.2).out.2 := by
  obtain ⟨hq, hr, hn, ht⟩ := h
  obtain ⟨o, r2⟩ := dbl_core (order_of hq hr) ht h1 hk
  cases sq
  · refine ⟨by rw [ite_eq_right (by decide), dbl_ok]; exact o, hq, hr, hn, ?_⟩
    rw [ite_eq_right (by decide), dbl_out]; exact r2
  · refine ⟨by rw [ite_eq_left rfl, dblSq_ok]; exact o, hq, hr, hn, ?_⟩
    rw [ite_eq_left rfl, dblSq_out]; exact r2

/-- Digit 1: T + Q, 2 <= k, keeps the invariant with k + 1. -/
theorem add_step (k : Nat) (pr : Pair (G2 Fp) Fp) (t : G2 Fp) (f : F12 Fp)
    (h2 : 2 ≤ k) (hk : k + 1 ≤ KB) (h : PR k pr t) :
    (circOps.add f t pr.1 pr.2.2.1 pr.2.2.2).ok ∧ PR (k + 1) pr (circOps.add f t pr.1 pr.2.2.1 pr.2.2.2).out.2 := by
  obtain ⟨hq, hr, hn, ht⟩ := h
  have hK := KB_lt
  have o := order_of hq hr
  obtain ⟨ok, r2⟩ := chd_core o (j := 1) ht (by rw [one_nsmul])
    (fun e => ne_r o (i := 1) (j := k) (by omega) (lt_r (by omega) (by omega)) e.symm)
    (lt_r (by omega) (by omega))
  refine ⟨by rw [add_ok]; exact ok, hq, hr, hn, ?_⟩
  rw [add_out]; exact r2

/-- Digit 2: T - Q, 2 <= k, keeps the invariant with k - 1. -/
theorem sub_step (k : Nat) (pr : Pair (G2 Fp) Fp) (t : G2 Fp) (f : F12 Fp)
    (h2 : 2 ≤ k) (hk : k + 1 ≤ KB) (h : PR k pr t) :
    (circOps.add f t pr.2.1 pr.2.2.1 pr.2.2.2).ok ∧ PR (k - 1) pr (circOps.add f t pr.2.1 pr.2.2.1 pr.2.2.2).out.2 := by
  obtain ⟨hq, hr, hn, ht⟩ := h
  have hK := KB_lt
  have o := order_of hq hr
  have r1 : (1 : Nat) ≤ rr := by decide
  have hnq : pt pr.2.1 = ((rr - 1) • mkE pr.1 hq).1 := by
    rw [hn, pt_neg pr.1 hq]
    have e := neg_r hr 1
    rw [one_nsmul, show 1 % rr = 1 by decide] at e
    rw [e]
  have e : k + (rr - 1) = (k - 1) + rr := by omega
  obtain ⟨ok, r2⟩ := chd_core o ht hnq (ne_r o (by omega) (lt_r (by omega) (by omega)))
    (by rw [e, Nat.add_mod_right]; exact lt_r (by omega) (by omega))
  refine ⟨by rw [add_ok]; exact ok, hq, hr, hn, ?_⟩
  rw [add_out, r2, e, add_nsmul, hr, add_zero]

/-- The two Frobenius chords are defined: through [6u + 2] Q and
[mu] Q = psi(Q), then through [6u + 2 + mu] Q and -[mu^2] Q = -psi^2(Q). -/
theorem frob_cert :
    nN ≤ lam % rr ∧ (lam % rr - nN) % rr ≠ 0 ∧ (nN + lam % rr) % rr ≠ 0 ∧
    nN + lam % rr ≤ rr - lam * lam % rr ∧ (rr - lam * lam % rr - (nN + lam % rr)) % rr ≠ 0 ∧
    (nN + lam % rr + (rr - lam * lam % rr)) % rr ≠ 0 := by
  decide +kernel

theorem frobPt_eq (q : G2 Fp) : frobPt q = frobG2 q := rfl

theorem frobPts_eq (q : G2 Fp) :
    frobPts q = (frobG2 q, ⟨(frobG2 (frobG2 q)).x, Ref.neg (frobG2 (frobG2 q)).y⟩) := by
  simp only [frobPts, frobPt_eq]

theorem frob_step (pr : Pair (G2 Fp) Fp) (t : G2 Fp) (f f' : F12 Fp) (h : PR nN pr t) :
    (circOps.frobPts pr.1).ok ∧ (circOps.add f t (circOps.frobPts pr.1).out.1 pr.2.2.1 pr.2.2.2).ok ∧
    (circOps.add f' (circOps.add f t (circOps.frobPts pr.1).out.1 pr.2.2.1 pr.2.2.2).out.2
      (circOps.frobPts pr.1).out.2 pr.2.2.1 pr.2.2.2).ok := by
  obtain ⟨q, nq, pa, pb⟩ := pr
  obtain ⟨hq, hr, -, ht⟩ := h
  dsimp only at hq hr ht ⊢
  have o := order_of hq hr
  have cs := frob_cert
  generalize hQ : mkE q hq = Q at hr o ht
  rw [frobPts_out, add_out, add_ok, add_ok]
  refine ⟨frobPts_ok q, ?_⟩
  have hps : psiE Q = (lam % rr) • Q := by rw [psi_r Q hr, nsmul_mod hr]
  have p1 : pt (frobPts q).1 = ((lam % rr) • Q).1 := by
    rw [frobPts_eq, ← psiE_pt q hq, hQ, hps]
  have hq1 : mkE (frobG2 q) (frob_on q hq) = psiE Q := by
    apply EcModule.ext; rw [← hQ]; exact (psiE_pt q hq).symm
  have p2 : pt (frobPts q).2 = ((rr - lam * lam % rr) • Q).1 := by
    rw [frobPts_eq]
    dsimp only
    have hq2 : mkE (frobG2 (frobG2 q)) (frob_on _ (frob_on q hq)) = (lam * lam) • Q := by
      apply EcModule.ext
      show pt (frobG2 (frobG2 q)) = _
      rw [← psiE_pt _ (frob_on q hq), hq1, psi_r Q hr, psiE_nsmul, psi_r Q hr, ← mul_nsmul]
    rw [pt_neg _ (frob_on _ (frob_on q hq)), hq2, neg_r hr]
  obtain ⟨ok1, r1⟩ := chd_core o ht p1 (ne_r o cs.1 cs.2.1) cs.2.2.1
  obtain ⟨ok2, -⟩ := chd_core o r1 p2 (ne_r o cs.2.2.2.1 cs.2.2.2.2.1) cs.2.2.2.2.2
  exact ⟨ok1, ok2⟩

theorem init_pr (prs : List (Pair (G2 Fp) Fp))
    (hq : ∀ pr ∈ prs, (∃ h : BnTwist.OnTwist pr.1, rr • mkE pr.1 h = 0) ∧ pr.2.1 = ⟨pr.1.x, Ref.neg pr.1.y⟩) :
    All2 (PR 1) prs (prs.map (fun pr => pr.1)) := by
  induction prs with
  | nil => exact .nil
  | cons pr prs ih =>
    obtain ⟨⟨h, hr⟩, hn⟩ := hq pr (List.mem_cons_self ..)
    exact .cons ⟨h, hr, hn, by rw [one_nsmul]⟩ (ih (fun p hp => hq p (List.mem_cons_of_mem _ hp)))

/-- The Cairo `miller` succeeds, with a value satisfying `PF`, on pairs
(q, -q, pa, pb) whose q are on the twist with [r] q = O, for any `PF`
true of 1 and kept by the steps' f. -/
theorem cairoMiller_spec (PF : F12 Fp → Prop) (h1 : PF Tower.F12.one)
    (fsq : ∀ f t pa pb, PF f → PF (circOps.dblSq f t pa pb).out.1)
    (fdb : ∀ f t pa pb, PF f → PF (circOps.dbl f t pa pb).out.1)
    (fad : ∀ f t q pa pb, PF f → PF (circOps.add f t q pa pb).out.1)
    (prs : List (Pair (G2 Fp) Fp))
    (hq : ∀ pr ∈ prs, (∃ h : BnTwist.OnTwist pr.1, rr • mkE pr.1 h = 0) ∧ pr.2.1 = ⟨pr.1.x, Ref.neg pr.1.y⟩) :
    (cairoMiller prs).ok ∧ PF (cairoMiller prs).out :=
  miller_spec circOps PF PR
    (fun k pr t f h1 hk h => dbl_step true k pr t f h1 hk h)
    (fun k pr t f h1 hk h => dbl_step false k pr t f h1 hk h)
    (fun k pr t f h2 hk h => add_step k pr t f h2 hk h)
    (fun k pr t f h2 hk h => sub_step k pr t f h2 hk h)
    (fun pr t f f' h => frob_step pr t f f' h)
    fsq fdb fad prs h1 (init_pr prs hq)

end Bn

/-! ## The Fp12 inverse in `easy` -/

section Easy
open Circuits.Bn254 BnRef G2SubBn F12Ring

/-- N(xi) = N(9 + u) = 82. -/
theorem norm_xi : Ref.norm2 BnTower.X = 82 := by decide +kernel
theorem hX : Ref.norm2 BnTower.X ≠ 0 := by decide +kernel
theorem p3 : bnP % 3 = 1 := by decide +kernel
/-- 82 is not a cube mod p. -/
theorem hcube : Ref.norm2 BnTower.X ^ ((bnP - 1) / 3) ≠ 1 := by
  rw [← Fermat.fpow_eq _ 256 _ (by decide)]; decide +kernel
/-- 82 is not a square mod p. -/
theorem hsq : Ref.norm2 BnTower.X ^ ((bnP - 1) / 2) ≠ 1 := by
  rw [← Fermat.fpow_eq _ 256 _ (by decide)]; decide +kernel

/-- `inv12Arg f != 0` for every nonzero f of bn254's Fp12. -/
theorem arg_ne (f : F12 Fp) (hf : ¬ (f.c0 = 0 ∧ f.c1 = 0 ∧ f.c2 = 0 ∧ f.c3 = 0 ∧ f.c4 = 0 ∧ f.c5 = 0)) :
    inv12Arg xi f ≠ 0 :=
  F12Norm.inv12Arg_ne BnTower.X xi BnFinal.hxi bnP_prime bnP_mod4 neg_one_ne hX p3 hcube hsq f hf

/-- f is a unit of Fp12. -/
def Unit (f : F12 Fp) : Prop := ∃ g : BnFinal.G, g * BnFinal.M f = 1

theorem unit_of_arg {f : F12 Fp} (h : inv12Arg xi f ≠ 0) : Unit f :=
  ⟨_, inv12_mul BnTower.X xi BnFinal.hxi bnP_prime f h⟩

theorem unit_arg {f : F12 Fp} (h : Unit f) : inv12Arg xi f ≠ 0 := by
  apply arg_ne
  intro ⟨z0, z1, z2, z3, z4, z5⟩
  obtain ⟨g, hg⟩ := h
  have hz : BnFinal.M f = 0 := by
    apply F12Ring.ext <;> simp only [BnFinal.M, c_mk, zero_c] <;> assumption
  rw [hz, Semiring.mul_zero] at hg
  have := congrArg (fun x : BnFinal.G => x.c.c0) hg
  simp only [zero_c, one_c] at this
  exact absurd this (by decide +kernel)

theorem unit_mul {f g : F12 Fp} (hf : Unit f) (hg : Unit g) : Unit (Tower.F12.mul BnTower.X f g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, ?_⟩
  show a * b * (BnFinal.M f * BnFinal.M g) = 1
  rw [show a * b * (BnFinal.M f * BnFinal.M g) = (a * BnFinal.M f) * (b * BnFinal.M g) by ring_eq, ha, hb]
  ring_eq

/-- A line 1 + (l pb) w + (l x_T - y_T) pa w^3 is nonzero, so a unit. -/
theorem unit_line (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) : Unit (BnTower.lineAt l t pa pb) := by
  apply unit_of_arg
  apply arg_ne
  intro ⟨z0, _, _, _, _, _⟩
  have e : (BnTower.lineAt l t pa pb).c0 = Tower.F2.one := rfl
  rw [e] at z0
  exact absurd z0 (by decide +kernel)

theorem unit_mulLine {f : F12 Fp} (hf : Unit f) (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) :
    Unit (mulLine f l t pa pb) := by
  rw [BnTower.mulLine_eq]
  exact unit_mul hf (unit_line l t pa pb)

theorem unit_one : Unit Tower.F12.one := ⟨1, by show (1 : BnFinal.G) * 1 = 1; ring_eq⟩

theorem mapA_ok : ∀ (ins : List (Fp × Fp × G2 Fp)), (∀ i ∈ ins, i.2.1 ≠ 0) →
    (MillerBnRef.mapA (fun i => cairoPair i.1 i.2.1 i.2.2) ins).ok
  | [], _ => trivial
  | a :: l, h => by
    have h0 : (cairoPair a.1 a.2.1 a.2.2).ok := by
      rw [MillerBnRef.cairoPair_eq, MillerBnRef.prepPair_eq]
      refine ⟨?_, ?_, trivial⟩
      · rw [miller_prep_ok]; exact h a (List.mem_cons_self ..)
      · rw [f2_neg_ok]; trivial
    exact ⟨h0, mapA_ok l (fun i hi => h i (List.mem_cons_of_mem _ hi)), trivial⟩

/-- The bn254 Miller loop on the pairs `pairing` builds from (x_P, y_P, Q),
y_P != 0 and Q on the twist with [r] Q = O, succeeds with a unit of Fp12. -/
theorem cairoMillerOf_unit (ins : List (Fp × Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.2.1 ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BnTwist.OnTwist i.2.2, rN • mkE i.2.2 h = 0) :
    (MillerBnRef.cairoMillerOf ins).ok ∧ Unit (MillerBnRef.cairoMillerOf ins).out := by
  have hv : ∀ pr ∈ ins.map MillerBnRef.pairOf,
      (∃ h : BnTwist.OnTwist pr.1, rr • mkE pr.1 h = 0) ∧ pr.2.1 = ⟨pr.1.x, Ref.neg pr.1.y⟩ := by
    intro pr hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpr
    exact ⟨hq i hi, rfl⟩
  have hm := cairoMiller_spec Unit unit_one
    (fun f t pa pb hf => by
      rw [dblSq_out]; dsimp only; rw [BnTower.sq12_eq]; exact unit_mulLine (unit_mul hf hf) _ _ _ _)
    (fun f t pa pb hf => by rw [dbl_out]; exact unit_mulLine hf _ _ _ _)
    (fun f t q pa pb hf => by rw [add_out]; exact unit_mulLine hf _ _ _ _)
    _ hv
  unfold MillerBnRef.cairoMillerOf
  rw [circ_bind_ok, circ_bind_out, (MillerBnRef.mapA_pairs ins).1]
  exact ⟨⟨mapA_ok ins hy, hm.1⟩, hm.2⟩

/-- The loop succeeds and `easy`'s inverse gate argument is nonzero. -/
theorem cairoMillerOf_easy (ins : List (Fp × Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.2.1 ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BnTwist.OnTwist i.2.2, rN • mkE i.2.2 h = 0) :
    (MillerBnRef.cairoMillerOf ins).ok ∧ (easy (MillerBnRef.cairoMillerOf ins).out).ok := by
  obtain ⟨h1, h2⟩ := cairoMillerOf_unit ins hy hq
  refine ⟨h1, ?_⟩
  rw [BnFinal.easy_ok]
  exact unit_arg h2

/-- ECPAIRING (EIP-197): for pairs with y_P != 0 and Q on the twist with
[r] Q = O, `final_exp(miller(pairs)) == 1` exactly when the product of the
textbook Miller values (Aranha et al. Algorithm 1) to (p^12 - 1)/r is 1.
No assumption on the circuits. -/
theorem bn_check_valid (ins : List (Fp × Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.2.1 ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BnTwist.OnTwist i.2.2, rN • mkE i.2.2 h = 0) :
    BnFinal.M (BnFinal.finalExp (MillerBnRef.cairoMillerOf ins).out) = 1 ↔
      MillerAlg.prodL (ins.map (fun i =>
        MillerBnRef.refMiller (MillerFp12.emb12 bnP BnTower.X) (fun g => g ^ bnP) i.1 i.2.1 i.2.2))
        ^ MillerFp12.bnN = 1 :=
  MillerFinal.bn_check ins (cairoMillerOf_easy ins hy hq).1 (cairoMillerOf_easy ins hy hq).2

/-- -3 is not a cube mod p. -/
theorem m3_cube : (-3 : Fp) ^ ((bnP - 1) / 3) ≠ 1 := by
  rw [← Fermat.fpow_eq _ 256 _ (by decide)]; decide +kernel

/-- A point of y^2 = x^3 + 3 over Fp has y != 0 (-3 is not a cube). -/
theorem y_ne {x y : Fp} (h : y * y = x * x * x + 3) : y ≠ 0 := by
  intro hy0
  subst hy0
  have e : (-3 : Fp) * 1 ^ 3 = x ^ 3 := by
    rw [show x ^ 3 = x * x * x by ring_eq, show (1 : Fp) ^ 3 = 1 by ring_eq]
    lin_comb h
  exact m3_cube (F12Norm.residue (k := 2) bnP_prime (by decide +kernel) (by decide) (by decide) e)

/-- ECPAIRING for pairs that `pairing` keeps (no point at infinity): P on
y^2 = x^3 + 3 and Q on the twist with [r] Q = O. No assumption on the
circuits. -/
theorem bn_check_curve (ins : List (Fp × Fp × G2 Fp))
    (hc : ∀ i ∈ ins, i.2.1 * i.2.1 = i.1 * i.1 * i.1 + 3)
    (hq : ∀ i ∈ ins, ∃ h : BnTwist.OnTwist i.2.2, rN • mkE i.2.2 h = 0) :
    BnFinal.M (BnFinal.finalExp (MillerBnRef.cairoMillerOf ins).out) = 1 ↔
      MillerAlg.prodL (ins.map (fun i =>
        MillerBnRef.refMiller (MillerFp12.emb12 bnP BnTower.X) (fun g => g ^ bnP) i.1 i.2.1 i.2.2))
        ^ MillerFp12.bnN = 1 :=
  bn_check_valid ins (fun i hi => y_ne (hc i hi)) hq

end Easy

end Hyperdrive.PrecompileProof.BnMillerOk
