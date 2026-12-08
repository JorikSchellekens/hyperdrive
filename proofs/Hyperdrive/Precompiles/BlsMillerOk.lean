import Hyperdrive.Precompiles.KzgEval
import Hyperdrive.Precompiles.SubgroupOrder

/-!
# The bls12-381 Miller loop never fails on valid inputs

`MillerFinal.bls_check` assumes that the Cairo `miller` succeeds: every
`miller_prep` (an inverse of y_P), every doubling (an inverse of 2 y_T)
and every addition (an inverse of x_Q - x_T). `cairoMillerOf_ok`: it does
when every P has y_P != 0 and every Q is on the twist with [r] Q = O.

As in `BlsG2.g2Xmul_total`: before each step of pair (q, p) the point T
is [k] q with k a prefix of |x|'s bits, 1 <= k, and the step meets only
multiples j q with 0 < j <= |x| < r (`tan_step`, `chd_step`), which are
not O. The prefixes are checked by `kRun_x` (a kernel computation).

The driver lemmas (`dblPass_spec` .. `miller_spec`) are generic over the
step functions and an invariant, so that no proof ever unfolds a circuit.
-/

namespace Hyperdrive.PrecompileProof.BlsMillerOk

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls Miller BlsMiller BlsG2 BlsRef
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

/-- The multiple k after each bit, bounded by |x|. -/
def kStep (k b : Nat) : Option Nat :=
  if 2 * k + (if b = 1 then 1 else 0) ≤ X0 then some (2 * k + (if b = 1 then 1 else 0)) else none

/-- The prefixes of |x| stay below |x| and end at |x|. -/
theorem kRun_x : xBits.foldlM kStep 1 = some X0 := by decide +kernel

theorem kStep_some {k b k' : Nat} (h : kStep k b = some k') :
    2 * k + (if b = 1 then 1 else 0) ≤ X0 ∧ k' = 2 * k + (if b = 1 then 1 else 0) := by
  unfold kStep at h
  by_cases c : 2 * k + (if b = 1 then 1 else 0) ≤ X0
  · rw [ite_eq_left c] at h; exact ⟨c, (Option.some.inj h).symm⟩
  · rw [ite_eq_right c] at h; cases h

/-- Two lists related elementwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → All2 R l l' → All2 R (a :: l) (b :: l')

section Gen

/-! The driver over any steps `o` and invariants: `PF` on the accumulator
f, `PR k` on a pair and its running point (T = [k] Q). -/

variable {F G E : Type} (o : Ops Circ F G E) (PF : F → Prop) (PR : Nat → Pair G E → G → Prop)
  (hsq : ∀ k pr t f, 2 * k ≤ X0 → PF f → PR k pr t →
    (o.dblSq f t pr.2).ok ∧ PF (o.dblSq f t pr.2).out.1 ∧ PR (2 * k) pr (o.dblSq f t pr.2).out.2)
  (hdb : ∀ k pr t f, 2 * k ≤ X0 → PF f → PR k pr t →
    (o.dbl f t pr.2).ok ∧ PF (o.dbl f t pr.2).out.1 ∧ PR (2 * k) pr (o.dbl f t pr.2).out.2)
  (had : ∀ k pr t f, k + 1 ≤ X0 → 2 ≤ k → PF f → PR k pr t →
    (o.add f t pr.1 pr.2).ok ∧ PF (o.add f t pr.1 pr.2).out.1 ∧ PR (k + 1) pr (o.add f t pr.1 pr.2).out.2)

include hsq hdb in
theorem dblPass_spec (k : Nat) (hk : 2 * k ≤ X0) :
    ∀ (prs : List (Pair G E)) (i : Nat) (f : F) (ts : List G), PF f → All2 (PR k) prs ts →
      (dblPass o i f prs ts).ok ∧ PF (dblPass o i f prs ts).out.1 ∧
        All2 (PR (2 * k)) prs (dblPass o i f prs ts).out.2
  | [], _, _, [], hf, .nil => ⟨trivial, hf, .nil⟩
  | (q, p) :: prs, i, f, t :: ts, hf, .cons h hs => by
    simp only [dblPass]
    by_cases c : i = 0
    · rw [ite_eq_left c]
      have hX := hsq k (q, p) t f hk hf h
      obtain ⟨d1, d2, d3⟩ := dblPass_spec k hk prs (i + 1) (o.dblSq f t p).out.1 ts hX.2.1 hs
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2.2 d3⟩
    · rw [ite_eq_right c]
      have hX := hdb k (q, p) t f hk hf h
      obtain ⟨d1, d2, d3⟩ := dblPass_spec k hk prs (i + 1) (o.dbl f t p).out.1 ts hX.2.1 hs
      exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2.2 d3⟩

include had in
theorem addPass_spec (k : Nat) (hk : k + 1 ≤ X0) (h2 : 2 ≤ k) :
    ∀ (prs : List (Pair G E)) (f : F) (ts : List G), PF f → All2 (PR k) prs ts →
      (addPass o f prs ts).ok ∧ PF (addPass o f prs ts).out.1 ∧ All2 (PR (k + 1)) prs (addPass o f prs ts).out.2
  | [], _, [], hf, .nil => ⟨trivial, hf, .nil⟩
  | (q, p) :: prs, f, t :: ts, hf, .cons h hs => by
    have hX := had k (q, p) t f hk h2 hf h
    obtain ⟨d1, d2, d3⟩ := addPass_spec k hk h2 prs (o.add f t q p).out.1 ts hX.2.1 hs
    simp only [addPass]
    exact ⟨⟨hX.1, d1, trivial⟩, d2, .cons hX.2.2 d3⟩

include hsq hdb had in
theorem step_spec (prs : List (Pair G E)) (st : F × List G) (k b k' : Nat)
    (h1 : 1 ≤ k) (hs : kStep k b = some k') (hf : PF st.1) (h : All2 (PR k) prs st.2) :
    (step o prs st b).ok ∧ PF (step o prs st b).out.1 ∧ All2 (PR k') prs (step o prs st b).out.2 := by
  obtain ⟨hb, rfl⟩ := kStep_some hs
  obtain ⟨d1, d2, d3⟩ := dblPass_spec o PF PR hsq hdb k (by split at hb <;> omega) prs 0 st.1 st.2 hf h
  simp only [step]
  by_cases c : b = 1
  · subst c
    simp only [↓reduceIte] at hb ⊢
    obtain ⟨a1, a2, a3⟩ := addPass_spec o PF PR had (2 * k) hb (by omega) prs _ _ d2 d3
    exact ⟨⟨d1, a1⟩, a2, a3⟩
  · simp only [c, ↓reduceIte, Nat.add_zero] at hb ⊢
    exact ⟨⟨d1, trivial⟩, d2, d3⟩

include hsq hdb had in
theorem fold_spec (prs : List (Pair G E)) :
    ∀ (bits : List Nat) (st : F × List G) (k : Nat), 1 ≤ k → (bits.foldlM kStep k).isSome →
      PF st.1 → All2 (PR k) prs st.2 →
        (bits.foldlM (step o prs) st : Circ _).ok ∧ PF (bits.foldlM (step o prs) st : Circ _).out.1
  | [], _, _, _, _, hf, _ => ⟨trivial, hf⟩
  | b :: bs, st, k, h1, hs, hf, h => by
    simp only [List.foldlM_cons] at hs
    cases e : kStep k b with
    | none => rw [e] at hs; cases hs
    | some k' =>
      rw [e] at hs
      obtain ⟨o1, o2, o3⟩ := step_spec o PF PR hsq hdb had prs st k b k' h1 e hf h
      have hk' : 1 ≤ k' := by
        obtain ⟨_, rfl⟩ := kStep_some e; omega
      obtain ⟨r1, r2⟩ := fold_spec prs bs _ k' hk' hs o2 o3
      exact ⟨⟨o1, r1⟩, r2⟩

include hsq hdb had in
/-- The driver succeeds, and its result satisfies `PF`, when `PF` holds of
`one` and the invariant holds at k = 1 for every pair. -/
theorem miller_spec (prs : List (Pair G E)) (h1 : PF o.one)
    (h0 : All2 (PR 1) prs (prs.map (fun pr => pr.1))) :
    (miller o prs).ok ∧ PF (miller o prs).out := by
  obtain ⟨r1, r2⟩ := fold_spec o PF PR hsq hdb had prs xBits (o.one, prs.map (fun pr => pr.1)) 1 (Nat.le_refl 1)
    (by rw [kRun_x]; rfl) h1 h0
  exact ⟨⟨r1, trivial⟩, r2⟩

end Gen

/-! ## The bls12-381 steps -/

/-- Pair state: q on the twist with [r] q = O, and t = [k] q. -/
def PR (k : Nat) (pr : Pair (G2 Fp) (G1 Fp)) (t : G2 Fp) : Prop :=
  ∃ hq : BlsTwist.OnTwist pr.1, G2SubBls.rB • mkE pr.1 hq = 0 ∧ RM (mkE pr.1 hq) k t

theorem millerDbl_eq (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    millerDbl sq f t p = (mulLine (if sq then Ref.sq12 xi f else f) (Ref.tangent t).1 t p.x p.y, (Ref.tangent t).2) := rfl

theorem millerAdd_eq (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) :
    millerAdd f t q p = (mulLine f (Ref.chord t q).1 t p.x p.y, (Ref.chord t q).2) := rfl

theorem dblSq_out (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (circOps.dblSq f t p).out = (mulLine (Ref.sq12 xi f) (Ref.tangent t).1 t p.x p.y, (Ref.tangent t).2) := by
  show (miller_dbl_sq f t p).out = _
  rw [miller_dbl_sq_ref, millerDbl_eq]; rfl

theorem dbl_out (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (circOps.dbl f t p).out = (mulLine f (Ref.tangent t).1 t p.x p.y, (Ref.tangent t).2) := by
  show (miller_dbl f t p).out = _
  rw [miller_dbl_ref, millerDbl_eq]; rfl

theorem add_out (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) :
    (circOps.add f t q p).out = (mulLine f (Ref.chord t q).1 t p.x p.y, (Ref.chord t q).2) := by
  show (miller_add f t q p).out = _
  rw [miller_add_ref, millerAdd_eq]

/-- A doubling step (squaring or not) on a pair in the invariant succeeds
and keeps it, with T = [2k] Q. -/
theorem dbl_step (sq : Bool) (k : Nat) (pr : Pair (G2 Fp) (G1 Fp)) (t : G2 Fp) (f : F12 Fp)
    (hk : 2 * k ≤ X0) (h : PR k pr t) :
    (if sq then circOps.dblSq f t pr.2 else circOps.dbl f t pr.2).ok ∧
      PR (2 * k) pr (if sq then circOps.dblSq f t pr.2 else circOps.dbl f t pr.2).out.2 := by
  obtain ⟨hq, hr, hm⟩ := h
  have hK := noSmall_of_r (Q := mkE pr.1 hq) (fun e => by cases congrArg Subtype.val e) hr
  obtain ⟨o, r2⟩ := tan_step hK hm hk
  cases sq
  · refine ⟨?_, hq, hr, ?_⟩
    · show (miller_dbl f t pr.2).ok
      rw [miller_dbl_ok]; exact o
    · show RM (mkE pr.1 hq) (2 * k) (circOps.dbl f t pr.2).out.2
      rw [dbl_out]; exact r2
  · refine ⟨?_, hq, hr, ?_⟩
    · show (miller_dbl_sq f t pr.2).ok
      rw [miller_dbl_sq_ok]; exact o
    · show RM (mkE pr.1 hq) (2 * k) (circOps.dblSq f t pr.2).out.2
      rw [dblSq_out]; exact r2

/-- An addition step on a pair in the invariant, 2 <= k, succeeds and keeps
it, with T = [k + 1] Q. -/
theorem add_step (k : Nat) (pr : Pair (G2 Fp) (G1 Fp)) (t : G2 Fp) (f : F12 Fp)
    (hk : k + 1 ≤ X0) (h2 : 2 ≤ k) (h : PR k pr t) :
    (circOps.add f t pr.1 pr.2).ok ∧ PR (k + 1) pr (circOps.add f t pr.1 pr.2).out.2 := by
  obtain ⟨hq, hr, hm⟩ := h
  have hK := noSmall_of_r (Q := mkE pr.1 hq) (fun e => by cases congrArg Subtype.val e) hr
  obtain ⟨o, r2⟩ := chd_step hK hm rfl h2 hk
  refine ⟨?_, hq, hr, ?_⟩
  · show (miller_add f t pr.1 pr.2).ok
    rw [miller_add_ok]; exact o
  · show RM (mkE pr.1 hq) (k + 1) (circOps.add f t pr.1 pr.2).out.2
    rw [add_out]; exact r2

theorem init_pr (prs : List (Pair (G2 Fp) (G1 Fp)))
    (hq : ∀ pr ∈ prs, ∃ h : BlsTwist.OnTwist pr.1, G2SubBls.rB • mkE pr.1 h = 0) :
    All2 (PR 1) prs (prs.map (fun pr => pr.1)) := by
  induction prs with
  | nil => exact .nil
  | cons pr prs ih =>
    obtain ⟨h, hr⟩ := hq pr (List.mem_cons_self ..)
    exact .cons ⟨h, hr, by rw [one_nsmul], Nat.le_refl 1⟩ (ih (fun p hp => hq p (List.mem_cons_of_mem _ hp)))

/-- The Cairo `miller` succeeds on pairs whose q are on the twist with
[r] q = O. -/
theorem cairoMiller_ok (prs : List (Pair (G2 Fp) (G1 Fp)))
    (hq : ∀ pr ∈ prs, ∃ h : BlsTwist.OnTwist pr.1, G2SubBls.rB • mkE pr.1 h = 0) : (cairoMiller prs).ok := by
  refine (miller_spec circOps (fun _ => True) PR ?_ ?_ ?_ prs trivial (init_pr prs hq)).1
  · intro k pr t f hk _ h
    have := dbl_step true k pr t f hk h
    exact ⟨this.1, trivial, this.2⟩
  · intro k pr t f hk _ h
    have := dbl_step false k pr t f hk h
    exact ⟨this.1, trivial, this.2⟩
  · intro k pr t f hk h2 _ h
    have := add_step k pr t f hk h2 h
    exact ⟨this.1, trivial, this.2⟩

theorem mapA_ok : ∀ (ins : List (G1 Fp × G2 Fp)), (∀ i ∈ ins, i.1.y ≠ 0) →
    (MillerBlsRef.mapA (fun i => cairoPair i.1 i.2) ins).ok
  | [], _ => trivial
  | a :: l, h => by
    have h0 : (miller_prep a.1).ok := by
      rw [miller_prep_ok]; exact h a (List.mem_cons_self ..)
    exact ⟨⟨h0, trivial⟩, mapA_ok l (fun i hi => h i (List.mem_cons_of_mem _ hi)), trivial⟩

/-- The Cairo Miller loop on the pairs `pairing` and `kzg` build succeeds
when every P has y != 0 and every Q is on the twist with [r] Q = O. -/
theorem cairoMillerOf_ok (ins : List (G1 Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.1.y ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BlsTwist.OnTwist i.2, G2SubBls.rB • mkE i.2 h = 0) :
    (MillerBlsRef.cairoMillerOf ins).ok := by
  refine ⟨mapA_ok ins hy, ?_⟩
  show (cairoMiller (MillerBlsRef.mapA (fun i => cairoPair i.1 i.2) ins).out).ok
  rw [(MillerBlsRef.mapA_pairs ins).1]
  apply cairoMiller_ok
  intro pr hpr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpr
  exact hq i hi

end Hyperdrive.PrecompileProof.BlsMillerOk
