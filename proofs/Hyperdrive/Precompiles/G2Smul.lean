import Hyperdrive.Precompiles.SubgroupOrder

/-!
# bls12-381 G2MSM's GLS scalar multiplication is [s] q

`g2_smul` (runtime/rt/bls.cairo) computes s q for q in G2 with GLS:
the scalar s mod r is written in base |x| as d0 + d1 |x| + d2 |x|^2 +
d3 |x|^3, and one double-and-add runs over the digits' bits with the 15
subset sums of q, -psi(q), psi^2(q) and -psi^3(q). When a circuit of
the fast path fails, `g2_smul` falls back to `g2_mul`.

`g2Smul_eq`: for q with r q = O, `g2_smul(q, s)` is s q. On such q,
psi(q) = [x] q (`BlsG2.psi_eig`), so -psi(q) = [|x|] q, psi^2(q) =
[|x|^2] q and -psi^3(q) = [|x|^3] q, and the table entry k is
[w(k)] q with w(k) the base-|x| value of k's bits (`tab_rel`). The
accumulator is then [m] q with m running through the Horner values of
the bits, ending at d0 + d1 |x| + d2 |x|^2 + d3 |x|^3 = s mod r
(`evalDigs_digs`). The fallback is `g2_mul`, already proved
(`BlsG2.g2Mul_eq`).
-/

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcCount BlsMapRef BlsMap
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

/-! ## The transcription -/

/-- The bits of the digits, least significant first: `b0 + 2 b1 + 4 b2 +
8 b3` while some digit is nonzero (at most 128 rounds: the digits are
u128). -/
def digs : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | f + 1, d0, d1, d2, d3 =>
    if d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 then []
    else (d0 % 2 + 2 * (d1 % 2) + 4 * (d2 % 2) + 8 * (d3 % 2)) :: digs f (d0 / 2) (d1 / 2) (d2 / 2) (d3 / 2)

/-- The table `tab`: q, q1, q1 + q, q2, q2 + q, q2 + q1, q2 + q1 + q, q3,
then q3 + each of the first seven (the `while i < 7` loop, unrolled). -/
def tabFast (q q1 q2 q3 : G2 Fp) : Option (List (G2 Fp)) :=
  (opt (g2_d0a q1 q)).bind fun t3 =>
  (opt (g2_d0a q2 q)).bind fun t4 =>
  (opt (g2_d0a q2 q1)).bind fun t5 =>
  (opt (g2_d0a q2 t3)).bind fun t6 =>
  (opt (g2_d0a q3 q)).bind fun u0 =>
  (opt (g2_d0a q3 q1)).bind fun u1 =>
  (opt (g2_d0a q3 t3)).bind fun u2 =>
  (opt (g2_d0a q3 q2)).bind fun u3 =>
  (opt (g2_d0a q3 t4)).bind fun u4 =>
  (opt (g2_d0a q3 t5)).bind fun u5 =>
  (opt (g2_d0a q3 t6)).bind fun u6 =>
  some [q, q1, t3, q2, t4, t5, t6, q3, u0, u1, u2, u3, u4, u5, u6]

/-- The double-and-add over the remaining indices, most significant first. -/
def accLoop (tab : List (G2 Fp)) (q : G2 Fp) : List Nat → G2 Fp → Option (G2 Fp)
  | [], acc => some acc
  | k :: ks, acc =>
    (if k = 0 then opt (g2_d1 acc) else opt (g2_d1a acc (tab.getD (k - 1) q))).bind (accLoop tab q ks)

/-- `g2_smul_fast(q, s)`, 1:1: None when a circuit fails, Some(None) for
s = 0. -/
def g2SmulFast (q : G2 Fp) (s : Nat) : Option (Option (G2 Fp)) :=
  if s = 0 then some none else
  let d0 := s % X0
  let s1 := s / X0
  let d1 := s1 % X0
  let s2 := s1 / X0
  let d2 := s2 % X0
  let d3 := s2 / X0
  let qs := (g2_psis q).out
  (tabFast q qs.1 qs.2.1 qs.2.2).bind fun tab =>
    match (digs 128 (d0 % 2 ^ 128) (d1 % 2 ^ 128) (d2 % 2 ^ 128) (d3 % 2 ^ 128)).reverse with
    | [] => none
    | top :: rest => (accLoop tab q rest (tab.getD (top - 1) q)).map some

/-- `g2_smul(q, s)`, 1:1. -/
def g2Smul (q : Option (G2 Fp)) (s : Nat) : Option (G2 Fp) :=
  match q with
  | none => none
  | some qq =>
    match g2SmulFast qq (s % G2SubBls.rB) with
    | some r => r
    | none => g2Mul q (s % G2SubBls.rB)

/-! ## The numbers -/

/-- The table entry k stands for w(k) q. -/
def w (k : Nat) : Nat := k % 2 + X0 * (k / 2 % 2) + X0 * X0 * (k / 4 % 2) + X0 * X0 * X0 * (k / 8 % 2)

/-- The digits' value, Horner from the most significant bit. -/
def evalDigs (l : List Nat) : Nat := l.foldr (fun k a => 2 * a + w k) 0

theorem evalDigs_digs : ∀ (f d0 d1 d2 d3 : Nat), d0 < 2 ^ f → d1 < 2 ^ f → d2 < 2 ^ f → d3 < 2 ^ f →
    evalDigs (digs f d0 d1 d2 d3) = d0 + X0 * d1 + X0 * X0 * d2 + X0 * X0 * X0 * d3
  | 0, d0, d1, d2, d3, h0, h1, h2, h3 => by
    simp only [Nat.pow_zero] at h0 h1 h2 h3
    have : d0 = 0 := by omega
    have : d1 = 0 := by omega
    have : d2 = 0 := by omega
    have : d3 = 0 := by omega
    subst_vars; rfl
  | f + 1, d0, d1, d2, d3, h0, h1, h2, h3 => by
    simp only [digs]
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · have ih := evalDigs_digs f (d0 / 2) (d1 / 2) (d2 / 2) (d3 / 2)
        (by rw [Nat.pow_succ] at h0; omega) (by rw [Nat.pow_succ] at h1; omega)
        (by rw [Nat.pow_succ] at h2; omega) (by rw [Nat.pow_succ] at h3; omega)
      simp only [evalDigs, List.foldr] at ih ⊢
      rw [ih]
      unfold w
      have e0 := Nat.div_add_mod d0 2
      have e1 := Nat.div_add_mod d1 2
      have e2 := Nat.div_add_mod d2 2
      have e3 := Nat.div_add_mod d3 2
      have b0 := Nat.mod_lt d0 (show 2 > 0 by omega)
      have b1 := Nat.mod_lt d1 (show 2 > 0 by omega)
      have b2 := Nat.mod_lt d2 (show 2 > 0 by omega)
      have b3 := Nat.mod_lt d3 (show 2 > 0 by omega)
      generalize d0 / 2 = a0 at *
      generalize d1 / 2 = a1 at *
      generalize d2 / 2 = a2 at *
      generalize d3 / 2 = a3 at *
      generalize d0 % 2 = c0 at *
      generalize d1 % 2 = c1 at *
      generalize d2 % 2 = c2 at *
      generalize d3 % 2 = c3 at *
      subst e0 e1 e2 e3
      have k1 : (c0 + 2 * c1 + 4 * c2 + 8 * c3) % 2 = c0 := by omega
      have k2 : (c0 + 2 * c1 + 4 * c2 + 8 * c3) / 2 % 2 = c1 := by omega
      have k3 : (c0 + 2 * c1 + 4 * c2 + 8 * c3) / 4 % 2 = c2 := by omega
      have k4 : (c0 + 2 * c1 + 4 * c2 + 8 * c3) / 8 % 2 = c3 := by omega
      rw [k1, k2, k3, k4]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_left_comm 2]
      omega

theorem digs_lt : ∀ (f d0 d1 d2 d3 : Nat), ∀ k ∈ digs f d0 d1 d2 d3, k < 16
  | 0, _, _, _, _, k, hk => by simp [digs] at hk
  | f + 1, d0, d1, d2, d3, k, hk => by
    simp only [digs] at hk
    split at hk
    · simp at hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · have := Nat.mod_lt d0 (show 2 > 0 by omega)
        have := Nat.mod_lt d1 (show 2 > 0 by omega)
        have := Nat.mod_lt d2 (show 2 > 0 by omega)
        have := Nat.mod_lt d3 (show 2 > 0 by omega)
        omega
      · exact digs_lt f _ _ _ _ k hk

/-- With enough rounds the most significant index is nonzero. -/
theorem digs_last : ∀ (f d0 d1 d2 d3 : Nat), d0 < 2 ^ f → d1 < 2 ^ f → d2 < 2 ^ f → d3 < 2 ^ f →
    ∀ top rest, (digs f d0 d1 d2 d3).reverse = top :: rest → top ≠ 0
  | 0, _, _, _, _, _, _, _, _, top, rest, h => by simp [digs] at h
  | f + 1, d0, d1, d2, d3, h0, h1, h2, h3, top, rest, h => by
    simp only [digs] at h
    split at h
    · simp at h
    · rename_i hn
      rw [List.reverse_cons] at h
      cases e : (digs f (d0 / 2) (d1 / 2) (d2 / 2) (d3 / 2)).reverse with
      | nil =>
        rw [e, List.nil_append] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        have hz : digs f (d0 / 2) (d1 / 2) (d2 / 2) (d3 / 2) = [] := List.reverse_eq_nil_iff.1 e
        cases f with
        | zero =>
          simp only [Nat.zero_add, Nat.pow_one] at h0 h1 h2 h3
          omega
        | succ f =>
          simp only [digs] at hz
          split at hz
          · rename_i hz'; omega
          · simp at hz
      | cons a l =>
        rw [e, List.cons_append] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        exact digs_last f _ _ _ _ (by rw [Nat.pow_succ] at h0; omega) (by rw [Nat.pow_succ] at h1; omega)
          (by rw [Nat.pow_succ] at h2; omega) (by rw [Nat.pow_succ] at h3; omega) a l e

/-! ## The group side -/

section Acc
variable (Q : G)

/-- t is m Q. -/
def MulQ (t : G2 Fp) (m : Nat) : Prop := pt t = (m • Q).1

/-- The table entries are w(k) Q. -/
def TabRel (tab : List (G2 Fp)) (q : G2 Fp) : Prop := ∀ k, 1 ≤ k → k < 16 → MulQ Q (tab.getD (k - 1) q) (w k)

theorem acc_spec (tab : List (G2 Fp)) (q : G2 Fp) (ht : TabRel Q tab q) :
    ∀ (ks : List Nat) (acc r : G2 Fp) (m : Nat), (∀ k ∈ ks, k < 16) → MulQ Q acc m → accLoop tab q ks acc = some r →
      MulQ Q r (ks.foldl (fun a k => 2 * a + w k) m)
  | [], acc, r, m, _, ha, h => by cases h; exact ha
  | k :: ks, acc, r, m, hk, ha, h => by
    simp only [accLoop] at h
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    apply acc_spec tab q ht ks t r _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) _ h2
    split at h1
    · rename_i k0
      subst k0
      obtain ⟨hok, ho⟩ := opt_some h1
      rw [g2_d1_ok] at hok
      rw [← ho, g2_d1_out]
      unfold MulQ at *
      rw [← tan_add acc hok, ha]
      show _ = ((2 * m + 0) • Q).1
      rw [Nat.add_zero, Nat.two_mul, add_nsmul]; rfl
    · rename_i k0
      obtain ⟨hok, ho⟩ := opt_some h1
      rw [g2_d1a_ok] at hok
      rw [← ho, g2_d1a_out]
      have hw := ht k (by omega) (hk k (List.mem_cons_self ..))
      unfold MulQ at *
      rw [← chd_add _ _ hok.2, ← tan_add acc hok.1, ha, hw, add_nsmul, Nat.two_mul, add_nsmul]; rfl

end Acc

theorem chd_mulQ {Q : G} {t q : G2 Fp} {a b : Nat} (ht : MulQ Q t a) (hq : MulQ Q q b) (c : (g2_d0a t q).ok) :
    MulQ Q (g2_d0a t q).out (a + b) := by
  rw [g2_d0a_out]
  unfold MulQ at *
  rw [← chd_add t q (by rw [← g2_d0a_ok]; exact c), ht, hq, add_nsmul]; rfl

theorem tab_spec {Q : G} {q q1 q2 q3 : G2 Fp} (h0 : MulQ Q q 1) (h1 : MulQ Q q1 X0) (h2 : MulQ Q q2 (X0 * X0))
    (h3 : MulQ Q q3 (X0 * X0 * X0)) {tab : List (G2 Fp)} (h : tabFast q q1 q2 q3 = some tab) : TabRel Q tab q := by
  unfold tabFast at h
  obtain ⟨t3, e3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t4, e4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t5, e5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t6, e6, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u0, f0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u1, f1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u2, f2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u3, f3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u4, f4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u5, f5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u6, f6, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have m : ∀ {t a x : G2 Fp} {y : Nat}, opt (g2_d0a t a) = some x → MulQ Q t y → ∀ z, MulQ Q a z →
      MulQ Q x (y + z) := by
    intro t a x y e ht z ha
    obtain ⟨c, o⟩ := opt_some e
    rw [← o]; exact chd_mulQ ht ha c
  have r3 := m e3 h1 1 h0
  have r4 := m e4 h2 1 h0
  have r5 := m e5 h2 X0 h1
  have r6 := m e6 h2 _ r3
  have s0 := m f0 h3 _ h0
  have s1 := m f1 h3 _ h1
  have s2 := m f2 h3 _ r3
  have s3 := m f3 h3 _ h2
  have s4 := m f4 h3 _ r4
  have s5 := m f5 h3 _ r5
  have s6 := m f6 h3 _ r6
  intro k k1 k16
  have hw : ∀ v : Nat, ∀ t : G2 Fp, MulQ Q t v → v = w k → MulQ Q t (w k) := fun v t h e => e ▸ h
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw _ _ h0 (by decide)
  · exact hw _ _ h1 (by decide)
  · exact hw _ _ r3 (by decide)
  · exact hw _ _ h2 (by decide)
  · exact hw _ _ r4 (by decide)
  · exact hw _ _ r5 (by decide)
  · exact hw _ _ r6 (by decide)
  · exact hw _ _ h3 (by decide)
  · exact hw _ _ s0 (by decide)
  · exact hw _ _ s1 (by decide)
  · exact hw _ _ s2 (by decide)
  · exact hw _ _ s3 (by decide)
  · exact hw _ _ s4 (by decide)
  · exact hw _ _ s5 (by decide)
  · exact hw _ _ s6 (by decide)

/-- On q with r q = O: q1 = -psi(q) = [|x|] q, q2 = psi^2(q) = [|x|^2] q,
q3 = -psi^3(q) = [|x|^3] q. -/
theorem psis_spec (q : G2 Fp) (hq : BlsTwist.OnTwist q) (hr : G2SubBls.rB • mkE q hq = 0) :
    MulQ (mkE q hq) (g2_psis q).out.1 X0 ∧ MulQ (mkE q hq) (g2_psis q).out.2.1 (X0 * X0) ∧
      MulQ (mkE q hq) (g2_psis q).out.2.2 (X0 * X0 * X0) := by
  have he := (psi_eig (mkE q hq)).2 hr
  have nn : ∀ (n : Nat) (a : G), n • (-a) = -(n • a) := by
    intro n a; apply eq_neg_of_add; rw [← nsmul_add, add_neg_cancel, nsmul_zero]
  have p1 : psiE (mkE q hq) = -(X0 • mkE q hq) := he
  have p2 : psiE (psiE (mkE q hq)) = (X0 * X0) • mkE q hq := by
    rw [p1, psiE_neg, psiE_nsmul, p1, nn, neg_neg, mul_nsmul]
  have p3 : psiE (psiE (psiE (mkE q hq))) = -((X0 * X0 * X0) • mkE q hq) := by
    rw [p2, psiE_nsmul, p1, nn, Nat.mul_comm (X0 * X0) X0, mul_nsmul X0 (X0 * X0), mul_nsmul X0 X0, mul_nsmul X0 X0]
  rw [g2_psis_eq]
  refine ⟨?_, ?_, ?_⟩
  · unfold MulQ
    show EcGroup.Pt.P (psiR q).x (-(psiR q).y) = _
    rw [show X0 • mkE q hq = -(psiE (mkE q hq)) by rw [p1, neg_neg]]
    rfl
  · unfold MulQ
    rw [← p2]; rfl
  · unfold MulQ
    show EcGroup.Pt.P (psiR (psiR (psiR q))).x (-(psiR (psiR (psiR q))).y) = _
    rw [show (X0 * X0 * X0) • mkE q hq = -(psiE (psiE (psiE (mkE q hq)))) by rw [p3, neg_neg]]
    rfl

/-- The fast path, when it returns a point, returns s Q. -/
theorem fast_spec (q : G2 Fp) (hq : BlsTwist.OnTwist q) (hr : G2SubBls.rB • mkE q hq = 0) (s : Nat)
    (hs : s < 2 ^ 256) (r : Option (G2 Fp)) (h : g2SmulFast q s = some r) : r = ofE (s • mkE q hq) := by
  unfold g2SmulFast at h
  simp only [] at h
  split at h
  · rename_i s0; cases h; subst s0; rw [zero_nsmul]; rfl
  · obtain ⟨tab, htab, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p1, p2, p3⟩ := psis_spec q hq hr
    have h0 : MulQ (mkE q hq) q 1 := by unfold MulQ; rw [one_nsmul]
    have ht := tab_spec h0 p1 p2 p3 htab
    have b0 : s % X0 < 2 ^ 128 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    have b1 : s / X0 % X0 < 2 ^ 128 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    have b2 : s / X0 / X0 % X0 < 2 ^ 128 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    have b3 : s / X0 / X0 / X0 < 2 ^ 128 := by
      have : s / X0 / X0 / X0 ≤ s / 1 / 1 / 1 := by
        apply Nat.div_le_div _ (by decide) (by decide)
        apply Nat.div_le_div _ (by decide) (by decide)
        exact Nat.div_le_div (Nat.le_refl _) (by decide) (by decide)
      have e : 2 ^ 256 / X0 / X0 / X0 < 2 ^ 128 := by decide
      exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt hs)))) e
    rw [Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, Nat.mod_eq_of_lt b3] at h
    have hv := evalDigs_digs 128 _ _ _ _ b0 b1 b2 b3
    have hval : s % X0 + X0 * (s / X0 % X0) + X0 * X0 * (s / X0 / X0 % X0) + X0 * X0 * X0 * (s / X0 / X0 / X0) = s := by
      have e1 := Nat.div_add_mod s X0
      have e2 := Nat.div_add_mod (s / X0) X0
      have e3 := Nat.div_add_mod (s / X0 / X0) X0
      generalize s / X0 / X0 / X0 = a3 at *
      generalize s / X0 / X0 % X0 = c2 at *
      generalize s / X0 % X0 = c1 at *
      generalize s % X0 = c0 at *
      generalize s / X0 / X0 = a2 at *
      generalize s / X0 = a1 at *
      subst e3 e2 e1
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    have hlt := digs_lt 128 (s % X0) (s / X0 % X0) (s / X0 / X0 % X0) (s / X0 / X0 / X0)
    have hlast := digs_last 128 _ _ _ _ b0 b1 b2 b3
    revert h hv hlt hlast
    generalize digs 128 (s % X0) (s / X0 % X0) (s / X0 / X0 % X0) (s / X0 / X0 / X0) = l
    intro h hv hlt hlast
    cases e : l.reverse with
    | nil => rw [e] at h; cases h
    | cons top rest =>
      rw [e] at h
      try simp only [] at h
      obtain ⟨a, ha, hra⟩ := Option.map_eq_some_iff.1 h
      subst hra
      have t0 := hlast top rest e
      have hl' : ∀ k ∈ top :: rest, k < 16 := fun k hk => hlt k (List.mem_reverse.1 (e ▸ hk))
      have hs0 := ht top (by omega) (hl' top (List.mem_cons_self ..))
      have hm := acc_spec (mkE q hq) tab q ht rest _ a _ (fun k hk => hl' k (List.mem_cons_of_mem _ hk)) hs0 ha
      have hfold : rest.foldl (fun a k => 2 * a + w k) (w top) = evalDigs l := by
        unfold evalDigs
        rw [← List.reverse_reverse l, List.foldr_reverse, e]
        simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
      rw [hfold, hv, hval] at hm
      unfold MulQ at hm
      show some a = ofPt (s • mkE q hq).1
      rw [← hm]; rfl

/-- G2MSM's `g2_smul(q, s)` is s q for q in G2 (r q = O), every s. -/
theorem g2Smul_eq (Q : G) (hr : G2SubBls.rB • Q = 0) (s : Nat) : g2Smul (ofE Q) s = ofE (s • Q) := by
  have hs : s % G2SubBls.rB < 2 ^ 256 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [nsmul_mod hr s]
  obtain ⟨p, hp⟩ := Q
  cases p with
  | O =>
    have e : (⟨EcGroup.Pt.O, hp⟩ : G) = 0 := rfl
    rw [e, nsmul_zero]; rfl
  | P x y =>
    have hq : BlsTwist.OnTwist ⟨x, y⟩ := (onC_iff ⟨x, y⟩).1 hp
    show g2Smul (some ⟨x, y⟩) s = ofE ((s % G2SubBls.rB) • mkE ⟨x, y⟩ hq)
    unfold g2Smul
    simp only []
    cases h : g2SmulFast ⟨x, y⟩ (s % G2SubBls.rB) with
    | some r => exact fast_spec _ hq hr _ hs r h
    | none => exact g2Mul_eq (mkE ⟨x, y⟩ hq) _ hs

end

end Hyperdrive.PrecompileProof.BlsG2
