import Hyperdrive.Precompiles.G1Order
import Hyperdrive.Precompiles.G2Smul

/-!
# bls12-381 G1MSM's window scalar multiplication is [s] p

`g1_smul` (runtime/rt/bls.cairo), used by G1MSM (0x0c) and the KZG point
evaluation (0x0a), computes s p with 4-bit windows: `nibbles(s mod r)`
are the base-16 digits of s mod r, most significant first, leading zeros
dropped; the table holds j p for 0 < j < 16 (p, `g1_d1(p)`, then
`g1_d0a(tab[j - 1], p)`); the accumulator starts at the top digit's
entry and each further digit d does four doublings and, for d != 0, adds
tab[d - 1] (`g1_d4`, `g1_d4a`). When a circuit fails (an exceptional
step) `g1_smul` falls back to `g1_mul`, already proved
(`G1Bls.g1Mul_eq`). No endomorphism is used, so no subgroup hypothesis
is needed for the fast path.

- `nibbles_spec`: `nibbles` (transcribed 1:1 from the two nested Cairo
  loops over the u128 halves) is the base-16 expansion of s with no
  leading zero, for every s < 2^256.
- `fast_spec`: when the fast path returns a point, it is s p.
- `g1Smul_mod`: `g1_smul(p, s)` is (s mod r) p for every point p of
  y^2 = x^3 + 4 and every s; `g1Smul_eq`: s p when r p = O.
- `msm_fold`: G1MSM's loop body, `acc = g1_add(acc, g1_smul(p, s))`, over
  records whose points have r p = O (what `g1_member` accepts:
  `G1Bls.inG1_iff`, `inG1R_iff`), is the sum of s_i p_i.
-/

namespace Hyperdrive.PrecompileProof.G1Bls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcGroup EcCount BlsRef BlsTower BlsMapRef
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

/-! ## `nibbles`, 1:1 -/

/-- The inner loop of `nibbles`: `while k < 32 && (lo != 0 || hi != 0)`
appends `lo % 16` and divides lo by 16; n = 32 - k rounds are left.
Returns (32 - k, lo, rev). -/
def nibInner : Nat → Nat → Nat → List Nat → Nat × Nat × List Nat
  | 0, lo, _, rev => (0, lo, rev)
  | n + 1, lo, hi, rev =>
    if lo ≠ 0 ∨ hi ≠ 0 then nibInner n (lo / 16) hi (rev ++ [lo % 16]) else (n + 1, lo, rev)

/-- The outer loop: `while hi != 0 || lo != 0 { inner; if hi == 0
{ break } pad with zeros to 32; lo = hi; hi = 0 }` (it runs at most twice;
f bounds it). -/
def nibOuter : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, rev => rev
  | f + 1, lo, hi, rev =>
    if hi ≠ 0 ∨ lo ≠ 0 then
      let r := nibInner 32 lo hi rev
      if hi = 0 then r.2.2 else nibOuter f hi 0 (r.2.2 ++ List.replicate r.1 0)
    else rev

/-- `nibbles(s)`: lo = s.low, hi = s.high, then the digits reversed. -/
def nibbles (s : Nat) : List Nat := (nibOuter 3 (s % 2 ^ 128) (s / 2 ^ 128) []).reverse

/-- The base-16 digits of n, least significant first, no leading zero
(f bounds the length). -/
def hexL : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 16 :: hexL f (n / 16)

/-- k base-16 digits of n, least significant first, zeros included. -/
def fixL : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 16 :: fixL k (n / 16)

theorem inner_hi : ∀ (n lo hi : Nat) (rev : List Nat), hi ≠ 0 →
    nibInner n lo hi rev = (0, lo / 16 ^ n, rev ++ fixL n lo)
  | 0, lo, hi, rev, _ => by simp [nibInner, fixL]
  | n + 1, lo, hi, rev, h => by
    simp only [nibInner]
    rw [ite_eq_left (Or.inr h), inner_hi n (lo / 16) hi _ h]
    simp only [fixL, List.append_assoc, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm 16]

theorem inner_lo : ∀ (n lo : Nat) (rev : List Nat), lo < 16 ^ n →
    (nibInner n lo 0 rev).2.2 = rev ++ hexL n lo
  | 0, lo, rev, h => by simp [nibInner, hexL]
  | n + 1, lo, rev, h => by
    simp only [nibInner, hexL]
    by_cases z : lo = 0
    · subst z; simp
    · rw [ite_eq_left (Or.inl z), ite_eq_right z, inner_lo n (lo / 16) _ (by rw [Nat.pow_succ] at h; omega)]
      simp

theorem hexL_split : ∀ (k m lo hi : Nat), lo < 16 ^ k → hi ≠ 0 →
    hexL (k + m) (lo + 16 ^ k * hi) = fixL k lo ++ hexL m hi
  | 0, m, lo, hi, hl, _ => by
    have : lo = 0 := by simp at hl; omega
    subst this; simp [fixL]
  | k + 1, m, lo, hi, hl, hh => by
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [hexL, fixL]
    have hp : 0 < 16 ^ k := Nat.pow_pos (by decide)
    have ne : lo + 16 ^ (k + 1) * hi ≠ 0 := by
      have : 0 < 16 ^ (k + 1) * hi := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      omega
    rw [ite_eq_right ne]
    have e1 : (lo + 16 ^ (k + 1) * hi) % 16 = lo % 16 := by
      rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have e2 : (lo + 16 ^ (k + 1) * hi) / 16 = lo / 16 + 16 ^ k * hi := by
      rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
    rw [e1, e2, hexL_split k m (lo / 16) hi (by rw [Nat.pow_succ] at hl; omega) hh]
    rfl

/-- The value of a digit list, least significant first. -/
def valL (l : List Nat) : Nat := l.foldr (fun d a => 16 * a + d) 0

theorem hexL_lt : ∀ (f n : Nat), ∀ d ∈ hexL f n, d < 16
  | 0, _, d, h => by simp [hexL] at h
  | f + 1, n, d, h => by
    simp only [hexL] at h
    split at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact hexL_lt f _ d h

theorem hexL_val : ∀ (f n : Nat), n < 16 ^ f → valL (hexL f n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | f + 1, n, h => by
    simp only [hexL]
    split
    · rename_i z; subst z; rfl
    · simp only [valL, List.foldr_cons]
      have ih := hexL_val f (n / 16) (by rw [Nat.pow_succ] at h; omega)
      unfold valL at ih
      rw [ih]; omega

/-- The most significant digit is not zero. -/
theorem hexL_top : ∀ (f n : Nat), n < 16 ^ f → ∀ (top : Nat) (rest : List Nat),
    (hexL f n).reverse = top :: rest → top ≠ 0
  | 0, _, _, _, _, h => by simp [hexL] at h
  | f + 1, n, hb, top, rest, h => by
    simp only [hexL] at h
    split at h
    · simp at h
    · rename_i hn
      rw [List.reverse_cons] at h
      cases e : (hexL f (n / 16)).reverse with
      | nil =>
        rw [e, List.nil_append] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        have hz : hexL f (n / 16) = [] := List.reverse_eq_nil_iff.1 e
        cases f with
        | zero => simp only [Nat.zero_add, Nat.pow_one] at hb; omega
        | succ f =>
          simp only [hexL] at hz
          split at hz
          · rename_i hz'; omega
          · simp at hz
      | cons a l =>
        rw [e, List.cons_append] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        exact hexL_top f _ (by rw [Nat.pow_succ] at hb; omega) a l e

/-- `nibbles` is the base-16 expansion of s, most significant digit
first, with no leading zero. -/
theorem nibbles_spec (s : Nat) (hs : s < 2 ^ 256) : ∃ f, s < 16 ^ f ∧ nibbles s = (hexL f s).reverse := by
  unfold nibbles
  have e16 : (2 : Nat) ^ 128 = 16 ^ 32 := by decide
  have hd := Nat.div_add_mod s (2 ^ 128)
  have hlo : s % 2 ^ 128 < 16 ^ 32 := e16 ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhi : s / 2 ^ 128 < 16 ^ 32 := by
    rw [← e16]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hs)
  generalize s % 2 ^ 128 = lo at *
  generalize s / 2 ^ 128 = hi at *
  subst hd
  rw [e16] at *
  by_cases h0 : hi = 0
  · subst h0
    refine ⟨32, by omega, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add]
    by_cases l0 : lo = 0
    · subst l0; simp [nibOuter]; decide
    · simp only [nibOuter, ne_eq, not_true_eq_false, false_or, l0, not_false_eq_true, ↓reduceIte]
      rw [inner_lo 32 lo [] hlo, List.nil_append]
  · refine ⟨64, by
      have : 16 ^ 32 * hi + lo < 16 ^ 32 * 16 ^ 32 := by
        have := Nat.mul_le_mul_left (16 ^ 32) (show hi + 1 ≤ 16 ^ 32 by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [show (16 : Nat) ^ 64 = 16 ^ 32 * 16 ^ 32 by decide]; exact this, ?_⟩
    simp only [nibOuter, ne_eq, h0, not_false_eq_true, true_or, ↓reduceIte]
    rw [inner_hi 32 lo hi [] h0]
    simp only [List.nil_append, List.replicate_zero, List.append_nil, not_true_eq_false,
      or_true, ↓reduceIte]
    rw [inner_lo 32 hi _ hhi, show 16 ^ 32 * hi + lo = lo + 16 ^ 32 * hi by omega,
      show (64 : Nat) = 32 + 32 from rfl, hexL_split 32 32 lo hi hlo h0]

/-! ## The fast path, 1:1 -/

/-- The table loop: `while j < 15 { tab.append(g1_d0a(tab[j - 1], p)?); j += 1 }`
(f bounds it). -/
def tabLoop (p : G1 Fp) : Nat → Nat → List (G1 Fp) → Option (List (G1 Fp))
  | 0, _, tab => some tab
  | f + 1, j, tab =>
    if j < 15 then (BlsG2.opt (g1_d0a (tab.getD (j - 1) p) p)).bind fun t => tabLoop p f (j + 1) (tab ++ [t])
    else some tab

/-- The window loop over the remaining digits, most significant first:
`acc = if n == 0 { g1_d4(acc)? } else { g1_d4a(acc, tab[n - 1])? }`. -/
def accLoop (tab : List (G1 Fp)) (p : G1 Fp) : List Nat → G1 Fp → Option (G1 Fp)
  | [], acc => some acc
  | n :: ns, acc =>
    (if n = 0 then BlsG2.opt (g1_d4 acc) else BlsG2.opt (g1_d4a acc (tab.getD (n - 1) p))).bind (accLoop tab p ns)

/-- `g1_smul_fast(p, s)`, 1:1: None when a circuit fails, Some(None) for
s = 0. -/
def g1SmulFast (p : G1 Fp) (s : Nat) : Option (Option (G1 Fp)) :=
  match nibbles s with
  | [] => some none
  | top :: rest =>
    (BlsG2.opt (g1_d1 p)).bind fun t2 =>
    (tabLoop p 13 2 [p, t2]).bind fun tab =>
    (accLoop tab p rest (tab.getD (top - 1) p)).map some

/-- `g1_smul(p, s)`, 1:1. -/
def g1Smul (p : Option (G1 Fp)) (s : Nat) : Option (G1 Fp) :=
  match p with
  | none => none
  | some pp =>
    match g1SmulFast pp (s % G2SubBls.rB) with
    | some r => r
    | none => g1Mul p (s % G2SubBls.rB)

/-! ## The group side -/

section Acc
variable (Q : G)

theorem chd_mulQ {t q : G1 Fp} {a b : Nat} (ht : MulP Q t a) (hq : MulP Q q b) (c : ChOk t q) :
    MulP Q (chd t q) (a + b) := by
  unfold MulP at *
  rw [← chd_add t q c, ht, hq, add_nsmul]; rfl

/-- The table entries are j Q. -/
def TabRel (tab : List (G1 Fp)) (p : G1 Fp) : Prop := ∀ k, 1 ≤ k → k < 16 → MulP Q (tab.getD (k - 1) p) k

theorem tab_spec (p : G1 Fp) (hp : MulP Q p 1) :
    ∀ (f j : Nat) (tab tab' : List (G1 Fp)), tab.length = j → 1 ≤ j → (∀ i, i < j → MulP Q (tab.getD i p) (i + 1)) →
      j + f = 15 → tabLoop p f j tab = some tab' → ∀ i, i < 15 → MulP Q (tab'.getD i p) (i + 1)
  | 0, j, tab, tab', hl, _, hr, hf, h => by
    simp only [tabLoop, Option.some.injEq] at h
    subst h
    intro i hi; exact hr i (by omega)
  | f + 1, j, tab, tab', hl, hj, hr, hf, h => by
    simp only [tabLoop] at h
    rw [ite_eq_left (show j < 15 by omega)] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
    rw [g1_d0a_ok] at hok
    have hm : MulP Q t (j - 1 + 1 + 1) := by
      rw [← ho, g1_d0a_out]; exact chd_mulQ Q (hr (j - 1) (by omega)) hp hok
    apply tab_spec p hp f (j + 1) (tab ++ [t]) tab' (by simp [hl]) (by omega) _ (by omega) h
    intro i hi
    by_cases c : i < j
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hr i c
    · have : i = j := by omega
      subst this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
      rw [show i - 1 + 1 + 1 = i + 1 by omega] at hm
      exact hm

theorem acc_spec (tab : List (G1 Fp)) (p : G1 Fp) (ht : TabRel Q tab p) :
    ∀ (ks : List Nat) (acc r : G1 Fp) (m : Nat), (∀ k ∈ ks, k < 16) → MulP Q acc m → accLoop tab p ks acc = some r →
      MulP Q r (ks.foldl (fun a k => 16 * a + k) m)
  | [], acc, r, m, _, ha, h => by cases h; exact ha
  | k :: ks, acc, r, m, hk, ha, h => by
    simp only [accLoop] at h
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    apply acc_spec tab p ht ks t r _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) _ h2
    split at h1
    · rename_i k0
      subst k0
      obtain ⟨hok, ho⟩ := BlsG2.opt_some h1
      rw [g1_d4_ok] at hok
      obtain ⟨o1, o2, o3, o4⟩ := hok
      rw [← ho, g1_d4_out]
      have := tan_mul Q o4 (tan_mul Q o3 (tan_mul Q o2 (tan_mul Q o1 ha)))
      rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m + 0 by omega] at this
    · rename_i k0
      obtain ⟨hok, ho⟩ := BlsG2.opt_some h1
      rw [g1_d4a_ok] at hok
      obtain ⟨o1, o2, o3, o4, o5⟩ := hok
      rw [← ho, g1_d4a_out]
      have hw := ht k (by omega) (hk k (List.mem_cons_self ..))
      have := chd_mulQ Q (tan_mul Q o4 (tan_mul Q o3 (tan_mul Q o2 (tan_mul Q o1 ha)))) hw o5
      rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

end Acc

/-- The fast path, when it returns a point, returns s p (for every p on
the curve: no endomorphism is involved). -/
theorem fast_spec (p : G1 Fp) (hp : OnC (0 : Fp) 4 (pt p)) (s : Nat) (hs : s < 2 ^ 256) (r : Option (G1 Fp))
    (h : g1SmulFast p s = some r) : r = ofE (s • mkE p hp) := by
  obtain ⟨f, hf, hn⟩ := nibbles_spec s hs
  have hv := hexL_val f s hf
  have hlt := hexL_lt f s
  have htop := hexL_top f s hf
  unfold g1SmulFast at h
  rw [hn] at h
  revert h hv hlt htop
  generalize hexL f s = l
  intro h hv hlt htop
  cases e : l.reverse with
  | nil =>
    rw [e] at h
    have : l = [] := List.reverse_eq_nil_iff.1 e
    subst this
    cases h
    simp only [valL, List.foldr_nil] at hv
    subst hv
    rw [zero_nsmul]; rfl
  | cons top rest =>
    rw [e] at h
    simp only [] at h
    obtain ⟨t2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tab, htab, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, hra⟩ := Option.map_eq_some_iff.1 h
    subst hra
    have r1 : MulP (mkE p hp) p 1 := by unfold MulP; rw [one_nsmul]
    obtain ⟨o2, e2⟩ := BlsG2.opt_some h2
    rw [g1_d1_ok'] at o2
    have r2 : MulP (mkE p hp) t2 2 := by rw [← e2, g1_d1_out]; exact tan_mul _ o2 r1
    have ht : TabRel (mkE p hp) tab p := by
      intro k k1 k16
      have := tab_spec (mkE p hp) p r1 13 2 [p, t2] tab rfl (by omega) (by
        intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact r1
        · exact r2) rfl htab (k - 1) (by omega)
      rwa [Nat.sub_add_cancel k1] at this
    have t0 := htop top rest e
    have hl' : ∀ k ∈ top :: rest, k < 16 := fun k hk => hlt k (List.mem_reverse.1 (e ▸ hk))
    have hs0 := ht top (by omega) (hl' top (List.mem_cons_self ..))
    have hm := acc_spec (mkE p hp) tab p ht rest _ a _ (fun k hk => hl' k (List.mem_cons_of_mem _ hk)) hs0 ha
    have hfold : rest.foldl (fun a k => 16 * a + k) top = valL l := by
      unfold valL
      rw [← List.reverse_reverse l, List.foldr_reverse, e]
      simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    rw [hfold, hv] at hm
    unfold MulP at hm
    show some a = ofPt (s • mkE p hp).1
    rw [← hm]; rfl

/-- G1MSM's and KZG's `g1_smul(p, s)` is (s mod r) p for every point p
of y^2 = x^3 + 4 (O included) and every s. -/
theorem g1Smul_mod (P : G) (s : Nat) : g1Smul (ofE P) s = ofE ((s % G2SubBls.rB) • P) := by
  have hs : s % G2SubBls.rB < 2 ^ 256 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨w, hw⟩ := P
  cases w with
  | O =>
    have e : (⟨EcGroup.Pt.O, hw⟩ : G) = 0 := rfl
    rw [e, nsmul_zero]; rfl
  | P x y =>
    show g1Smul (some ⟨x, y⟩) s = ofE ((s % G2SubBls.rB) • mkE ⟨x, y⟩ hw)
    unfold g1Smul
    simp only []
    cases h : g1SmulFast ⟨x, y⟩ (s % G2SubBls.rB) with
    | some r => exact fast_spec _ hw _ hs r h
    | none => exact g1Mul_eq (mkE ⟨x, y⟩ hw) _ hs

/-- `g1_smul(p, s)` is s p for p in G1 (r p = O), every s. -/
theorem g1Smul_eq (P : G) (hr : G2SubBls.rB • P = 0) (s : Nat) : g1Smul (ofE P) s = ofE (s • P) := by
  rw [g1Smul_mod, ← nsmul_mod hr s]

/-- G1MSM's loop body over records (p_i, s_i) with r p_i = O (what
`g1_member` accepts in either mode: `inG1_iff`, `inG1R_iff`) accumulates
the sum of s_i p_i. -/
theorem msm_fold : ∀ (rs : List (G × Nat)) (A : G), (∀ r ∈ rs, G2SubBls.rB • r.1 = 0) →
    rs.foldl (fun acc r => g1Add acc (g1Smul (ofE r.1) r.2)) (ofE A) = ofE (rs.foldl (fun a r => a + r.2 • r.1) A)
  | [], _, _ => rfl
  | r :: rs, A, h => by
    simp only [List.foldl_cons]
    rw [g1Smul_eq r.1 (h r (List.mem_cons_self ..)), g1Add_eq]
    exact msm_fold rs _ (fun r' hr => h r' (List.mem_cons_of_mem _ hr))

end

end Hyperdrive.PrecompileProof.G1Bls

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

/-- G2MSM's loop body over records (q_i, s_i) with r q_i = O (what
`g2_member` accepts in either mode: `G2SubBls.inG2_iff`, `inG2R_iff`)
accumulates the sum of s_i q_i. -/
theorem msm_fold : ∀ (rs : List (G × Nat)) (A : G), (∀ r ∈ rs, G2SubBls.rB • r.1 = 0) →
    rs.foldl (fun acc r => g2Add acc (g2Smul (ofE r.1) r.2)) (ofE A) = ofE (rs.foldl (fun a r => a + r.2 • r.1) A)
  | [], _, _ => rfl
  | r :: rs, A, h => by
    simp only [List.foldl_cons]
    rw [g2Smul_eq r.1 (h r (List.mem_cons_self ..)), g2Add_eq]
    exact msm_fold rs _ (fun r' hr => h r' (List.mem_cons_of_mem _ hr))

end

end Hyperdrive.PrecompileProof.BlsG2

/-! ## MAP_FP_TO_G1's cofactor clearing -/

namespace Hyperdrive.PrecompileProof.G1Bls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcGroup
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

/-- RFC 9380 8.8.1's h_eff for G1: 1 - x = |x| + 1. -/
abbrev hEff1 : Nat := 0xd201000000010001

/-- `map_g1(u)`'s cofactor clearing, 1:1: `match g1_xmul(q) { Some(t) =>
g1_add(Some(t), Some(q)), None => g1_mul(Some(q), 0xd201000000010001) }`
(the match as a function of g1_xmul's result, so that proofs never unfold
the circuits). -/
def clear1Of (q : G1 Fp) : Option (G1 Fp) → Option (G1 Fp)
  | some t => g1Add (some t) (some q)
  | none => g1Mul (some q) hEff1

def clear1 (q : G1 Fp) : Option (G1 Fp) := clear1Of q (g1Xmul q)

/-- `map_g1(u)` after the isogeny: `match iso(..) { None => None, Some(q) => .. }`. -/
def mapOf : Option (G1 Fp) → Option (G1 Fp)
  | none => none
  | some q => clear1 q

def mapG1 (u : Fp) : Option (G1 Fp) := mapOf (BlsMapDriver.mapIso1 u)

theorem mapOf_some (q : G1 Fp) : mapOf (some q) = clear1 q := rfl
theorem mapOf_none : mapOf none = none := rfl
theorem clear1Of_some (q t : G1 Fp) : clear1Of q (some t) = g1Add (some t) (some q) := rfl
theorem clear1Of_none (q : G1 Fp) : clear1Of q none = g1Mul (some q) hEff1 := rfl

theorem mapG1_eq_some (u : Fp) (q : G1 Fp) (h : BlsMapDriver.mapIso1 u = some q) : mapG1 u = clear1 q := by
  show mapOf (BlsMapDriver.mapIso1 u) = _
  rw [h, mapOf_some]

theorem clear1_some (q t : G1 Fp) (h : g1Xmul q = some t) : clear1 q = g1Add (some t) (some q) := by
  show clear1Of q (g1Xmul q) = _
  rw [h, clear1Of_some]

theorem clear1_none (q : G1 Fp) (h : g1Xmul q = none) : clear1 q = g1Mul (some q) hEff1 := by
  show clear1Of q (g1Xmul q) = _
  rw [h, clear1Of_none]

/-- The isogeny's point is on y^2 = x^3 + 4 (`BlsMapDriver.mapIso1_spec`). -/
theorem mapIso1_on (u : Fp) (q : G1 Fp) (h : BlsMapDriver.mapIso1 u = some q) : OnC (0 : Fp) 4 (pt q) :=
  (onC_pt q).2 (BlsMapDriver.mapIso1_spec u q h).2.2

theorem hEff1_lt : hEff1 < 2 ^ 256 := by decide +kernel
theorem hEff1_eq : hEff1 = BlsG2.X0 + 1 := by decide +kernel

/-- MAP_FP_TO_G1: when the isogeny returns q (RFC 9380's iso_map of
SWU(u), `BlsMapDriver.mapIso1_spec`), `map_g1(u)` is [h_eff] q, RFC 9380's
clear_cofactor; None (the identity) otherwise (`mapG1_none`). -/
theorem mapG1_some (u : Fp) (q : G1 Fp) (h : BlsMapDriver.mapIso1 u = some q) :
    mapG1 u = ofE (hEff1 • mkE q (mapIso1_on u q h)) := by
  have hq := mapIso1_on u q h
  refine (mapG1_eq_some u q h).trans ?_
  cases ht : g1Xmul q with
  | some t =>
    refine (clear1_some q t ht).trans ?_
    have s := g1Xmul_spec q t hq ht
    have et : some t = ofE (BlsG2.X0 • mkE q hq) := by
      show some t = ofPt (BlsG2.X0 • mkE q hq).1
      rw [← s]; rfl
    rw [et, show some q = ofE (mkE q hq) from rfl, g1Add_eq, ← add_one_nsmul, ← hEff1_eq]
  | none => exact (clear1_none q ht).trans (g1Mul_eq (mkE q hq) hEff1 hEff1_lt)

theorem mapG1_none (u : Fp) (h : BlsMapDriver.mapIso1 u = none) : mapG1 u = none := by
  show mapOf (BlsMapDriver.mapIso1 u) = _
  rw [h, mapOf_none]

end

end Hyperdrive.PrecompileProof.G1Bls
