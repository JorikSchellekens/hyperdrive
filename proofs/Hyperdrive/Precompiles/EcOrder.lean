import Hyperdrive.Precompiles.EcStraus

/-!
# Points of prime order, and ecMul's loop never meets an exceptional step

With associativity (EcAssoc.lean) the multiples of a point form a cyclic
group. For P != O with r P = O, r prime (`ord_dvd`): k P = O exactly
when r divides k. Hence (`dbl_div`, `chord_div`): doubling j P meets
y = 0 only when r | 2j, and the chord of i P and j P (i < j) meets
x1 = x2 only when r | i + j or r | j - i.

`Bn.g1smul_ok`: for P on y^2 = x^3 + 3 with r P = O (every point of
bn254 G1; the cofactor is 1, which this file does not prove) and
s mod r != 0, every circuit of ecMul's window loop `g1_smul` succeeds:
the table doublings and chords handle 2 P and (j + 1) P = j P + P for
j < 15, the windows double k P four times with 16 k < r and add d P to
16 k P with 0 < d < 16, 16 k + d < r (Guards' schedule). So
`Bn.g1smul_total`: g1_smul returns (s mod r) P, with no condition on
the circuits.

The ecdsa Straus loops (`k1_mul2`, `r1_mul2`) do meet exceptional steps:
Q is the caller's point, and a sum u G + v Q can equal plus or minus
the table entry it is added to (Q = G and u1 = u2 = 1: the last window
adds G and Q = G by a chord). Then a circuit returns None and ecrecover
and P256VERIFY take the syscall path (`EcStraus.sel`, rt/precompile.cairo).
`EcStraus.k1_sel`, `r1_sel`: the point they use is u1 G + u2 Q for every
input, given that the syscalls compute u1 G + u2 Q (trusted, as all
Starknet syscalls).
-/

namespace Hyperdrive.PrecompileProof.EcGroup

open Lean.Grind

set_option linter.unusedSectionVars false

variable {α : Type} [CommRing α] [DecidableEq α]

section
variable (F : Fld α) (a b : α) (hE : Ell a b) (p : Pt α) (hp : OnC a b p)
include hE hp

/-- (r q) p = O when r p = O. -/
theorem smul_mul_O {r : Nat} (hr : smul F a p r = .O) : ∀ q, smul F a p (r * q) = .O
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, smul_add F a b hE p hp, smul_mul_O hr q, hr]; rfl

/-- k p = (k mod r) p when r p = O. -/
theorem smul_mod {r : Nat} (hr : smul F a p r = .O) (k : Nat) : smul F a p k = smul F a p (k % r) := by
  conv => lhs; rw [← Nat.div_add_mod k r]
  rw [smul_add F a b hE p hp, smul_mul_O F a b hE p hp hr, add_O_left]

theorem smul_gcd : ∀ m n, smul F a p m = .O → smul F a p n = .O → smul F a p (Nat.gcd m n) = .O := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    exact ih (by rw [← smul_mod F a b hE p hp hm]; exact hn) hm

/-- For p != O with r p = O, r prime: k p = O exactly when r | k. -/
theorem ord_dvd {r : Nat} (pr : Prime.IsPrime r) (hO : p ≠ .O) (hr : smul F a p r = .O) (k : Nat)
    (hk : smul F a p k = .O) : r ∣ k := by
  have hk' : smul F a p (k % r) = .O := by rw [← smul_mod F a b hE p hp hr]; exact hk
  have hg := smul_gcd F a b hE p hp _ _ hk' hr
  rcases pr.2 _ (Nat.gcd_dvd_right (k % r) r) with h | h
  · rw [h, smul_one] at hg; exact absurd hg hO
  · have hd : r ∣ k % r := by have := Nat.gcd_dvd_left (k % r) r; rwa [h] at this
    rcases Nat.eq_zero_or_pos (k % r) with h0 | h0
    · exact Nat.dvd_of_mod_eq_zero h0
    · have := Nat.le_of_dvd h0 hd
      have := Nat.mod_lt k (show r > 0 by have := pr.1; omega)
      omega

/-- Doubling j p with y = 0 (y + y = 0): 2 j p = O. -/
theorem dbl_O {j : Nat} {x y : α} (hj : smul F a p j = .P x y) (h : y + y = 0) :
    smul F a p (j + j) = .O := by
  rw [smul_add F a b hE p hp, hj, add_opp F a rfl h]

/-- The chord of i p and j p with equal x: (i + j) p = O, or i p = j p. -/
theorem chord_O {i j : Nat} {x1 y1 x2 y2 : α} (hi : smul F a p i = .P x1 y1) (hj : smul F a p j = .P x2 y2)
    (e : x1 = x2) : smul F a p (i + j) = .O ∨ smul F a p i = smul F a p j := by
  have oi := smul_on F a b p hp i
  have oj := smul_on F a b p hp j
  rw [hi] at oi; rw [hj] at oj
  rcases same_x F a b oi oj e.symm with h | h
  · right; rw [hi, hj, h]
  · left
    rw [smul_add F a b hE p hp, hi, hj, h]
    exact add_neg F a _

/-- i p = j p with i < j: (j - i) p = O. -/
theorem sub_O {i j : Nat} (hij : i < j) (h : smul F a p i = smul F a p j) : smul F a p (j - i) = .O := by
  apply add_id F a b hE (smul F a p i) _ (smul_on F a b p hp i) (smul_on F a b p hp _)
  rw [← smul_add F a b hE p hp, Nat.add_sub_cancel' (Nat.le_of_lt hij), h]

end

end Hyperdrive.PrecompileProof.EcGroup

namespace Hyperdrive.PrecompileProof.EcScalar.Bn

open Hyperdrive.PrecompileProof
open EcGroup Circuit Circuits.Bn254 BnRef BnTower

noncomputable section

theorem R_big : 16 < Guards.R := by decide

/-- `g1_dbl4_add` succeeds when its four doublings and its chord do. -/
theorem g1_dbl4_add_ok' (x y qx qy : Fp) (h4 : (g1_dbl4 x y).ok)
    (ha : (g1_add (g1_dbl4 x y).out.1 (g1_dbl4 x y).out.2 qx qy).ok) : (g1_dbl4_add x y qx qy).ok := by
  obtain ⟨a, b, c, d⟩ := h4
  exact ⟨a, b, c, d, ha⟩

section
variable (x y : Fp) (hP : On x y) (hR : smul F 0 (.P x y) Guards.R = .O)
include hP hR

theorem ord (k : Nat) (hk : smul F 0 (.P x y) k = .O) : Guards.R ∣ k :=
  ord_dvd F 0 3 bnEll _ hP Guards.R_prime (by simp) hR k hk

/-- Doubling j P, 0 < 2 j < r, succeeds. -/
theorem dbl_ok {j : Nat} (hj0 : 0 < j) (hj : j + j < Guards.R) {px py : Fp}
    (e : smul F 0 (.P x y) j = .P px py) : (g1_dbl px py).ok := by
  rw [g1_dbl_ok]
  intro h
  have := Nat.le_of_dvd (by omega) (ord x y hP hR _ (dbl_O F 0 3 bnEll _ hP e h))
  omega

/-- i P and j P, 0 < i < j, i + j < r, have different x. -/
theorem x_ne {i j : Nat} (h0 : 0 < i) (hij : i < j) (hs : i + j < Guards.R) {px py qx qy : Fp}
    (ei : smul F 0 (.P x y) i = .P px py) (ej : smul F 0 (.P x y) j = .P qx qy) : px ≠ qx := by
  intro e
  rcases chord_O F 0 3 bnEll _ hP ei ej e with h | h
  · have := Nat.le_of_dvd (by omega) (ord x y hP hR _ h); omega
  · have := Nat.le_of_dvd (by omega) (ord x y hP hR _ (sub_O F 0 3 bnEll _ hP hij h)); omega

omit hP hR in
theorem add_ok_of_ne {px py qx qy : Fp} (h : px ≠ qx) : (g1_add px py qx qy).ok ∧ (g1_add qx qy px py).ok := by
  rw [g1_add_ok, g1_add_ok]
  exact ⟨fun e => h (sub_zero_of F e).symm, fun e => h (sub_zero_of F e)⟩

/-- The table's circuits succeed. -/
theorem tab_ok : ∀ n, n ≤ 13 → (tab x y n).ok
  | 0, _ => dbl_ok x y hP hR (j := 1) (by decide) (by decide) (smul_one F 0 _)
  | n + 1, hn => by
    have h0 := tab_ok n (by omega)
    obtain ⟨_, hj⟩ := tab_spec x y hP n h0
    refine ⟨h0, ?_⟩
    have e := hj (n + 2) (by omega) (by omega)
    have := x_ne x y hP hR (i := 1) (j := n + 2) (by decide) (by omega) (by have := R_big; omega)
      (smul_one F 0 _) e.symm
    exact (add_ok_of_ne this).2

theorem dbl4_ok {v : Nat} (hv : 0 < v) (hb : 16 * v < Guards.R) (tx ty : Fp)
    (hr : EcGroup.Pt.P tx ty = smul F 0 (.P x y) v) : (g1_dbl4 tx ty).ok := by
  have h1 : (dbl1 (tx, ty)).ok := dbl_ok x y hP hR (j := v) hv (by omega) hr.symm
  have s1 := dbl1_smul (.P x y) hP (tx, ty) v hr h1
  have h2 : (dbl1 (dbl1 (tx, ty)).out).ok := dbl_ok x y hP hR (j := v + v) (by omega) (by omega) s1.symm
  have s2 := dbl1_smul (.P x y) hP _ _ s1 h2
  have h3 : (dbl1 (dbl1 (dbl1 (tx, ty)).out).out).ok :=
    dbl_ok x y hP hR (j := v + v + (v + v)) (by omega) (by omega) s2.symm
  have s3 := dbl1_smul (.P x y) hP _ _ s2 h3
  have h4 : (dbl1 (dbl1 (dbl1 (dbl1 (tx, ty)).out).out).out).ok :=
    dbl_ok x y hP hR (j := v + v + (v + v) + (v + v + (v + v))) (by omega) (by omega) s3.symm
  rw [(g1_dbl4_comp tx ty).2]
  exact ⟨h1, h2, h3, h4⟩

theorem fold_ok' (t : List (Fp × Fp))
    (ht : ∀ d, 0 < d → d < 16 → EcGroup.Pt.P (t.getD d (0, 0)).1 (t.getD d (0, 0)).2 = smul F 0 (.P x y) d)
    (N : Nat) (hN : N < Guards.R) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < 16) → ∀ (acc : Circ (Option (Fp × Fp))) (st : Option Nat) (v : Nat),
    Rel (.P x y) acc.out st → acc.ok → st = (if v = 0 then none else some v) →
    16 ^ ds.length * v + Guards.val ds ≤ N → (ds.foldl (step t) acc).ok
  | [], _, _, _, _, _, hok, _, _ => hok
  | d :: ds, hds, acc, st, v, hr, hok, hst, hb => by
    have hd := hds d (List.mem_cons_self ..)
    have ev : Guards.val (d :: ds) = 16 ^ ds.length * d + Guards.val ds := by
      simp only [Guards.val, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
      rw [Guards.foldl_val]; rfl
    have ep : 16 ^ (d :: ds).length * v = 16 ^ ds.length * (16 * v) := by
      simp only [List.length_cons, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_comm 16 v]
    rw [ev, ep] at hb
    have hb' : 16 ^ ds.length * (16 * v + d) + Guards.val ds ≤ N := by rw [Nat.mul_add]; omega
    have hpos : 1 ≤ 16 ^ ds.length := Nat.pow_pos (by decide)
    have hsm : 16 * v + d ≤ N :=
      Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ hpos) (Nat.le_add_right _ _)) hb'
    have sok : (step t acc d).ok := by
      unfold step
      split
      · split <;> exact hok
      · rename_i tx ty e
        rw [e] at hr
        cases st with
        | none => exact hr.elim
        | some k =>
          have hk : k = v ∧ v ≠ 0 := by
            by_cases v0 : v = 0
            · rw [if_pos v0] at hst; cases hst
            · rw [if_neg v0] at hst; cases hst; exact ⟨rfl, v0⟩
          obtain ⟨rfl, v0⟩ := hk
          have hr' : EcGroup.Pt.P tx ty = smul F 0 (.P x y) k := hr
          have h4 := dbl4_ok x y hP hR (Nat.pos_of_ne_zero v0) (by omega) tx ty hr'
          split
          · exact ⟨hok, h4⟩
          · rename_i d0
            refine ⟨hok, g1_dbl4_add_ok' _ _ _ _ h4 ?_⟩
            have s4 := dbl4_smul (.P x y) hP tx ty k hr' h4
            have q := ht d (Nat.pos_of_ne_zero d0) hd
            have := x_ne x y hP hR (i := d) (j := 16 * k) (Nat.pos_of_ne_zero d0) (by omega) (by omega)
              q.symm s4.symm
            exact (add_ok_of_ne this).2
    have srel := step_rel (.P x y) hP t ht acc st d hd hr sok
    refine fold_ok' t ht N hN ds (fun e he => hds e (List.mem_cons_of_mem _ he)) _ _ (16 * v + d) srel sok ?_ hb'
    by_cases v0 : v = 0
    · subst v0; rw [if_pos rfl] at hst; subst hst
      by_cases d0 : d = 0
      · subst d0; simp [Guards.stepM]
      · simp [Guards.stepM, d0]
    · rw [if_neg v0] at hst; subst hst
      simp [Guards.stepM]; omega

/-- ecMul's window loop never meets an exceptional step: for P on
y^2 = x^3 + 3 with r P = O, every circuit of `g1_smul`
succeeds. -/
theorem g1smul_ok (s : Nat) : (run x y s).ok := by
  have hl : s % Guards.R < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨_, hdig, hval⟩ := Guards.nibbles_eq _ hl
  have tok := tab_ok x y hP hR 13 (Nat.le_refl _)
  obtain ⟨_, ht⟩ := tab_spec x y hP 13 tok
  exact fold_ok' x y hP hR _ (fun d d0 d16 => ht d d0 (by omega)) (s % Guards.R) (Nat.mod_lt _ (by decide)) _ hdig
    ⟨(tab x y 13).ok, none⟩ none 0 trivial tok (by simp) (by rw [hval]; simp)

/-- `g1_smul` computes (s mod r) P for every P on y^2 = x^3 + 3 with
r P = O and s mod r != 0, with no condition on its circuits. -/
theorem g1smul_total (s : Nat) (hs : s % Guards.R ≠ 0) :
    (run x y s).ok ∧ EcGroup.Pt.P (run x y s).out.1 (run x y s).out.2 = smul F 0 (.P x y) (s % Guards.R) :=
  ⟨g1smul_ok x y hP hR s, g1smul_eq x y hP s hs (g1smul_ok x y hP hR s)⟩

end

end

end Hyperdrive.PrecompileProof.EcScalar.Bn

namespace Hyperdrive.PrecompileProof.EcStraus

open Hyperdrive.PrecompileProof
open Circuit Circuits.Ecdsa

noncomputable section

open Classical

/-- How ecrecover and P256VERIFY use `k1_mul2` / `r1_mul2`
(rt/precompile.cairo): `Some p` from the circuit loop is the key;
`None` (a circuit met an exceptional step, so a `?` returned None, or
u1 = u2 = 0) takes the syscall path `fb`, g.mul(u1) + q.mul(u2). -/
def sel {n : Nat} (r : Circ (Option (G1 (Fin n)))) (fb : EcGroup.Pt (Fin n)) : EcGroup.Pt (Fin n) :=
  if r.ok then (match r.out with | some p => toP p | none => fb) else fb

/-- ecrecover's key is u1 G + u2 Q for every input: the circuit loop's
result when it has one, otherwise the syscalls' (trusted to compute
u1 G + u2 Q). -/
theorem k1_sel (q : G1 K1) (hq : EcGroup.OnC (0 : K1) 7 (toP q)) (u1 u2 : Nat)
    (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (fb : EcGroup.Pt K1)
    (hfb : fb = lin k1F 0 (toP (k1Gt.getD 0 q)) (toP q) u1 u2) :
    sel (run k1C k1Gt u1 u2 q) fb = lin k1F 0 (toP (k1Gt.getD 0 q)) (toP q) u1 u2 := by
  unfold sel
  split
  · rename_i h
    cases ho : (run k1C k1Gt u1 u2 q).out with
    | none => exact hfb
    | some p => exact (k1_mul2_eq q hq u1 u2 hu1 hu2 h).1 p ho
  · exact hfb

/-- P256VERIFY's sum is u1 G + u2 Q for every input, in the same way. -/
theorem r1_sel (q : G1 R1) (hq : EcGroup.OnC EcdsaCurve.r1A r1B (toP q)) (u1 u2 : Nat)
    (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (fb : EcGroup.Pt R1)
    (hfb : fb = lin r1F EcdsaCurve.r1A (toP (r1Gt.getD 0 q)) (toP q) u1 u2) :
    sel (run r1C r1Gt u1 u2 q) fb = lin r1F EcdsaCurve.r1A (toP (r1Gt.getD 0 q)) (toP q) u1 u2 := by
  unfold sel
  split
  · rename_i h
    cases ho : (run r1C r1Gt u1 u2 q).out with
    | none => exact hfb
    | some p => exact (r1_mul2_eq q hq u1 u2 hu1 hu2 h).1 p ho
  · exact hfb

end

end Hyperdrive.PrecompileProof.EcStraus
