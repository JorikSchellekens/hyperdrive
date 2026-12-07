import Hyperdrive.Precompiles.ProvedMode
import Hyperdrive.Precompiles.EcCount
import Hyperdrive.Precompiles.GroupPrimes
import Hyperdrive.Precompiles.FinalFrob

/-!
# bn254 G2: the default `in_subgroup` is [r] q = O

`inSubgroup_iff`: the default check (El Housni-Guillevic-Piellard 2022,
`inSubgroup_spec`) is true exactly when r q = O, with no cited theorem.

The group of the twist E2 over Fp2, from certificates (EcCount.lean):

1. P (x = u) has order N = r (2 p - r) = 10069 5864401 1875725156269 L2 r
   (`orderP`, prime factors by Pocklington in GroupPrimes.lean and
   Prime.lean). E2 has at most 2 p^2 + 1 < 3 N points (the point codes
   of `EcCount.codeE`), so for every R one of R, 2 R is a multiple of P
   (`EcCount.gen1` with m = 3) and 2 R always is (`two_mult`).
2. psi P = [lam] P (computed), so psi is [lam] on <P>.
3. The check is f(q) = O for the additive map f = [x + 1] + psi [x] +
   psi^2 [x] - psi^3 [2 x]; on <P> it is [c] with gcd(c, N) = r.
4. E2 has no point of order 2: -b is not a cube in Fp2, as
   (-b)^((p^2 - 1) / 3) != 1 (computed) while z^(p^2 - 1) = 1 for z != 0
   (`FinalFrob.f2_pow_p`: z^p = conj z).

Then f(q) = O gives c (2 q) = O, so r (2 q) = O and r q = O (4). And
r q = O gives c (2 q) = 2 f(q) = O and r f(q) = O, so f(q) = O (r odd).
When r q = O the circuits never fail: `g2_xmul` meets only multiples
k q, 0 < k <= x < r, and `g2_check`'s chords join k q and k' q with
k != +-k' mod r, psi acting as [lam mod r] on order-r points
(`psi_r`).
-/

namespace Hyperdrive.PrecompileProof.G2SubBn

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bn254 EcModule EcGroup EcCount Prime BnRef
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

instance : IntModule G := intModule assocT

/-! ## The points -/

/-- P, a generator of E2: x = u. -/
def Px : F2 Fp := cst2 (0x0,
  0x1)
def Py : F2 Fp := cst2 (0xcf32d3c49a2cb8a092f24ec3201e68dc299b6216e6321ee60573e3a7f596ea8,
  0x7bca656753ef8cbee60335acbffe3def91636952d4ab9eb0b839c7f3566c0e2)
theorem P_on : OnC (0 : F2 Fp) bT (.P Px Py) := by
  show Py * Py = Px * Px * Px + 0 * Px + bT; decide +kernel
abbrev gP : G := mkP F2fld bT Px Py P_on

/-- U = [L2 r] P. -/
def Ux : F2 Fp := cst2 (0xcde85fc6c77bfadfd89f92934349316b817fff8f3322ee7d174b94e04911813,
  0x18426edaf9417f945ef16ad9e609f3440cb9e188eb4e5712c18bf296e726bcdd)
def Uy : F2 Fp := cst2 (0x430803de8c2005a0307f3f3b4892f0e0326638ce2d8da4b20f4272531d3d95f,
  0x2310900990ce42e8003076a150d5bed076348874dbc9681da4c95c0cbc1d2477)
theorem U_on : OnC (0 : F2 Fp) bT (.P Ux Uy) := by
  show Uy * Uy = Ux * Ux * Ux + 0 * Ux + bT; decide +kernel
abbrev gU : G := mkP F2fld bT Ux Uy U_on

/-- V = [s] P. -/
def Vx : F2 Fp := cst2 (0x1cd34ba1a377e26822901ab20bb339c809776a707a669fea0e49235d2c90b207,
  0x16235b4edb69c62fa9646a4458cce2e9fd911ee7af7f6847e5a314805fe9456f)
def Vy : F2 Fp := cst2 (0x1c1e43c8ca66bd3a6ed09acaa4ae8eef4c0746dc983080763c7ee5f48b5e8f2d,
  0x1d1256795eebabbf52182e09e059cd5a3291696ca0d7fea071d0dc5b9c56aaf4)
theorem V_on : OnC (0 : F2 Fp) bT (.P Vx Vy) := by
  show Vy * Vy = Vx * Vx * Vx + 0 * Vx + bT; decide +kernel
abbrev gV : G := mkP F2fld bT Vx Vy V_on

/-! ## The order of P -/

abbrev rr : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617
abbrev L2 : Nat := 197620364512881247228717050342013327560683201906968909
abbrev sN : Nat := 10069 * 5864401 * 1875725156269

def qs : List Nat := [10069, 5864401, 1875725156269, L2, rr]

theorem qs_prime : ∀ q ∈ qs, IsPrime q :=
  all_cons pr_10069 (all_cons pr_5864401 (all_cons pr_1875725156269 (all_cons bn254_h2_prime
    (all_cons bn254_r_prime all_nil))))

theorem hU : (L2 * rr) • gP = gU :=
  nsmulJ_pt F2fld bT ellT P_on U_on 431 _ (by decide +kernel) (by decide +kernel)
theorem hV : sN • gP = gV :=
  nsmulJ_pt F2fld bT ellT P_on V_on 77 _ (by decide +kernel) (by decide +kernel)
theorem hsU : sN • gU = 0 :=
  nsmulJ_O F2fld bT ellT U_on 77 _ (by decide +kernel) (by decide +kernel)
theorem hU1 : (sN / 10069) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 77 _ (by decide +kernel) (by decide +kernel)
theorem hU2 : (sN / 5864401) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 77 _ (by decide +kernel) (by decide +kernel)
theorem hU3 : (sN / 1875725156269) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 77 _ (by decide +kernel) (by decide +kernel)
theorem hLV : L2 • gV ≠ 0 :=
  nsmulJ_ne F2fld bT ellT V_on 178 _ (by decide +kernel) (by decide +kernel)
theorem hrV : rr • gV ≠ 0 :=
  nsmulJ_ne F2fld bT ellT V_on 254 _ (by decide +kernel) (by decide +kernel)

theorem orderP : Order gP (Prime.prod qs) := by
  apply order_of_cert gP qs qs_prime
  · rw [show Prime.prod qs = sN * (L2 * rr) by decide +kernel, mul_nsmul, hU, hsU]
  · intro q hq
    simp only [qs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [show Prime.prod qs / 10069 = sN / 10069 * (L2 * rr) by decide +kernel, mul_nsmul, hU]; exact hU1
    · rw [show Prime.prod qs / 5864401 = sN / 5864401 * (L2 * rr) by decide +kernel, mul_nsmul, hU]; exact hU2
    · rw [show Prime.prod qs / 1875725156269 = sN / 1875725156269 * (L2 * rr) by decide +kernel, mul_nsmul, hU]
      exact hU3
    · rw [show Prime.prod qs / L2 = rr * sN by decide +kernel, mul_nsmul, hV]; exact hrV
    · rw [show Prime.prod qs / rr = L2 * sN by decide +kernel, mul_nsmul, hV]; exact hLV

/-- For every R, 2 R is a multiple of P. -/
theorem two_mult (R : G) : ∃ k : Nat, 2 • R = k • gP := by
  obtain ⟨j, j0, j3, k, hk⟩ := gen1 (codeE F2fld bT enc2 (bnP * bnP)) (2 * (bnP * bnP) + 1)
    (codeE_inj F2fld bT enc2 _ enc2_lt enc2_inj) (codeE_lt F2fld bT enc2 _ enc2_lt) orderP 3
    (by decide +kernel) R
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [one_nsmul] at hk
    exact ⟨2 * k, by rw [hk, mul_nsmul]⟩
  · exact ⟨k, hk⟩

/-! ## psi on <P> -/

theorem psiE_zero : psiE (0 : G) = 0 := rfl

theorem psiE_nsmul (p : G) : ∀ n : Nat, psiE (n • p) = n • psiE p
  | 0 => by rw [zero_nsmul, zero_nsmul]; rfl
  | n + 1 => by rw [add_one_nsmul, add_one_nsmul, psiE_add, psiE_nsmul p n]

/-- lam: psi P = [lam] P. -/
abbrev lam : Nat :=
  287457105609973705413735949925891179998572849537316190965553840838426151215824331271088064391342496698406609565003789524066463657087527623491112425449299

theorem hpsi : lam • gP = psiE gP :=
  nsmulJ_pt F2fld bT ellT P_on (psiE gP).2 507 _ (by decide +kernel) (by decide +kernel)

theorem nsmul_comm' (m n : Nat) (P : G) : m • (n • P) = n • (m • P) := by
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]

theorem psi_mult (k : Nat) : psiE (k • gP) = (k * lam) • gP := by
  rw [psiE_nsmul, ← hpsi, mul_nsmul]

/-! ## The check as an additive map -/

/-- g (a + b) = g a + g b. -/
def Hom (g : G → G) : Prop := ∀ a b, g (a + b) = g a + g b

theorem hom_zero {g : G → G} (h : Hom g) : g 0 = 0 := by
  have e := h 0 0
  rw [add_zero] at e
  have : g 0 + g 0 = g 0 + 0 := by rw [← e, add_zero]
  exact (add_right_inj _ _ _).1 this

theorem hom_nsmul {g : G → G} (h : Hom g) (a : G) : ∀ n : Nat, g (n • a) = n • g a
  | 0 => by rw [zero_nsmul, zero_nsmul, hom_zero h]
  | n + 1 => by rw [add_one_nsmul, add_one_nsmul, h, hom_nsmul h a n]

theorem add4 (a b c d : G) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm b, ← add_assoc]

theorem hom_add {g h : G → G} (hg : Hom g) (hh : Hom h) : Hom (fun a => g a + h a) := by
  intro a b; simp only []; rw [hg, hh, add4]

theorem hom_comp {g h : G → G} (hg : Hom g) (hh : Hom h) : Hom (fun a => g (h a)) := by
  intro a b; simp only []; rw [hh, hg]

theorem hom_neg {g : G → G} (hg : Hom g) : Hom (fun a => -(g a)) := by
  intro a b; simp only []; rw [hg, AddCommGroup.neg_add]

theorem hom_id : Hom (fun a : G => a) := fun _ _ => rfl

theorem hom_psi : Hom psiE := psiE_add

theorem hom_smul (n : Nat) : Hom (fun a : G => n • a) := fun a b => nsmul_add n a b

/-- The check: ((x q + q) + psi(x q)) + psi^2(x q) - psi^3(x q + x q). -/
def fc (R : G) : G :=
  ((X • R + R) + psiE (X • R)) + psiE (psiE (X • R)) + -(psiE (psiE (psiE (X • R + X • R))))

theorem fc_hom : Hom fc :=
  hom_add (hom_add (hom_add (hom_add (hom_smul X) hom_id) (hom_comp hom_psi (hom_smul X)))
    (hom_comp hom_psi (hom_comp hom_psi (hom_smul X))))
    (hom_neg (hom_comp hom_psi (hom_comp hom_psi (hom_comp hom_psi (hom_add (hom_smul X) (hom_smul X))))))

/-- c, with f P = [c] P. -/
abbrev cF : Nat :=
  ((X + 1 + X * lam) + X * lam * lam) + (Prime.prod qs - (X + X) * lam * lam * lam % Prime.prod qs)

theorem fc_P : fc gP = cF • gP := by
  unfold fc
  rw [← add_nsmul X X]
  simp only [psi_mult]
  rw [neg_mult (Prime.prod_pos qs_prime) orderP.kill, (add_one_nsmul X gP).symm,
    ← add_nsmul, ← add_nsmul, ← add_nsmul]

theorem fc_mult (k : Nat) : fc (k • gP) = cF • (k • gP) := by
  rw [hom_nsmul fc_hom, fc_P, nsmul_comm']

theorem cF_gcd : Nat.gcd cF (Prime.prod qs) = rr := by decide +kernel
theorem rr_dvd_cF : rr ∣ cF := ⟨cF / rr, by decide +kernel⟩

/-! ## No point of order 2 -/

theorem bnP_prime' : IsPrime bnP := bn254_p_prime

theorem pow_mul_ (a : F2 Fp) (m : Nat) : ∀ k, a ^ (m * k) = (a ^ m) ^ k
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | k + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul_ a m k, Semiring.pow_succ]

theorem fermat2 (z : F2 Fp) : z ^ (bnP * bnP) = z := by
  rw [pow_mul_ z bnP bnP, FinalFrob.f2_pow_p bnP_prime' bnP_mod4, FinalFrob.f2_pow_p bnP_prime' bnP_mod4,
    FinalFrob.conj_conj2]

abbrev e3 : Nat := (bnP * bnP - 1) / 3

theorem noncube_cert : Tower.F2.pow (-bT) 508 e3 ≠ 1 := by decide +kernel

theorem noncube (z : F2 Fp) : z * z * z ≠ -bT := by
  intro h
  have hz : z ≠ 0 := by
    intro e; subst e
    have : bT = 0 := by
      have h' : -bT = 0 := by rw [← h]; ring_eq
      have e : bT = -(-bT) := by ring_eq
      rw [e, h']; ring_eq
    exact absurd this (by decide +kernel)
  have hp : (-bT) ^ e3 ≠ 1 := by
    rw [← FinalFrob.f2pow_eq (-bT) 508 e3 (by decide +kernel)]; exact noncube_cert
  apply hp
  rw [← h]
  have e1 : (z * z * z) ^ e3 = z ^ (e3 + e3 + e3) := by
    rw [CommSemiring.mul_pow, CommSemiring.mul_pow, Semiring.pow_add, Semiring.pow_add]
  rw [e1, show e3 + e3 + e3 = bnP * bnP - 1 by decide +kernel]
  have e2 : z ^ (bnP * bnP - 1) * z = 1 * z := by
    rw [← Semiring.pow_succ, show bnP * bnP - 1 + 1 = bnP * bnP by decide +kernel, fermat2, Semiring.one_mul]
  have e3' : (z ^ (bnP * bnP - 1) - 1) * z = 0 := by
    have e4 : (z ^ (bnP * bnP - 1) - 1) * z = z ^ (bnP * bnP - 1) * z - 1 * z := by ring_eq
    rw [e4, e2]; ring_eq
  exact Ring.sub_eq_zero_iff (no_zero_div F2fld e3' hz)

theorem no_two (W : G) (h : 2 • W = 0) : W = 0 := by
  obtain ⟨w, hw⟩ := W
  cases w with
  | O => rfl
  | P x y =>
    exfalso
    have h2 : (2 • (⟨.P x y, hw⟩ : G)).1 = add F2fld 0 (.P x y) (.P x y) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, add_nsmul, one_nsmul]; rfl
    have hO := congrArg Subtype.val h
    rw [h2] at hO
    by_cases hy : y + y = 0
    · have y0 : y = 0 := by
        have : y * 2 = 0 := by rw [← hy]; ring_eq
        exact no_zero_div F2fld this two_ne
      have hc : y * y = x * x * x + 0 * x + bT := hw
      rw [y0] at hc
      apply noncube x
      have : x * x * x = (x * x * x + 0 * x + bT) - bT := by ring_eq
      rw [this, ← hc]; ring_eq
    · rw [add_dbl F2fld 0 rfl hy] at hO
      cases hO

/-! ## psi on the order-r points, and the equivalence -/

theorem nsmul_neg' (n : Nat) (a : G) : n • (-a) = -(n • a) := by
  apply eq_neg_of_add
  rw [← nsmul_add, add_neg_cancel, nsmul_zero]

theorem gcd2 : Nat.gcd 2 rr = 1 := by decide +kernel

/-- From 2 D = O and r D = O: D = O. -/
theorem kill_2r {D : G} (h2 : 2 • D = 0) (hr : rr • D = 0) : D = 0 := by
  have := nsmul_gcd 2 rr h2 hr
  rwa [gcd2, one_nsmul] at this

theorem psi_r (Q : G) (hr : rr • Q = 0) : psiE Q = lam • Q := by
  obtain ⟨k, hk⟩ := two_mult Q
  have d2 : 2 • (psiE Q + -(lam • Q)) = 0 := by
    rw [nsmul_add, nsmul_neg', ← psiE_nsmul, hk, psi_mult, nsmul_comm' 2 lam, hk, ← mul_nsmul, Nat.mul_comm,
      add_neg_cancel]
  have dr : rr • (psiE Q + -(lam • Q)) = 0 := by
    rw [nsmul_add, nsmul_neg', ← psiE_nsmul, hr, nsmul_comm', hr, nsmul_zero, psiE_zero, add_neg_cancel]
  have e := kill_2r d2 dr
  have : psiE Q = psiE Q + -(lam • Q) + lam • Q := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [this, e, zero_add]

theorem NN_kill (k : Nat) : Prime.prod qs • (k • gP) = 0 := by
  rw [nsmul_comm', orderP.kill, nsmul_zero]

theorem fc_imp (Q : G) (h : fc Q = 0) : rr • Q = 0 := by
  obtain ⟨k, hk⟩ := two_mult Q
  have hc : cF • (2 • Q) = 0 := by rw [hk, ← fc_mult, ← hk, hom_nsmul fc_hom, h, nsmul_zero]
  have hN : Prime.prod qs • (2 • Q) = 0 := by rw [hk]; exact NN_kill k
  have h2 := (smul_gcd_iff hN cF_gcd).1 hc
  apply no_two
  rw [nsmul_comm']; exact h2

theorem fc_of (Q : G) (hr : rr • Q = 0) : fc Q = 0 := by
  obtain ⟨k, hk⟩ := two_mult Q
  have h2 : 2 • fc Q = 0 := by
    rw [← hom_nsmul fc_hom, hk, fc_mult, ← hk]
    exact nsmul_dvd (by rw [nsmul_comm', hr, nsmul_zero]) rr_dvd_cF
  have hr' : rr • fc Q = 0 := by rw [← hom_nsmul fc_hom, hr, hom_zero fc_hom]
  exact kill_2r h2 hr'

theorem fc_iff (Q : G) :
    ((X • Q + Q) + psiE (X • Q)) + psiE (psiE (X • Q)) = psiE (psiE (psiE (X • Q + X • Q))) ↔ rr • Q = 0 := by
  constructor
  · intro e; apply fc_imp; unfold fc; rw [e, add_neg_cancel]
  · intro hr
    have e := fc_of Q hr
    unfold fc at e
    have h1 := congrArg (fun z => -z) (eq_neg_of_add e)
    simp only [AddCommGroup.neg_neg] at h1
    exact h1.symm

/-! ## The circuits never fail on a point of order r -/

/-- No multiple k q with 0 < k <= K is O. -/
def NoSmall (Q : G) (K : Nat) : Prop := ∀ k, 0 < k → k ≤ K → k • Q ≠ 0

/-- t is m Q, m >= 1. -/
def RM (Q : G) (m : Nat) (t : G2 Fp) : Prop := pt t = (m • Q).1 ∧ 1 ≤ m

theorem norm_of_ne' {v : F2 Fp} (h : v ≠ 0) : norm2 v ≠ 0 := norm_ne_zero bn254_p_prime bnP_mod4 neg_one_ne v h

theorem tan_ok_of {t : G2 Fp} {A : G} (ht : pt t = A.1) (h : A + A ≠ 0) : TanOk t := by
  apply norm_of_ne'
  intro e
  apply h
  apply EcModule.ext
  show add F2fld 0 A.1 A.1 = .O
  rw [← ht]
  exact add_opp F2fld 0 rfl e

theorem chd_ok_of {t q : G2 Fp} {A B : G} (ht : pt t = A.1) (hq : pt q = B.1) (h1 : A ≠ B) (h2 : A + B ≠ 0) :
    ChOk t q := by
  apply norm_of_ne'
  intro e
  have ex : t.x = q.x := (Ring.sub_eq_zero_iff e).symm
  have hA : OnC (0 : F2 Fp) bT (pt t) := by rw [ht]; exact A.2
  have hB : OnC (0 : F2 Fp) bT (pt q) := by rw [hq]; exact B.2
  by_cases hy : t.y + q.y = 0
  · apply h2
    apply EcModule.ext
    show add F2fld 0 A.1 B.1 = .O
    rw [← ht, ← hq]
    exact add_opp F2fld 0 ex hy
  · apply h1
    apply EcModule.ext
    rw [← ht, ← hq]
    show Pt.P t.x t.y = Pt.P q.x q.y
    rw [ex, dbl_y F2fld 0 bT hA hB ex hy]

/-- The numeric chain with a bound: a step fails past x. -/
def bnd (f : Nat → Nat) (m : Nat) : Option Nat := if f m ≤ X then some (f m) else none

theorem bnd_some {f : Nat → Nat} {m m' : Nat} (h : bnd f m = some m') : f m = m' ∧ f m ≤ X := by
  unfold bnd at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

section Tot
variable {Q : G} (hK : NoSmall Q X)
include hK

theorem tan_step {m : Nat} {t : G2 Fp} (hr : RM Q m t) (hm : 2 * m ≤ X) : TanOk t ∧ RM Q (2 * m) (tan t) := by
  have ok : TanOk t := tan_ok_of hr.1 (by
    rw [← add_nsmul, ← Nat.two_mul]; exact hK _ (by have := hr.2; omega) hm)
  refine ⟨ok, ?_, by have := hr.2; omega⟩
  rw [← tan_add t ok, hr.1, Nat.two_mul, add_nsmul]
  rfl

theorem chd_step {m : Nat} {t q : G2 Fp} (hr : RM Q m t) (hq : pt q = Q.1) (h2 : 2 ≤ m) (hm : m + 1 ≤ X) :
    ChOk t q ∧ RM Q (m + 1) (chd t q) := by
  have ok : ChOk t q := chd_ok_of (B := Q) hr.1 hq
    (fun e => hK (m - 1) (by omega) (by omega) (sub_nsmul_zero (by omega) (e.trans (one_nsmul Q).symm).symm))
    (by rw [← add_one_nsmul]; exact hK _ (by omega) hm)
  refine ⟨ok, ?_, by omega⟩
  rw [← chd_add t q ok, hr.1, hq, add_one_nsmul]
  rfl

theorem d1_tot : BlsG2.Sim (fun m t => RM Q m t) (bnd (2 * ·)) (fun t => BlsG2.opt (g2_d1 t)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr hm
  exact ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g2_d1_ok]; exact o1), g2_d1_out], r1⟩

theorem d1a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (bnd (2 * · + 1)) (fun t => BlsG2.opt (g2_d1a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := chd_step hK r1 hq (by have := hr.2; omega) hm
  exact ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g2_d1a_ok]; exact ⟨o1, o2⟩), g2_d1a_out], r2⟩

theorem d2a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (bnd (4 * · + 1)) (fun t => BlsG2.opt (g2_d2a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := chd_step hK r2 hq (by have := hr.2; omega) (by omega)
  refine ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g2_d2a_ok]; exact ⟨o1, o2, o3⟩), g2_d2a_out], ?_⟩
  rwa [show 2 * (2 * m) = 4 * m by omega] at r3

theorem d3a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (bnd (8 * · + 1)) (fun t => BlsG2.opt (g2_d3a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := chd_step hK r3 hq (by have := hr.2; omega) (by omega)
  refine ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g2_d3a_ok]; exact ⟨o1, o2, o3, o4⟩), g2_d3a_out], ?_⟩
  rwa [show 2 * (2 * (2 * m)) = 8 * m by omega] at r4

theorem d4a_tot (q : G2 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (bnd (16 * · + 1)) (fun t => BlsG2.opt (g2_d4a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := tan_step hK r3 (by omega)
  obtain ⟨o5, r5⟩ := chd_step hK r4 hq (by have := hr.2; omega) (by omega)
  refine ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g2_d4a_ok]; exact ⟨o1, o2, o3, o4, o5⟩), g2_d4a_out], ?_⟩
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at r5

end Tot

theorem chainB_x : chain (bnd (2 * ·)) (bnd (2 * · + 1)) (bnd (4 * · + 1)) (bnd (8 * · + 1)) (bnd (16 * · + 1))
    xRuns 1 = some X := by
  decide +kernel

theorem order_r {Q : G} (hQ : Q ≠ 0) (hr : rr • Q = 0) : Order Q (Prime.prod [rr]) :=
  order_of_cert Q [rr] (all_cons bn254_r_prime all_nil) (by
    rw [show Prime.prod [rr] = rr by decide]; exact hr) (by
    intro l hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    subst hl
    rw [show Prime.prod [rr] / rr = 1 by decide, one_nsmul]
    exact hQ)

/-- k Q != O when r does not divide k. -/
theorem ne_zero_r {Q : G} (o : Order Q (Prime.prod [rr])) {k : Nat} (h : k % rr ≠ 0) : k • Q ≠ 0 :=
  fun e => h (Nat.mod_eq_zero_of_dvd (by have := o.dvd k e; simpa [Prime.prod] using this))

/-- i Q != j Q when r does not divide j - i. -/
theorem ne_r {Q : G} (o : Order Q (Prime.prod [rr])) {i j : Nat} (hij : i ≤ j) (h : (j - i) % rr ≠ 0) :
    i • Q ≠ j • Q :=
  fun e => ne_zero_r o h (sub_nsmul_zero hij e)

/-- mu = lam mod r. -/
abbrev mu : Nat := lam % rr

theorem chk_cert :
    (2 * X) % rr ≠ 0 ∧ (X - 1) % rr ≠ 0 ∧ (X + 1) % rr ≠ 0 ∧
    (X * mu - (X + 1)) % rr ≠ 0 ∧ (X + 1 + X * mu) % rr ≠ 0 ∧
    (X * mu * mu - (X + 1 + X * mu)) % rr ≠ 0 ∧ (X + 1 + X * mu + X * mu * mu) % rr ≠ 0 ∧
    1 ≤ X ∧ X + 1 ≤ X * mu ∧ X + 1 + X * mu ≤ X * mu * mu := by
  decide +kernel

/-- The default `in_subgroup` is true exactly when r q = O: the check of
El Housni-Guillevic-Piellard, proved equivalent to the definition. -/
theorem inSubgroup_iff (q : G2 Fp) (hq : BnTwist.OnTwist q) : inSubgroup q = true ↔ rN • mkE q hq = 0 := by
  show _ ↔ rr • mkE q hq = 0
  have hQ0 : mkE q hq ≠ 0 := fun e => by cases congrArg Subtype.val e
  cases h : g2Xmul q with
  | none =>
    rw [inSubgroup_xmul_none q h]
    constructor
    · intro e; cases e
    · intro hr
      have o := order_r hQ0 hr
      have hK : NoSmall (mkE q hq) X := fun k hk hkx e => by
        have := Nat.le_of_dvd hk (o.dvd k e); simp only [Prime.prod] at this
        have : X < rr := by decide
        omega
      have r0 : RM (mkE q hq) 1 q := ⟨by rw [one_nsmul], Nat.le_refl 1⟩
      obtain ⟨t, ht, _⟩ := chain_sim (fun m t => RM (mkE q hq) m t) (d1_tot hK) (d1a_tot hK q rfl)
        (d2a_tot hK q rfl) (d3a_tot hK q rfl) (d4a_tot hK q rfl) xRuns 1 q X r0 chainB_x
      have : g2Xmul q = some t := ht
      rw [h] at this; cases this
  | some t =>
    have ht := g2Xmul_spec q t hq h
    by_cases hc : (g2_check q t).ok
    · rw [inSubgroup_spec q hq t h hc]
      exact fc_iff _
    · rw [inSubgroup_check_fail q t h hc]
      constructor
      · intro e; cases e
      · intro hr
        exfalso
        apply hc
        have o := order_r hQ0 hr
        have cs := chk_cert
        generalize hQ : mkE q hq = Q at hr o
        have hqQ : pt q = Q.1 := by rw [← hQ]
        have htQ : pt t = (X • Q).1 := by rw [ht, ← hQ, nsmul_val]
        have hps : psiE Q = mu • Q := by rw [psi_r Q hr, nsmul_mod hr]
        have hon : EcGroup.OnC (0 : F2 Fp) bT (pt t) := by
          have htQ' := htQ
          generalize X • Q = T at htQ'
          rw [htQ']; exact T.2
        have htw : BnTwist.OnTwist t := (onC_iff t).1 hon
        have hT : mkE t htw = X • Q := EcModule.ext htQ
        have ok1 : ChOk t q := chd_ok_of htQ hqQ
          (by
            intro e
            exact ne_r o (i := 1) (j := X) cs.2.2.2.2.2.2.2.1 cs.2.1 (by rw [one_nsmul]; exact e.symm))
          (by rw [← add_one_nsmul]; exact ne_zero_r o cs.2.2.1)
        have p1 : pt (chd t q) = ((X + 1) • Q).1 := by rw [← chd_add t q ok1, htQ, hqQ, ← add_val, ← add_one_nsmul]
        have f1 : pt (frobG2 t) = ((X * mu) • Q).1 := by
          rw [← psiE_pt t htw, hT, psiE_nsmul, hps, ← mul_nsmul, Nat.mul_comm]
        have ok2 : ChOk (chd t q) (frobG2 t) := chd_ok_of p1 f1
          (ne_r o cs.2.2.2.2.2.2.2.2.1 cs.2.2.2.1)
          (by rw [← add_nsmul]; exact ne_zero_r o cs.2.2.2.2.1)
        have p2 : pt (chd (chd t q) (frobG2 t)) = ((X + 1 + X * mu) • Q).1 := by
          rw [← chd_add _ _ ok2, p1, f1, ← add_val, ← add_nsmul]
        have f2 : pt (frobG2 (frobG2 t)) = ((X * mu * mu) • Q).1 := by
          have hT2 : mkE (frobG2 t) (frob_on t htw) = (X * mu) • Q := EcModule.ext f1
          rw [← psiE_pt (frobG2 t) (frob_on t htw), hT2, psiE_nsmul, hps, ← mul_nsmul]
        have ok3 : ChOk (chd (chd t q) (frobG2 t)) (frobG2 (frobG2 t)) := chd_ok_of p2 f2
          (ne_r o cs.2.2.2.2.2.2.2.2.2 cs.2.2.2.2.2.1)
          (by rw [← add_nsmul]; exact ne_zero_r o cs.2.2.2.2.2.2.1)
        have ok4 : TanOk t := tan_ok_of htQ (by rw [← add_nsmul, ← Nat.two_mul]; exact ne_zero_r o cs.1)
        rw [g2_check_ok]
        exact ⟨ok1, ok2, ok3, ok4⟩

end

end Hyperdrive.PrecompileProof.G2SubBn
