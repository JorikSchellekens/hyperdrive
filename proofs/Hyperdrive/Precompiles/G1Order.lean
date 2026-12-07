import Hyperdrive.Precompiles.SubgroupOrder
import Hyperdrive.Precompiles.EcCount
import Hyperdrive.Precompiles.GroupPrimes

/-!
# bls12-381 G1: the default `in_g1` is [r] p = O

`in_g1` (runtime/rt/bls.cairo, Scott 2021) computes t = [|x|]([|x|] p)
with `g1_xmul` twice and checks phi(p) = -t, phi(x, y) = (BETA x, y).
`inG1_iff`: it is true exactly when r p = O, with no cited theorem.

- phi is an endomorphism of E: y^2 = x^3 + 4 over Fp with
  phi^2 + phi + 1 = 0 (`phi3`: (BETA^2 x, y) + (x, y) = (BETA x, -y)).
- phi(p) = -[x^2] p gives [x^4 - x^2 + 1] p = O, and x^4 - x^2 + 1 = r.
- Conversely the points of order r are the multiples of the generator
  G1 (E has at most 2 p + 1 < r^2 points: `EcCount.coset` with m = r),
  and phi(G1) = -[x^2] G1 (computed), so phi(p) = -[x^2] p when r p = O.
- When r p = O, `g1_xmul` never fails (its steps meet only multiples
  k p, 0 < k <= |x| < r), on p and on [|x|] p.
-/

namespace Hyperdrive.PrecompileProof.G1Bls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule EcGroup EcCount BlsRef BlsTower BlsMapRef
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

instance : IntModule G := intModule assocG

/-! ## The steps of `g1_xmul` -/

abbrev pt (t : G1 Fp) : EcGroup.Pt Fp := .P t.x t.y

theorem onC_pt (t : G1 Fp) : OnC (0 : Fp) 4 (pt t) ↔ t.y * t.y = t.x * t.x * t.x + 4 := by
  show t.y * t.y = t.x * t.x * t.x + 0 * t.x + 4 ↔ _
  rw [show t.x * t.x * t.x + 0 * t.x + 4 = t.x * t.x * t.x + 4 by ring_eq]

def tan (t : G1 Fp) : G1 Fp := Ref.fpTangent t
def chd (t q : G1 Fp) : G1 Fp := Ref.fpChord t q

def TanOk (t : G1 Fp) : Prop := t.y + t.y ≠ 0
def ChOk (t q : G1 Fp) : Prop := q.x - t.x ≠ 0

theorem g1_d1_ok' (t : G1 Fp) : (g1_d1 t).ok = TanOk t := g1_d1_ok t
theorem g1_d1_out (t : G1 Fp) : (g1_d1 t).out = tan t := by kernel_rfl

theorem g1_d1a_ok' (t q : G1 Fp) : (g1_d1a t q).ok = (t.y + t.y ≠ 0 ∧ q.x - (g1_d1 t).out.x ≠ 0) := by
  kernel_rfl
theorem g1_d4_ok' (t : G1 Fp) : (g1_d4 t).ok = (t.y + t.y ≠ 0 ∧ (g1_d1 t).out.y + (g1_d1 t).out.y ≠ 0 ∧
    (g1_d1 (g1_d1 t).out).out.y + (g1_d1 (g1_d1 t).out).out.y ≠ 0 ∧
    (g1_d1 (g1_d1 (g1_d1 t).out).out).out.y + (g1_d1 (g1_d1 (g1_d1 t).out).out).out.y ≠ 0) := by
  kernel_rfl
theorem g1_d4a_ok' (t q : G1 Fp) : (g1_d4a t q).ok = (t.y + t.y ≠ 0 ∧ (g1_d1 t).out.y + (g1_d1 t).out.y ≠ 0 ∧
    (g1_d1 (g1_d1 t).out).out.y + (g1_d1 (g1_d1 t).out).out.y ≠ 0 ∧
    (g1_d1 (g1_d1 (g1_d1 t).out).out).out.y + (g1_d1 (g1_d1 (g1_d1 t).out).out).out.y ≠ 0 ∧
    q.x - (g1_d1 (g1_d1 (g1_d1 (g1_d1 t).out).out).out).out.x ≠ 0) := by
  kernel_rfl

theorem g1_d1a_ok (t q : G1 Fp) : (g1_d1a t q).ok = (TanOk t ∧ ChOk (tan t) q) := by
  rw [g1_d1a_ok', g1_d1_out]; rfl
theorem g1_d4_ok (t : G1 Fp) :
    (g1_d4 t).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ TanOk (tan (tan (tan t)))) := by
  rw [g1_d4_ok']; simp only [g1_d1_out]; rfl
theorem g1_d4a_ok (t q : G1 Fp) :
    (g1_d4a t q).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ TanOk (tan (tan (tan t))) ∧
      ChOk (tan (tan (tan (tan t)))) q) := by
  rw [g1_d4a_ok']; simp only [g1_d1_out]; rfl

theorem g1_d0a_out (t q : G1 Fp) : (g1_d0a t q).out = chd t q := by kernel_rfl
theorem g1_d1a_out (t q : G1 Fp) : (g1_d1a t q).out = chd (tan t) q := by kernel_rfl
theorem g1_d4_out (t : G1 Fp) : (g1_d4 t).out = tan (tan (tan (tan t))) := by kernel_rfl
theorem g1_d4a_out (t q : G1 Fp) : (g1_d4a t q).out = chd (tan (tan (tan (tan t)))) q := by
  kernel_rfl

/-- A tangent step is the doubling of the law. -/
theorem tan_add (t : G1 Fp) (h : TanOk t) : add F 0 (pt t) (pt t) = pt (tan t) := by
  have hok : (g1_d1 t).ok := by rw [g1_d1_ok]; exact h
  obtain ⟨l, hl, ho⟩ := g1_d1_eq t hok
  rw [← g1_d1_out, ho]
  rw [add_dbl_of F 0 (l := l) h (by unfold Tower.Tangent1 at hl; lin_comb hl)]
  rfl

/-- A chord step is the sum of the law. -/
theorem chd_add (t q : G1 Fp) (h : ChOk t q) : add F 0 (pt t) (pt q) = pt (chd t q) := by
  have hok : (g1_d0a t q).ok := by rw [g1_d0a_ok]; exact h
  have hx : ¬ t.x = q.x := by
    intro e; apply h; rw [e]; ring_eq
  obtain ⟨l, hl, ho⟩ := g1_d0a_eq t q hok
  rw [← g1_d0a_out, ho]
  rw [add_chord_of F 0 (l := l) hx (by unfold Tower.Chord1 at hl; exact hl)]
  rfl

/-- `g1_xmul(p)`, 1:1: `t = p`, then the segments of `xsegs`. -/
def g1Xmul (p : G1 Fp) : Option (G1 Fp) :=
  BlsG2.chain (fun t => BlsG2.opt (g1_d1 t)) (fun t => BlsG2.opt (g1_d4 t)) (fun t => BlsG2.opt (g1_d1a t p))
    (fun t => BlsG2.opt (g1_d4a t p)) BlsG2.xsegs p

/-- `in_g1(p)`, 1:1: infinity is in G1; a failed chain is not; else
`g1_endo(p, t)` = (0, 0) with t = [|x|]([|x|] p). -/
def inG1 (p : Option (G1 Fp)) : Bool :=
  match p with
  | none => true
  | some p =>
    match g1Xmul p with
    | none => false
    | some t =>
      match g1Xmul t with
      | none => false
      | some t => open Classical in if (g1_endo p t).out = (0, 0) then true else false

/-! ## The chain computes [|x|] p when it succeeds -/

section Fwd
variable (Q : G)

/-- t is m Q. -/
def MulP (t : G1 Fp) (m : Nat) : Prop := pt t = (m • Q).1

theorem tan_mul {t : G1 Fp} {m : Nat} (h : TanOk t) (hr : MulP Q t m) : MulP Q (tan t) (2 * m) := by
  unfold MulP at *
  rw [← tan_add t h, hr, Nat.two_mul, add_nsmul]; rfl

theorem chd_mul {t q : G1 Fp} {m : Nat} (h : ChOk t q) (hr : MulP Q t m) (hq : pt q = Q.1) :
    MulP Q (chd t q) (m + 1) := by
  unfold MulP at *
  rw [← chd_add t q h, hr, hq, add_one_nsmul]; rfl

theorem d1_sim : BlsG2.Sim (MulP Q) (fun t => BlsG2.opt (g1_d1 t)) (fun m => some (2 * m)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g1_d1_ok'] at hok
  rw [← ho, g1_d1_out]
  exact ⟨_, rfl, tan_mul Q hok hr⟩

theorem d4_sim : BlsG2.Sim (MulP Q) (fun t => BlsG2.opt (g1_d4 t)) (fun m => some (16 * m)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g1_d4_ok] at hok
  obtain ⟨o1, o2, o3, o4⟩ := hok
  rw [← ho, g1_d4_out]
  refine ⟨_, rfl, ?_⟩
  have := tan_mul Q o4 (tan_mul Q o3 (tan_mul Q o2 (tan_mul Q o1 hr)))
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

theorem d1a_sim (q : G1 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (MulP Q) (fun t => BlsG2.opt (g1_d1a t q)) (fun m => some (2 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g1_d1a_ok] at hok
  obtain ⟨o1, o2⟩ := hok
  rw [← ho, g1_d1a_out]
  exact ⟨_, rfl, chd_mul Q o2 (tan_mul Q o1 hr) hq⟩

theorem d4a_sim (q : G1 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (MulP Q) (fun t => BlsG2.opt (g1_d4a t q)) (fun m => some (16 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g1_d4a_ok] at hok
  obtain ⟨o1, o2, o3, o4, o5⟩ := hok
  rw [← ho, g1_d4a_out]
  refine ⟨_, rfl, ?_⟩
  have := chd_mul Q o5 (tan_mul Q o4 (tan_mul Q o3 (tan_mul Q o2 (tan_mul Q o1 hr)))) hq
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

end Fwd

/-- p as a point of the group. -/
abbrev mkE (p : G1 Fp) (h : OnC (0 : Fp) 4 (pt p)) : G := ⟨pt p, h⟩

/-- When its circuits succeed, `g1_xmul` returns [|x|] p. -/
theorem g1Xmul_spec (p t : G1 Fp) (hp : OnC (0 : Fp) 4 (pt p)) (h : g1Xmul p = some t) :
    pt t = (BlsG2.X0 • mkE p hp).1 := by
  have r0 : MulP (mkE p hp) p 1 := by unfold MulP; rw [one_nsmul]
  obtain ⟨m, hm, hr⟩ := BlsG2.chain_sim (MulP (mkE p hp)) (d1_sim _) (d4_sim _) (d1a_sim _ p rfl)
    (d4a_sim _ p rfl) BlsG2.xsegs p 1 t r0 h
  have e : BlsG2.chainN BlsG2.xsegs 1 = some m := hm
  rw [BlsG2.chainN_x] at e
  cases e
  exact hr

/-! ## The chain never fails on a point of order r -/

/-- No multiple k q with 0 < k <= K is O. -/
def NoSmall (Q : G) (K : Nat) : Prop := ∀ k, 0 < k → k ≤ K → k • Q ≠ 0

/-- t is m Q, m >= 1. -/
def RM (Q : G) (m : Nat) (t : G1 Fp) : Prop := pt t = (m • Q).1 ∧ 1 ≤ m

section Tot
variable {Q : G} (hK : NoSmall Q BlsG2.X0)
include hK

theorem tan_step {m : Nat} {t : G1 Fp} (hr : RM Q m t) (hm : 2 * m ≤ BlsG2.X0) : TanOk t ∧ RM Q (2 * m) (tan t) := by
  have hy : TanOk t := by
    intro e
    apply hK (2 * m) (by have := hr.2; omega) hm
    apply EcModule.ext
    rw [Nat.two_mul, add_nsmul]
    show add F 0 (m • Q).1 (m • Q).1 = .O
    rw [← hr.1]
    exact add_opp F 0 rfl e
  refine ⟨hy, ?_, by have := hr.2; omega⟩
  rw [← tan_add t hy, hr.1, Nat.two_mul, add_nsmul]
  rfl

theorem chd_step {m : Nat} {t q : G1 Fp} (hr : RM Q m t) (hq : pt q = Q.1) (h2 : 2 ≤ m)
    (hm : m + 1 ≤ BlsG2.X0) : ChOk t q ∧ RM Q (m + 1) (chd t q) := by
  have hx : ChOk t q := by
    intro e
    have ex : t.x = q.x := (Ring.sub_eq_zero_iff e).symm
    have ht : OnC (0 : Fp) 4 (pt t) := by rw [hr.1]; exact (m • Q).2
    have hq' : OnC (0 : Fp) 4 (pt q) := by rw [hq]; exact Q.2
    by_cases hy : t.y + q.y = 0
    · apply hK (m + 1) (by omega) hm
      apply EcModule.ext
      rw [add_one_nsmul]
      show add F 0 (m • Q).1 Q.1 = .O
      rw [← hr.1, ← hq]
      exact add_opp F 0 ex hy
    · have ey := dbl_y F 0 4 ht hq' ex hy
      have e1 : m • Q = 1 • Q := by
        apply EcModule.ext
        rw [one_nsmul, ← hr.1, ← hq]
        show EcGroup.Pt.P t.x t.y = EcGroup.Pt.P q.x q.y
        rw [ex, ey]
      exact hK (m - 1) (by omega) (by omega) (sub_nsmul_zero (by omega) e1.symm)
  refine ⟨hx, ?_, by omega⟩
  rw [← chd_add t q hx, hr.1, hq, add_one_nsmul]
  rfl

theorem d1_tot : BlsG2.Sim (fun m t => RM Q m t) (BlsG2.bnd (2 * ·)) (fun t => BlsG2.opt (g1_d1 t)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := BlsG2.bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr hm
  exact ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g1_d1_ok']; exact o1), g1_d1_out], r1⟩

theorem d4_tot : BlsG2.Sim (fun m t => RM Q m t) (BlsG2.bnd (16 * ·)) (fun t => BlsG2.opt (g1_d4 t)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := BlsG2.bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := tan_step hK r3 (by omega)
  refine ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g1_d4_ok]; exact ⟨o1, o2, o3, o4⟩), g1_d4_out], ?_⟩
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at r4

theorem d1a_tot (q : G1 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (BlsG2.bnd (2 * · + 1)) (fun t => BlsG2.opt (g1_d1a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := BlsG2.bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := chd_step hK r1 hq (by have := hr.2; omega) hm
  exact ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g1_d1a_ok]; exact ⟨o1, o2⟩), g1_d1a_out], r2⟩

theorem d4a_tot (q : G1 Fp) (hq : pt q = Q.1) :
    BlsG2.Sim (fun m t => RM Q m t) (BlsG2.bnd (16 * · + 1)) (fun t => BlsG2.opt (g1_d4a t q)) := by
  intro m t m' hr hb
  obtain ⟨rfl, hm⟩ := BlsG2.bnd_some hb
  obtain ⟨o1, r1⟩ := tan_step hK hr (by omega)
  obtain ⟨o2, r2⟩ := tan_step hK r1 (by omega)
  obtain ⟨o3, r3⟩ := tan_step hK r2 (by omega)
  obtain ⟨o4, r4⟩ := tan_step hK r3 (by omega)
  obtain ⟨o5, r5⟩ := chd_step hK r4 hq (by have := hr.2; omega) (by omega)
  refine ⟨_, by dsimp only; rw [BlsG2.opt_ok (by rw [g1_d4a_ok]; exact ⟨o1, o2, o3, o4, o5⟩), g1_d4a_out], ?_⟩
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at r5

end Tot

theorem order_r {Q : G} (hQ : Q ≠ 0) (hr : G2SubBls.rB • Q = 0) : Order Q (Prime.prod [G2SubBls.rB]) :=
  order_of_cert Q [G2SubBls.rB] (Prime.all_cons Prime.bls12_r_prime Prime.all_nil) (by
    rw [show Prime.prod [G2SubBls.rB] = G2SubBls.rB by decide]; exact hr) (by
    intro l hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    subst hl
    rw [show Prime.prod [G2SubBls.rB] / G2SubBls.rB = 1 by decide, one_nsmul]
    exact hQ)

theorem noSmall_of_r {Q : G} (hQ : Q ≠ 0) (hr : G2SubBls.rB • Q = 0) : NoSmall Q BlsG2.X0 := by
  have o := order_r hQ hr
  intro k hk hkx e
  have := Nat.le_of_dvd hk (o.dvd k e)
  have : Prime.prod [G2SubBls.rB] > BlsG2.X0 := by decide
  omega

/-- On a point of order r, `g1_xmul` returns [|x|] p. -/
theorem g1Xmul_total (p : G1 Fp) (hp : OnC (0 : Fp) 4 (pt p)) (hr : G2SubBls.rB • mkE p hp = 0) :
    ∃ t, g1Xmul p = some t := by
  have hK := noSmall_of_r (Q := mkE p hp) (fun e => by cases congrArg Subtype.val e) hr
  have r0 : RM (mkE p hp) 1 p := ⟨by rw [one_nsmul], Nat.le_refl 1⟩
  obtain ⟨t, ht, _⟩ := BlsG2.chain_sim (fun m t => RM (mkE p hp) m t) (d1_tot hK) (d4_tot hK)
    (d1a_tot hK p rfl) (d4a_tot hK p rfl) BlsG2.xsegs 1 p BlsG2.X0 r0 BlsG2.chainB_x
  exact ⟨t, ht⟩

/-! ## phi -/

theorem id_ring : RingMap (fun z : Fp => z) where
  add _ _ := rfl
  sub _ _ := rfl
  mul _ _ := rfl
  three := rfl
  inj _ _ h := h

abbrev bt : Fp := cst beta

theorem bt_cs : (1 : Fp) * 1 = bt * bt * bt ∧ (4 : Fp) * (1 * 1) = 4 ∧ (1 : Fp) ≠ 0 ∧ bt ≠ 0 := by
  decide +kernel

/-- phi(x, y) = (BETA x, y). -/
def phiE (p : G) : G := ⟨mapPt (fun z => z) bt 1 p.1, map_on id_ring bt_cs.2.1 bt_cs.1 p.1 p.2⟩

theorem phiE_add (p q : G) : phiE (p + q) = phiE p + phiE q :=
  EcModule.ext (map_add F id_ring (F.mul_inv _ bt_cs.2.2.2) bt_cs.1 bt_cs.2.2.1 p.1 q.1 p.2 q.2)

theorem phiE_zero : phiE (0 : G) = 0 := rfl

theorem phiE_nsmul (p : G) : ∀ n : Nat, phiE (n • p) = n • phiE p
  | 0 => by rw [zero_nsmul, zero_nsmul]; rfl
  | n + 1 => by rw [add_one_nsmul, add_one_nsmul, phiE_add, phiE_nsmul p n]

theorem phiE_neg (p : G) : phiE (-p) = -phiE p := EcModule.ext (map_neg id_ring bt 1 p.1)

theorem bt_cube : bt * bt + bt + 1 = 0 ∧ bt * bt ≠ 1 := by decide +kernel

/-- phi^2(R) + R = -phi(R): (BETA^2 x, y) + (x, y) = (BETA x, -y). -/
theorem phi3 (R : G) : phiE (phiE R) + R = -phiE R := by
  obtain ⟨p, hp⟩ := R
  cases p with
  | O => rfl
  | P x y =>
    obtain ⟨hc, hc2⟩ := bt_cube
    apply EcModule.ext
    show add F 0 (EcGroup.Pt.P (x * bt * bt) (y * 1 * 1)) (EcGroup.Pt.P x y) = EcGroup.Pt.P (x * bt) (-(y * 1))
    by_cases hx : x * bt * bt = x
    · have x0 : x = 0 := by
        have h1 : x * (bt * bt - 1) = 0 := by lin_comb hx
        exact no_zero_div F h1 (fun h0 => hc2 (Ring.sub_eq_zero_iff h0))
      subst x0
      have hy : y ≠ 0 := by
        intro h0
        have h' : y * y = 0 * 0 * 0 + 0 * 0 + 4 := hp
        rw [h0] at h'
        exact absurd (by lin_comb (-1) * h' : (4 : Fp) = 0) (by decide)
      rw [show (0 : Fp) * bt * bt = 0 by ring_eq, show y * 1 * 1 = y by ring_eq]
      rw [add_dbl_of F 0 (l := 0) (dbl_ne hy) (by ring_eq)]
      simp only [tx, ty]
      rw [EcGroup.Pt.P.injEq]; exact ⟨(by ring_eq), (by ring_eq)⟩
    · rw [add_chord_of F 0 (l := 0) hx (by ring_eq)]
      simp only [tx, ty]
      congr 1
      · lin_comb (-x) * hc
      · ring_eq

theorem nsmul_swap (m n : Nat) (P : G) : n • (m • P) = m • (n • P) := by
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]

theorem nsmul_neg' (n : Nat) (a : G) : n • (-a) = -(n • a) := by
  apply eq_neg_of_add
  rw [← nsmul_add, add_neg_cancel, nsmul_zero]

section Gcd
variable {M : Type} [IntModule M]

/-- A subgroup containing m P and n P contains gcd(m, n) P. -/
theorem mult_gcd {S : M → Prop} (hadd : ∀ x y, S x → S y → S (x + y)) (hneg : ∀ x, S x → S (-x)) (h0 : S 0)
    {P : M} {m n : Nat} (hm : S (m • P)) (hn : S (n • P)) : S (Nat.gcd m n • P) := by
  have hmul : ∀ c k : Nat, S (k • P) → S ((c * k) • P) := by
    intro c k hk
    induction c with
    | zero => rw [Nat.zero_mul, zero_nsmul]; exact h0
    | succ c ih => rw [Nat.succ_mul, add_nsmul]; exact hadd _ _ ih hk
  have hmod : ∀ a b : Nat, S (a • P) → S (b • P) → S ((b % a) • P) := by
    intro a b ha hb
    have e : (b % a) • P = b • P + -((b / a * a) • P) := by
      conv => rhs; lhs; rw [← Nat.div_add_mod b a]
      rw [Nat.mul_comm a, add_nsmul, AddCommMonoid.add_comm ((b / a * a) • P), add_assoc, AddCommGroup.add_neg_cancel, add_zero]
    rw [e]; exact hadd _ _ hb (hneg _ (hmul _ _ ha))
  induction m, n using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih => rw [Nat.gcd_rec]; exact ih (hmod m n hm hn) hm

end Gcd

/-! ## The generator -/

def gx : Fp := cst 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def gy : Fp := cst 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
theorem g_on : OnC (0 : Fp) 4 (.P gx gy) := by
  show gy * gy = gx * gx * gx + 0 * gx + 4; decide +kernel
abbrev gG : G := mkP F 4 gx gy g_on

/-- -[x^2] G1 = (BETA gx, gy), negated: ([x^2] G1 = (BETA gx, -gy)). -/
def hx : Fp := cst 0x1333c91030ee7a4649e404c01b2e0d26a8728dd7cb4edb636ed984de104bb92674f1161d8c99bcf024e473fe0a1d7620
def hy : Fp := cst 0x114d1d6855d545a8aa7d76c8cf2e21f267816aef1db507c96655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca
theorem h_on : OnC (0 : Fp) 4 (.P hx hy) := by
  show hy * hy = hx * hx * hx + 0 * hx + 4; decide +kernel

theorem gG_r : G2SubBls.rB • gG = 0 :=
  nsmulJ_O F 4 ell g_on 255 _ (by decide +kernel) (by decide +kernel)

theorem gG_x2 : (BlsG2.X0 * BlsG2.X0) • gG = mkP F 4 hx hy h_on :=
  nsmulJ_pt F 4 ell g_on h_on 128 _ (by decide +kernel) (by decide +kernel)

theorem phi_gG : phiE gG = -((BlsG2.X0 * BlsG2.X0) • gG) := by
  rw [gG_x2]
  apply EcModule.ext
  show EcGroup.Pt.P (gx * bt) (gy * 1) = EcGroup.Pt.P hx (-hy)
  congr 1 <;> decide +kernel

theorem gG_order : Order gG (Prime.prod [G2SubBls.rB]) := order_r (fun e => by cases congrArg Subtype.val e) gG_r

/-- The order-r points are the multiples of G1. -/
theorem mult_of_r (P : G) (hr : G2SubBls.rB • P = 0) : Mult gG P := by
  have hK := gG_order
  have r0 : 0 < Prime.prod [G2SubBls.rB] := by decide
  obtain ⟨j, j0, jr, hj⟩ := coset (codeE F 4 enc1 blsP) (2 * blsP + 1)
    (codeE_inj F 4 enc1 _ enc1_lt enc1_inj) (codeE_lt F 4 enc1 _ enc1_lt) (Mult gG) mult_add (mult_neg r0 hK.kill)
    (Prime.prod [G2SubBls.rB]) (fun k => k • gG) (fun k _ => ⟨k, rfl⟩) (fun _ _ hi hj e => hK.inj hi hj e)
    G2SubBls.rB (by decide +kernel) P
  have hg := mult_gcd mult_add (mult_neg r0 hK.kill) ⟨0, by rw [zero_nsmul]⟩ hj
    (show Mult gG (G2SubBls.rB • P) from ⟨0, by rw [hr, zero_nsmul]⟩)
  have g1 : Nat.gcd j G2SubBls.rB = 1 := by
    rcases Prime.bls12_r_prime.2 _ (Nat.gcd_dvd_right j G2SubBls.rB) with h | h
    · exact h
    · exfalso
      have hd := Nat.gcd_dvd_left j G2SubBls.rB
      rw [h] at hd
      exact absurd jr (Nat.not_lt.2 (Nat.le_of_dvd j0 hd))
  rwa [g1, one_nsmul] at hg

/-- phi(P) = [x^2] ... = -[x^2] P exactly when r P = O. -/
theorem phi_eig (P : G) : phiE P = -(BlsG2.X0 • (BlsG2.X0 • P)) ↔ G2SubBls.rB • P = 0 := by
  rw [← mul_nsmul]
  constructor
  · intro h
    have e := phi3 P
    rw [h, phiE_neg, phiE_nsmul, h, nsmul_neg', AddCommGroup.neg_neg, AddCommGroup.neg_neg, ← mul_nsmul] at e
    have e2 : (G2SubBls.rB + BlsG2.X0 * BlsG2.X0) • P = 0 + (BlsG2.X0 * BlsG2.X0) • P := by
      rw [zero_add, ← e, ← add_one_nsmul,
        show G2SubBls.rB + BlsG2.X0 * BlsG2.X0 = BlsG2.X0 * BlsG2.X0 * (BlsG2.X0 * BlsG2.X0) + 1 by decide]
    rw [add_nsmul] at e2
    exact (add_left_inj _).1 e2
  · intro hr
    obtain ⟨k, rfl⟩ := mult_of_r P hr
    rw [phiE_nsmul, phi_gG, nsmul_neg', nsmul_swap (BlsG2.X0 * BlsG2.X0)]

/-! ## `in_g1` -/

theorem g1_endo_zero (p t : G1 Fp) :
    (g1_endo p t).out = (0, 0) ↔ (bt * p.x - t.x = 0 ∧ p.y + t.y = 0) := by
  show ((bt * p.x - t.x, p.y + t.y) = ((0 : Fp), (0 : Fp))) ↔ _
  rw [Prod.mk.injEq]

theorem endo_iff (p t : G1 Fp) (hp : OnC (0 : Fp) 4 (pt p)) (T : G) (ht : pt t = T.1) :
    (g1_endo p t).out = (0, 0) ↔ phiE (mkE p hp) = -T := by
  rw [g1_endo_zero]
  constructor
  · rintro ⟨h1, h2⟩
    apply EcModule.ext
    show EcGroup.Pt.P (p.x * bt) (p.y * 1) = neg T.1
    rw [← ht]
    show EcGroup.Pt.P (p.x * bt) (p.y * 1) = EcGroup.Pt.P t.x (-t.y)
    congr 1
    · lin_comb h1
    · lin_comb h2
  · intro e
    have e2 := congrArg Subtype.val e
    change EcGroup.Pt.P (p.x * bt) (p.y * 1) = neg T.1 at e2
    rw [← ht] at e2
    obtain ⟨e3, e4⟩ := EcGroup.Pt.P.inj e2
    exact ⟨(by lin_comb e3), (by lin_comb e4)⟩

/-- The default `in_g1` is true exactly when r p = O: Scott's phi(p) =
-[x^2] p check, proved equivalent to the definition of G1. -/
theorem inG1_iff (P : G) : inG1 (ofE P) = true ↔ G2SubBls.rB • P = 0 := by
  obtain ⟨w, hw⟩ := P
  cases w with
  | O =>
    show true = true ↔ _
    exact ⟨fun _ => nsmul_zero _, fun _ => rfl⟩
  | P x y =>
    show inG1 (some ⟨x, y⟩) = true ↔ G2SubBls.rB • mkE ⟨x, y⟩ hw = 0
    cases h1 : g1Xmul ⟨x, y⟩ with
    | none =>
      have e : inG1 (some ⟨x, y⟩) = false := by simp only [inG1, h1]
      rw [e]
      constructor
      · intro e; cases e
      · intro hr
        obtain ⟨t, ht⟩ := g1Xmul_total _ hw hr
        rw [h1] at ht; cases ht
    | some t =>
      have s1 := g1Xmul_spec _ t hw h1
      have ht : OnC (0 : Fp) 4 (pt t) := by
        have s1' := s1
        generalize BlsG2.X0 • mkE ⟨x, y⟩ hw = T at s1'
        rw [s1']; exact T.2
      have hT : mkE t ht = BlsG2.X0 • mkE ⟨x, y⟩ hw := EcModule.ext s1
      cases h2 : g1Xmul t with
      | none =>
        have e : inG1 (some ⟨x, y⟩) = false := by simp only [inG1, h1, h2]
        rw [e]
        constructor
        · intro e; cases e
        · intro hr
          have hr' : G2SubBls.rB • mkE t ht = 0 := by
            rw [hT, nsmul_swap, hr, nsmul_zero]
          obtain ⟨t', ht'⟩ := g1Xmul_total _ ht hr'
          rw [h2] at ht'; cases ht'
      | some t2 =>
        have s2 := g1Xmul_spec _ t2 ht h2
        rw [hT] at s2
        rw [← phi_eig, ← endo_iff ⟨x, y⟩ t2 hw _ s2]
        by_cases c : (g1_endo ⟨x, y⟩ t2).out = (0, 0)
        · have e : inG1 (some ⟨x, y⟩) = true := by simp only [inG1, h1, h2, c, if_true]
          rw [e]; exact ⟨fun _ => c, fun _ => rfl⟩
        · have e : inG1 (some ⟨x, y⟩) = false := by simp only [inG1, h1, h2, c, if_false]
          rw [e]; exact ⟨fun h => (by cases h), fun h => absurd h c⟩

end

end Hyperdrive.PrecompileProof.G1Bls
