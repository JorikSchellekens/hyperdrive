import Hyperdrive.Precompiles.BlsG2
import Hyperdrive.Precompiles.BnRef
import Hyperdrive.Precompiles.BnTower
import Hyperdrive.Precompiles.Twist

/-!
# The G2 subgroup checks implement their reference algorithms

The spec of each check is the reference algorithm it implements, stated
in the group of the twist (`EcModule.E`), not "q has order r". The
equivalence of each algorithm with membership in the order-r subgroup is
proved in SubgroupOrder.lean (`G2SubBls.inG2_iff`) and BnE2Order.lean
(`G2SubBn.inSubgroup_iff`).

bls12-381 (`runtime/rt/bls.cairo`, `in_g2`, Scott 2021): `inG2_spec`:
when `g2_xmul q` succeeds, `in_g2(q)` is true exactly when psi(q) = [x] q
in the group (x = -|x| the BLS parameter). When
`g2_xmul` fails (`inG2_xmul_none`) it is false; on infinity it is true.

bn254 (`runtime/rt/pairing.cairo`, `in_subgroup`, El Housni-Guillevic-
Piellard 2022, `in_g2_fast` of scripts/pairing/ref.py): `g2_xmul` is the
chain of x = 0x44e992b44a6909f1 over `x_runs`, 1:1 (`g2Xmul_spec`: it
returns [x] q when its circuits succeed). `inSubgroup_spec`: when
`g2_xmul q` returns t and `g2_check q t`'s circuit succeeds,
`in_subgroup(q)` is true exactly when ((t + q) + psi(t)) + psi^2(t) =
psi^3(t + t) in the group, t = [x] q, psi the Frobenius endomorphism of
the twist (`BnRef.frobG2`). When either circuit
fails it is false (`inSubgroup_xmul_none`, `inSubgroup_check_fail`).
-/

namespace Hyperdrive.PrecompileProof.G2SubBls

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls BlsMapRef BlsMap EcModule BlsG2

noncomputable section

set_option maxRecDepth 100000

/-- `in_g2(q)`, 1:1: infinity is in G2; a failed chain is not; else
`g2_endo(q, t)` = (0, 0). -/
def inG2 (q : Option (G2 Fp)) : Bool :=
  match q with
  | none => true
  | some q => (g2Xmul q).elim false fun t => open Classical in if (g2_endo q t).out = (0, 0) then true else false

theorem inG2_none : inG2 none = true := rfl

theorem inG2_some (q : G2 Fp) : inG2 (some q) =
    (g2Xmul q).elim false fun t => open Classical in if (g2_endo q t).out = (0, 0) then true else false := rfl

theorem inG2_xmul_none (q : G2 Fp) (h : g2Xmul q = none) : inG2 (some q) = false := by
  rw [inG2_some, h, Option.elim_none]

/-- When `g2_xmul q` succeeds, `in_g2(q)` is true exactly when psi(q) =
[x] q = -[|x|] q in the group of E2. -/
theorem inG2_spec (q : G2 Fp) (hq : BlsTwist.OnTwist q) (t : G2 Fp)
    (h : g2Xmul q = some t) : inG2 (some q) = true ↔ psiE (mkE q hq) = -(X0 • mkE q hq) := by
  have ht := g2Xmul_spec q t hq h
  have hl : inG2 (some q) = true ↔ (g2_endo q t).out = (0, 0) := by
    rw [inG2_some, h, Option.elim_some]
    by_cases e : (g2_endo q t).out = (0, 0)
    · simp [e]
    · simp
  rw [hl, g2_endo_zero]
  have hv : (-(X0 • mkE q hq)).1 = EcGroup.Pt.P t.x (-t.y) := by
    rw [neg_val, nsmul_val]
    show EcGroup.neg (EcGroup.smul F2fld 0 (pt q) X0) = _
    rw [← ht]
    rfl
  have hp : (psiE (mkE q hq)).1 = EcGroup.Pt.P (psiR q).x (psiR q).y := rfl
  constructor
  · intro e
    apply EcModule.ext
    rw [hv, hp, e]
  · intro e
    have e2 := congrArg Subtype.val e
    rw [hv, hp] at e2
    obtain ⟨e3, e4⟩ := EcGroup.Pt.P.inj e2
    apply G2.ext
    · exact e3
    · exact e4

end

end Hyperdrive.PrecompileProof.G2SubBls

namespace Hyperdrive.PrecompileProof.G2SubBn

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bn254 BnRef EcModule

noncomputable section

set_option maxRecDepth 100000

/-! ## The group of the bn254 twist -/

theorem bnP_mod4 : bnP % 4 = 3 := by decide
theorem neg_one_ne : (-1 : Fp) ≠ 1 := by decide

/-- Fp2 as a field. -/
abbrev F2fld : EcGroup.Fld (F2 Fp) := fld2 bnP_prime bnP_mod4 neg_one_ne

/-- b of the twist: 3 / (9 + u). -/
abbrev bT : F2 Fp := Ref.cst2 BnRef.b2

/-- The points of the twist y^2 = x^3 + 3/(9 + u) over Fp2, O included. -/
abbrev G := E F2fld 0 bT

/-- The twist is nonsingular: 27 b^2 != 0 in Fp2. -/
theorem ellT : EcGroup.Ell (0 : F2 Fp) bT := EcGroup.ell_of_disc F2fld 0 bT (by decide +kernel) (by decide +kernel)

/-- Associativity of the group law on the twist (`EcGroup.assoc`). -/
theorem assocT : EcGroup.Assoc F2fld 0 bT := EcGroup.assoc F2fld 0 bT ellT

abbrev pt (t : G2 Fp) : EcGroup.Pt (F2 Fp) := .P t.x t.y

theorem onC_iff (t : G2 Fp) : EcGroup.OnC (0 : F2 Fp) bT (pt t) ↔ BnTwist.OnTwist t := by
  show t.y * t.y = t.x * t.x * t.x + 0 * t.x + bT ↔ t.y * t.y = t.x * t.x * t.x + Ref.cst2 BnRef.b2
  constructor <;> intro h <;> lin_comb h

abbrev mkE (t : G2 Fp) (h : BnTwist.OnTwist t) : G := ⟨pt t, (onC_iff t).2 h⟩

/-! ## Chords and tangents -/

def tan (t : G2 Fp) : G2 Fp := (Ref.tangent t).2
def chd (t q : G2 Fp) : G2 Fp := (Ref.chord t q).2

def TanOk (t : G2 Fp) : Prop := norm2 (Ref.add t.y t.y) ≠ 0
def ChOk (t q : G2 Fp) : Prop := norm2 (Ref.sub q.x t.x) ≠ 0

theorem g2_d1_ok (t : G2 Fp) : (g2_d1 t).ok = TanOk t := by kernel_rfl
theorem g2_d1a_ok (t q : G2 Fp) : (g2_d1a t q).ok = (TanOk t ∧ ChOk (tan t) q) := by kernel_rfl
theorem g2_d2a_ok (t q : G2 Fp) : (g2_d2a t q).ok = (TanOk t ∧ TanOk (tan t) ∧ ChOk (tan (tan t)) q) := by
  kernel_rfl
theorem g2_d3a_ok (t q : G2 Fp) :
    (g2_d3a t q).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ ChOk (tan (tan (tan t))) q) := by
  kernel_rfl
theorem g2_d4a_ok (t q : G2 Fp) :
    (g2_d4a t q).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ TanOk (tan (tan (tan t))) ∧
      ChOk (tan (tan (tan (tan t)))) q) := by
  kernel_rfl

theorem g2_d1_out (t : G2 Fp) : (g2_d1 t).out = tan t := g2_d1_ref t
theorem g2_d1a_out (t q : G2 Fp) : (g2_d1a t q).out = chd (tan t) q := g2_d1a_ref t q
theorem g2_d2a_out (t q : G2 Fp) : (g2_d2a t q).out = chd (tan (tan t)) q := g2_d2a_ref t q
theorem g2_d3a_out (t q : G2 Fp) : (g2_d3a t q).out = chd (tan (tan (tan t))) q := g2_d3a_ref t q
theorem g2_d4a_out (t q : G2 Fp) : (g2_d4a t q).out = chd (tan (tan (tan (tan t)))) q := g2_d4a_ref t q

theorem norm2_zero : norm2 (0 : F2 Fp) = 0 := rfl

theorem ne_of_norm {v : F2 Fp} (h : norm2 v ≠ 0) : v ≠ 0 := by
  intro e; rw [e] at h; exact h norm2_zero

theorem tan_add (t : G2 Fp) (h : TanOk t) : EcGroup.add F2fld 0 (pt t) (pt t) = pt (tan t) := by
  obtain ⟨hl, he⟩ := BnTower.tangent_spec t h
  have hy : ¬ t.y + t.y = 0 := ne_of_norm h
  unfold tan
  rw [he]
  generalize (Ref.tangent t).1 = l at hl
  unfold Tower.Tangent2 at hl
  rw [EcGroup.add_dbl_of F2fld 0 (l := l) hy (by
    have e : Tower.F2.mul l (Tower.F2.add t.y t.y) = l * (t.y + t.y) := rfl
    have e2 : Tower.F2.mul (Tower.F2.ofF 3) (Tower.F2.mul t.x t.x) = 3 * (t.x * t.x) := rfl
    rw [e, e2] at hl; lin_comb hl)]
  rfl

theorem chd_add (t q : G2 Fp) (h : ChOk t q) : EcGroup.add F2fld 0 (pt t) (pt q) = pt (chd t q) := by
  obtain ⟨hl, he⟩ := BnTower.chord_spec t q h
  have hx : ¬ t.x = q.x := by
    intro e; apply ne_of_norm h; show q.x - t.x = 0; rw [e]; ring_eq
  unfold chd
  rw [he]
  generalize (Ref.chord t q).1 = l at hl
  unfold Tower.Chord2 at hl
  rw [EcGroup.add_chord_of F2fld 0 (l := l) hx hl]
  rfl

/-! ## psi: the Frobenius endomorphism of the twist -/

abbrev C1 : F2 Fp := cst2 g12
abbrev C2 : F2 Fp := cst2 g13

theorem conj_ring : RingMap (Ref.conj : F2 Fp → F2 Fp) where
  add x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BnTower.cst0, Field.add_def] <;> ring_eq
  sub x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BnTower.cst0, Field.sub_def] <;> ring_eq
  mul x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BnTower.cst0, Field.mul_def] <;> ring_eq
  three := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BnTower.cst0, Field.ofNat_def] <;> ring_eq
  inj x y h := by
    have h1 := congrArg F2.a h
    have h2 := congrArg F2.b h
    simp only [Ref.conj, Ref.fneg, BnTower.cst0] at h1 h2
    apply F2.ext
    · exact h1
    · lin_comb (-1) * h2

theorem psi_cs : C2 * C2 = C1 * C1 * C1 ∧ Ref.conj bT * (C2 * C2) = bT ∧ C2 ≠ 0 ∧ C1 ≠ 0 := by
  decide +kernel

theorem c1_unit : C1 * F2fld.inv C1 = 1 := F2fld.mul_inv _ psi_cs.2.2.2

/-- psi on G: (x, y) -> (conj(x) g12, conj(y) g13), `frobG2` of the
runtime. -/
def psiE (p : G) : G :=
  ⟨mapPt Ref.conj C1 C2 p.1, map_on conj_ring psi_cs.2.1 psi_cs.1 p.1 p.2⟩

theorem psiE_pt (t : G2 Fp) (h : BnTwist.OnTwist t) : (psiE (mkE t h)).1 = pt (frobG2 t) := rfl

theorem frob_on (t : G2 Fp) (h : BnTwist.OnTwist t) : BnTwist.OnTwist (frobG2 t) :=
  (onC_iff _).1 (psiE (mkE t h)).2

/-- psi is a group endomorphism. -/
theorem psiE_add (p q : G) : psiE (p + q) = psiE p + psiE q :=
  ext (map_add F2fld conj_ring c1_unit psi_cs.1 psi_cs.2.2.1 p.1 q.1 p.2 q.2)

/-! ## `g2_xmul`: the chain of x -/

/-- x, the bn254 parameter. -/
abbrev X : Nat := 0x44e992b44a6909f1

/-- `x_runs`. -/
def xRuns : List Nat := [4, 3, 1, 1, 2, 3, 1, 3, 3, 2, 2, 1, 2, 4, 3, 2, 3, 1, 2, 3, 5, 3, 1, 1, 1, 1, 4]

/-- `while k > 4 { t = g2_d1(t)?; k -= 1; }` -/
def loopD {T : Type} (d1 : T → Option T) : Nat → T → Option (T × Nat)
  | k + 5, t => (d1 t).bind (loopD d1 (k + 4))
  | k, t => some (t, k)

/-- One run: the loop, then `g2_d{k}a`. -/
def run {T : Type} (d1 d1a d2a d3a d4a : T → Option T) (k : Nat) (t : T) : Option T :=
  (loopD d1 k t).bind fun tk =>
    if tk.2 = 4 then d4a tk.1 else if tk.2 = 3 then d3a tk.1 else if tk.2 = 2 then d2a tk.1 else d1a tk.1

def chain {T : Type} (d1 d1a d2a d3a d4a : T → Option T) : List Nat → T → Option T
  | [], t => some t
  | k :: ks, t => (run d1 d1a d2a d3a d4a k t).bind (chain d1 d1a d2a d3a d4a ks)

/-- `g2_xmul(q)`, 1:1. -/
def g2Xmul (q : G2 Fp) : Option (G2 Fp) :=
  chain (fun t => BlsG2.opt (g2_d1 t)) (fun t => BlsG2.opt (g2_d1a t q)) (fun t => BlsG2.opt (g2_d2a t q))
    (fun t => BlsG2.opt (g2_d3a t q)) (fun t => BlsG2.opt (g2_d4a t q)) xRuns q

/-- The chain on multiples. -/
def chainN (m : Nat) : Option Nat :=
  chain (fun m => some (2 * m)) (fun m => some (2 * m + 1)) (fun m => some (4 * m + 1)) (fun m => some (8 * m + 1))
    (fun m => some (16 * m + 1)) xRuns m

theorem chainN_x : chainN 1 = some X := by decide

section Sim
variable {T S : Type} (R : T → S → Prop)

theorem loopD_sim {d1 : T → Option T} {e1 : S → Option S} (h : BlsG2.Sim R d1 e1) :
    ∀ k t s tk, R t s → loopD d1 k t = some tk → ∃ s', loopD e1 k s = some (s', tk.2) ∧ R tk.1 s'
  | k + 5, t, s, tk, hr, ht => by
    simp only [loopD] at ht ⊢
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨s1, e1, r1⟩ := h t s t1 hr h1
    rw [e1, Option.bind_some]
    exact loopD_sim h (k + 4) t1 s1 tk r1 h2
  | 0, t, s, tk, hr, ht => by
    simp only [loopD] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 1, t, s, tk, hr, ht => by
    simp only [loopD] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 2, t, s, tk, hr, ht => by
    simp only [loopD] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 3, t, s, tk, hr, ht => by
    simp only [loopD] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 4, t, s, tk, hr, ht => by
    simp only [loopD] at ht; cases ht; exact ⟨s, rfl, hr⟩

theorem chain_sim {d1 d1a d2a d3a d4a : T → Option T} {e1 e1a e2a e3a e4a : S → Option S}
    (h1 : BlsG2.Sim R d1 e1) (h1a : BlsG2.Sim R d1a e1a) (h2a : BlsG2.Sim R d2a e2a)
    (h3a : BlsG2.Sim R d3a e3a) (h4a : BlsG2.Sim R d4a e4a) :
    ∀ ks t s t', R t s → chain d1 d1a d2a d3a d4a ks t = some t' →
      ∃ s', chain e1 e1a e2a e3a e4a ks s = some s' ∧ R t' s'
  | [], t, s, t', hr, ht => by simp only [chain] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | k :: ks, t, s, t', hr, ht => by
    simp only [chain] at ht ⊢
    obtain ⟨t1, hs, hc⟩ := Option.bind_eq_some_iff.1 ht
    unfold run at hs ⊢
    obtain ⟨tk, hl, hb⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨s0, el, r0⟩ := loopD_sim R h1 k t s tk hr hl
    rw [el, Option.bind_some]
    have hs1 : ∃ s1, (if tk.2 = 4 then e4a s0 else if tk.2 = 3 then e3a s0 else if tk.2 = 2 then e2a s0
        else e1a s0) = some s1 ∧ R t1 s1 := by
      revert hb
      split
      · exact h4a _ _ _ r0
      · split
        · exact h3a _ _ _ r0
        · split
          · exact h2a _ _ _ r0
          · exact h1a _ _ _ r0
    obtain ⟨s1, e1', r1⟩ := hs1
    rw [e1', Option.bind_some]
    exact chain_sim h1 h1a h2a h3a h4a ks t1 s1 t' r1 hc

end Sim

section Xmul
variable (Q : EcGroup.Pt (F2 Fp)) (hQ : EcGroup.OnC 0 bT Q)

def Mul (t : G2 Fp) (m : Nat) : Prop := pt t = EcGroup.smul F2fld 0 Q m

include hQ in
theorem tan_mul {t : G2 Fp} {m : Nat} (h : TanOk t) (hr : Mul Q t m) : Mul Q (tan t) (2 * m) := by
  unfold Mul at *
  rw [← tan_add t h, hr, ← EcGroup.smul_add F2fld 0 bT ellT Q hQ, Nat.two_mul]

theorem chd_mul {t q : G2 Fp} {m : Nat} (h : ChOk t q) (hr : Mul Q t m) (hq : pt q = Q) :
    Mul Q (chd t q) (m + 1) := by
  unfold Mul at *
  rw [← chd_add t q h, hr, hq]; rfl

include hQ in
theorem d1_sim : BlsG2.Sim (Mul Q) (fun t => BlsG2.opt (g2_d1 t)) (fun m => some (2 * m)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g2_d1_ok] at hok
  rw [← ho, g2_d1_out]
  exact ⟨_, rfl, tan_mul Q hQ hok hr⟩

include hQ in
theorem d1a_sim (q : G2 Fp) (hq : pt q = Q) :
    BlsG2.Sim (Mul Q) (fun t => BlsG2.opt (g2_d1a t q)) (fun m => some (2 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g2_d1a_ok] at hok
  obtain ⟨o1, o2⟩ := hok
  rw [← ho, g2_d1a_out]
  exact ⟨_, rfl, chd_mul Q o2 (tan_mul Q hQ o1 hr) hq⟩

include hQ in
theorem d2a_sim (q : G2 Fp) (hq : pt q = Q) :
    BlsG2.Sim (Mul Q) (fun t => BlsG2.opt (g2_d2a t q)) (fun m => some (4 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g2_d2a_ok] at hok
  obtain ⟨o1, o2, o3⟩ := hok
  rw [← ho, g2_d2a_out]
  refine ⟨_, rfl, ?_⟩
  have := chd_mul Q o3 (tan_mul Q hQ o2 (tan_mul Q hQ o1 hr)) hq
  rwa [show 2 * (2 * m) = 4 * m by omega] at this

include hQ in
theorem d3a_sim (q : G2 Fp) (hq : pt q = Q) :
    BlsG2.Sim (Mul Q) (fun t => BlsG2.opt (g2_d3a t q)) (fun m => some (8 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g2_d3a_ok] at hok
  obtain ⟨o1, o2, o3, o4⟩ := hok
  rw [← ho, g2_d3a_out]
  refine ⟨_, rfl, ?_⟩
  have := chd_mul Q o4 (tan_mul Q hQ o3 (tan_mul Q hQ o2 (tan_mul Q hQ o1 hr))) hq
  rwa [show 2 * (2 * (2 * m)) = 8 * m by omega] at this

include hQ in
theorem d4a_sim (q : G2 Fp) (hq : pt q = Q) :
    BlsG2.Sim (Mul Q) (fun t => BlsG2.opt (g2_d4a t q)) (fun m => some (16 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := BlsG2.opt_some ht
  rw [g2_d4a_ok] at hok
  obtain ⟨o1, o2, o3, o4, o5⟩ := hok
  rw [← ho, g2_d4a_out]
  refine ⟨_, rfl, ?_⟩
  have := chd_mul Q o5 (tan_mul Q hQ o4 (tan_mul Q hQ o3 (tan_mul Q hQ o2 (tan_mul Q hQ o1 hr)))) hq
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

end Xmul

/-- When its circuits succeed, `g2_xmul` returns [x] q. -/
theorem g2Xmul_spec (q t : G2 Fp) (hq : BnTwist.OnTwist q)
    (h : g2Xmul q = some t) : pt t = EcGroup.smul F2fld 0 (pt q) X := by
  have hQ := (onC_iff q).2 hq
  have r0 : Mul (pt q) q 1 := (EcGroup.smul_one F2fld 0 (pt q)).symm
  obtain ⟨m, hm, hr⟩ := chain_sim (Mul (pt q)) (d1_sim _ hQ) (d1a_sim _ hQ q rfl) (d2a_sim _ hQ q rfl)
    (d3a_sim _ hQ q rfl) (d4a_sim _ hQ q rfl) xRuns q 1 t r0 h
  have e : chainN 1 = some m := hm
  rw [chainN_x] at e
  cases e
  exact hr

/-! ## `in_subgroup` -/

theorem g2_check_ok (q t : G2 Fp) :
    (g2_check q t).ok = (ChOk t q ∧ ChOk (chd t q) (frobG2 t) ∧ ChOk (chd (chd t q) (frobG2 t)) (frobG2 (frobG2 t)) ∧
      TanOk t) := by
  kernel_rfl

/-- `a == f2_zero() && b == f2_zero()`. -/
def bothZero (o : F2 Fp × F2 Fp) : Bool := open Classical in if o.1 = 0 ∧ o.2 = 0 then true else false

theorem bothZero_iff (o : F2 Fp × F2 Fp) : bothZero o = true ↔ o.1 = 0 ∧ o.2 = 0 := by
  unfold bothZero
  by_cases e : o.1 = 0 ∧ o.2 = 0
  · simp [e]
  · simp

/-- `in_subgroup(q)`, 1:1: a failed `g2_xmul` or `g2_check` is false;
else the check's two coordinates are 0. -/
def inSubgroup (q : G2 Fp) : Bool :=
  match g2Xmul q with
  | none => false
  | some t =>
    match BlsG2.opt (g2_check q t) with
    | some o => bothZero o
    | none => false

theorem inSubgroup_xmul_none (q : G2 Fp) (h : g2Xmul q = none) : inSubgroup q = false := by
  unfold inSubgroup; rw [h]

theorem inSubgroup_check_fail (q t : G2 Fp) (h : g2Xmul q = some t) (hc : ¬ (g2_check q t).ok) :
    inSubgroup q = false := by
  unfold inSubgroup BlsG2.opt; rw [h]; simp only [hc, ite_false]

theorem sub_zero_iff (a b : F2 Fp) : Ref.sub a b = 0 ↔ a = b := by
  constructor
  · intro h; exact Ring.sub_eq_zero_iff h
  · intro h; rw [h]; show b - b = 0; ring_eq

/-- When `g2_xmul q` returns t and `g2_check q t`'s circuit succeeds,
`in_subgroup(q)` is true exactly when [x + 1] q + psi([x] q) +
psi^2([x] q) = psi^3([2 x] q) in the group of the twist, summed as
((t + q) + psi t) + psi^2 t with t = [x] q. -/
theorem inSubgroup_spec (q : G2 Fp) (hq : BnTwist.OnTwist q) (t : G2 Fp)
    (h : g2Xmul q = some t) (hc : (g2_check q t).ok) :
    inSubgroup q = true ↔
      ((X • mkE q hq + mkE q hq) + psiE (X • mkE q hq)) + psiE (psiE (X • mkE q hq)) =
        psiE (psiE (psiE (X • mkE q hq + X • mkE q hq))) := by
  have ht := g2Xmul_spec q t hq h
  have hT : (X • mkE q hq).1 = pt t := by rw [nsmul_val]; exact ht.symm
  generalize X • mkE q hq = T at hT ⊢
  generalize hQ : mkE q hq = Q
  have hQv : Q.1 = pt q := by rw [← hQ]
  have hc' := hc
  rw [g2_check_ok] at hc'
  obtain ⟨o1, o2, o3, o4⟩ := hc'
  have hl : (((T + Q) + psiE T) + psiE (psiE T)).1 =
      pt (chd (chd (chd t q) (frobG2 t)) (frobG2 (frobG2 t))) := by
    have e1 : (T + Q).1 = pt (chd t q) := by
      rw [add_val, hT, hQv, chd_add t q o1]
    have e2 : (psiE T).1 = pt (frobG2 t) := by
      show mapPt Ref.conj C1 C2 T.1 = _; rw [hT]; rfl
    have e3 : (psiE (psiE T)).1 = pt (frobG2 (frobG2 t)) := by
      show mapPt Ref.conj C1 C2 (psiE T).1 = _; rw [e2]; rfl
    show EcGroup.add F2fld 0 (EcGroup.add F2fld 0 (T + Q).1 (psiE T).1) (psiE (psiE T)).1 = _
    rw [e1, e2, e3, chd_add _ _ o2, chd_add _ _ o3]
  have hr : (psiE (psiE (psiE (T + T)))).1 = pt (frobG2 (frobG2 (frobG2 (tan t)))) := by
    have e0 : (T + T).1 = pt (tan t) := by
      show EcGroup.add F2fld 0 T.1 T.1 = _; rw [hT, tan_add t o4]
    show mapPt Ref.conj C1 C2 (mapPt Ref.conj C1 C2 (mapPt Ref.conj C1 C2 (T + T).1)) = _
    rw [e0]; rfl
  have hi : inSubgroup q = true ↔ (g2_check q t).out.1 = 0 ∧ (g2_check q t).out.2 = 0 := by
    unfold inSubgroup
    rw [h]
    simp only []
    rw [BlsG2.opt_ok hc]
    exact bothZero_iff _
  rw [hi, g2_check_ref]
  unfold g2Check
  simp only [sub_zero_iff]
  constructor
  · rintro ⟨ex, ey⟩
    apply EcModule.ext
    rw [hl, hr]
    show EcGroup.Pt.P _ _ = EcGroup.Pt.P _ _
    exact congr (congrArg EcGroup.Pt.P ex) ey
  · intro e
    have e2 := congrArg Subtype.val e
    rw [hl, hr] at e2
    exact EcGroup.Pt.P.inj e2

end

end Hyperdrive.PrecompileProof.G2SubBn
