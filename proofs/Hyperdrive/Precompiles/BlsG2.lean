import Hyperdrive.Precompiles.EcModule
import Hyperdrive.Precompiles.BlsMapDriver

/-!
# bls12-381 G2: the runtime's group operations and the cofactor clearing

The G2 code of `runtime/rt/bls.cairo` that `map_g2` (MAP_FP2_TO_G2,
0x11) uses after the isogeny, transcribed 1:1 over the circuits
(Circuits/Bls.lean): `g2_add`, `g2_neg`, `g2_mul`, `g2_xmul` (the chain
of |x| = 0xd201000000010000 over `xsegs`), `g2_xmul_any`, `psi_opt`. An
`Option (G2 Fp)` is a point or infinity (None); a fallible circuit's `?`
(`Result::Err` to None) is `opt`.

The group: `G` = the points of the twist E2: y^2 = x^3 + 4 (1 + I) over
Fp2 (`EcModule.E` with the field `F2fld`), with the affine law
`EcGroup.add`. `ofE` maps a point of G to the runtime's encoding.

- `g2Add_eq`, `g2Neg_eq`: `g2_add` and `g2_neg` are + and - of G, for
  every pair of points (the circuits never fail on the cases `g2_add`
  routes to them).
- `g2Xmul_spec`: when the chain's circuits succeed, `g2_xmul` returns
  [|x|] q; `g2Mul_eq`: `g2_mul q s` is s q (s < 2^256);
  `g2XmulAny_eq`: `g2_xmul_any` is [|x|] q always.
- `psiOpt_eq`: `psi_opt` is psi of RFC 9380 G.3, (x, y) ->
  (conj(x) c1, conj(y) c2); `psiE_add`: psi is a group endomorphism of
  E2 (`EcModule.map_add`); `psi4`: psi^4 - psi^2 + 1 = 0 on E2 (psi^2 =
  (c x, -y) with c a primitive cube root of unity, and (c^2 x, y) +
  (x, y) = (c x, -y): three points on the line Y = y).
- `clearG2_poly`: `map_g2`'s tail (`BlsMapDriver.clearG2`, with these
  operations) is [x^2 - x - 1] Q + [x - 1] psi(Q) + [2] psi^2(Q) (x the
  negative BLS parameter), RFC 9380's h(psi).
- `clearG2_heff_of`: it is [h_eff] Q, h_eff the RFC 9380 8.8.2 constant,
  given the two facts named below. `mapG2_some_of`:
  when the isogeny returns a point q (`mapIso2`, RFC 9380's iso_map of
  SWU(u), BlsMapDriver.lean), `map_g2` u is [h_eff] q.

Two facts are hypotheses here, and theorems in BlsE2Order.lean
(`psiFrob`, `orderE2`, proved by kernel-checked certificates without
Frobenius theory or point counting), which states `clearG2_heff` and
`mapG2_some` with no hypothesis:

- `PsiFrob`: psi satisfies the characteristic polynomial of the p-power
  Frobenius of E: psi^2 - t psi + p = 0 on E2 with t = x + 1 (psi is
  the twisted Frobenius; Galbraith-Scott).
- `OrderE2`: every point of E2(Fp2) is killed by n = h2 r =
  #E2(Fp2) (Lagrange; h2 the G2 cofactor of the BLS12-381 spec,
  n = p^2 + 1 - (t2 - 3 f)/2 with t2 = t^2 - 2 p, 4 p^2 - t2^2 = 3 f^2).

The Frobenius relation alone does not give h_eff: h(X) - h_eff is not in
the ideal (X^2 - t X + p, X^4 - X^2 + 1) of Z[X] (computed), only in
(X^2 - t X + p, X^4 - X^2 + 1, n); the certificate `heffCs` writes
h(X) - h_eff = A(X)(X^2 - t X + p) + B(X)(X^4 - X^2 + 1) + n C(X), and
`EcModule.cert` checks it as one equation of integer lists.
-/

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls BlsMapRef BlsMap EcModule
open Lean.Grind

noncomputable section

set_option maxRecDepth 100000

/-! ## The group -/

theorem blsP_mod4 : blsP % 4 = 3 := by decide
theorem neg_one_ne : (-1 : Fp) ≠ 1 := by decide

/-- Fp2 as a field. -/
abbrev F2fld : EcGroup.Fld (F2 Fp) := fld2 blsP_prime blsP_mod4 neg_one_ne

/-- b of the twist: 4 (1 + I). -/
abbrev bT : F2 Fp := Ref.cst2 BlsRef.b2

/-- The points of E2: y^2 = x^3 + 4 (1 + I) over Fp2, O included. -/
abbrev G := E F2fld 0 bT

/-- The twist is nonsingular: 27 b^2 != 0 in Fp2. -/
theorem ellT : EcGroup.Ell (0 : F2 Fp) bT := EcGroup.ell_of_disc F2fld 0 bT (by decide +kernel) (by decide +kernel)

/-- Associativity of the group law on the twist (`EcGroup.assoc`). -/
theorem assocT : EcGroup.Assoc F2fld 0 bT := EcGroup.assoc F2fld 0 bT ellT

/-- The runtime's encoding: None for O. -/
def ofPt : EcGroup.Pt (F2 Fp) → Option (G2 Fp)
  | .O => none
  | .P x y => some ⟨x, y⟩

def ofE (p : G) : Option (G2 Fp) := ofPt p.1

/-- An affine point as a point of the law. -/
abbrev pt (t : G2 Fp) : EcGroup.Pt (F2 Fp) := .P t.x t.y

theorem onC_iff (t : G2 Fp) : EcGroup.OnC (0 : F2 Fp) bT (pt t) ↔ BlsTwist.OnTwist t := by
  show t.y * t.y = t.x * t.x * t.x + 0 * t.x + bT ↔ t.y * t.y = t.x * t.x * t.x + Ref.cst2 BlsRef.b2
  constructor <;> intro h <;> lin_comb h

/-- A point of the twist as a point of G. -/
abbrev mkE (t : G2 Fp) (h : BlsTwist.OnTwist t) : G := ⟨pt t, (onC_iff t).2 h⟩

theorem ofE_mkE (t : G2 Fp) (h : BlsTwist.OnTwist t) : ofE (mkE t h) = some t := rfl

/-! ## The circuits as chords and tangents -/

/-- `?` on a fallible circuit: its output, or None when an inverse gate
meets 0. -/
def opt {α : Type} (c : Circ α) : Option α := open Classical in if c.ok then some c.out else none

theorem opt_ok {α : Type} {c : Circ α} (h : c.ok) : opt c = some c.out := by
  unfold opt; rw [ite_eq_left h]

theorem opt_some {α : Type} {c : Circ α} {v : α} (h : opt c = some v) : c.ok ∧ c.out = v := by
  unfold opt at h
  by_cases hc : c.ok
  · rw [ite_eq_left hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [ite_eq_right hc] at h; exact absurd h (by simp)

def tan (t : G2 Fp) : G2 Fp := (Ref.tangent t).2
def chd (t q : G2 Fp) : G2 Fp := (Ref.chord t q).2

/-- The argument of a tangent's inverse gate is nonzero. -/
def TanOk (t : G2 Fp) : Prop := norm2 (Ref.add t.y t.y) ≠ 0
/-- The argument of a chord's inverse gate is nonzero. -/
def ChOk (t q : G2 Fp) : Prop := norm2 (Ref.sub q.x t.x) ≠ 0

theorem g2_d1_ok (t : G2 Fp) : (g2_d1 t).ok = TanOk t := by kernel_rfl
theorem g2_d0a_ok (t q : G2 Fp) : (g2_d0a t q).ok = ChOk t q := by kernel_rfl
theorem g2_d1a_ok (t q : G2 Fp) : (g2_d1a t q).ok = (TanOk t ∧ ChOk (tan t) q) := by kernel_rfl
theorem g2_d4_ok (t : G2 Fp) :
    (g2_d4 t).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ TanOk (tan (tan (tan t)))) := by
  kernel_rfl
theorem g2_d4a_ok (t q : G2 Fp) :
    (g2_d4a t q).ok = (TanOk t ∧ TanOk (tan t) ∧ TanOk (tan (tan t)) ∧ TanOk (tan (tan (tan t))) ∧
      ChOk (tan (tan (tan (tan t)))) q) := by
  kernel_rfl

theorem g2_d1_out (t : G2 Fp) : (g2_d1 t).out = tan t := BlsRef.g2_d1_ref t
theorem g2_d0a_out (t q : G2 Fp) : (g2_d0a t q).out = chd t q := BlsRef.g2_d0a_ref t q
theorem g2_d1a_out (t q : G2 Fp) : (g2_d1a t q).out = chd (tan t) q := BlsRef.g2_d1a_ref t q
theorem g2_d4_out (t : G2 Fp) : (g2_d4 t).out = tan (tan (tan (tan t))) := BlsRef.g2_d4_ref t
theorem g2_d4a_out (t q : G2 Fp) : (g2_d4a t q).out = chd (tan (tan (tan (tan t)))) q := BlsRef.g2_d4a_ref t q

theorem norm2_zero : norm2 (0 : F2 Fp) = 0 := rfl

theorem ne_of_norm {v : F2 Fp} (h : norm2 v ≠ 0) : v ≠ 0 := by
  intro e; rw [e] at h; exact h norm2_zero

theorem norm_of_ne {v : F2 Fp} (h : v ≠ 0) : norm2 v ≠ 0 := norm_ne_zero blsP_prime blsP_mod4 neg_one_ne v h

/-- A tangent step is the doubling of the law. -/
theorem tan_add (t : G2 Fp) (h : TanOk t) : EcGroup.add F2fld 0 (pt t) (pt t) = pt (tan t) := by
  obtain ⟨hl, he⟩ := BlsTower.tangent_spec t h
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

/-- A chord step is the sum of the law. -/
theorem chd_add (t q : G2 Fp) (h : ChOk t q) : EcGroup.add F2fld 0 (pt t) (pt q) = pt (chd t q) := by
  obtain ⟨hl, he⟩ := BlsTower.chord_spec t q h
  have hx : ¬ t.x = q.x := by
    intro e; apply ne_of_norm h; show q.x - t.x = 0; rw [e]; ring_eq
  unfold chd
  rw [he]
  generalize (Ref.chord t q).1 = l at hl
  unfold Tower.Chord2 at hl
  rw [EcGroup.add_chord_of F2fld 0 (l := l) hx hl]
  rfl

/-! ## `g2_add`, `g2_neg` -/

/-- `g2_add`, 1:1. -/
def g2Add (p q : Option (G2 Fp)) : Option (G2 Fp) :=
  match p, q with
  | none, q => q
  | some p, none => some p
  | some p, some q =>
    if p.x = q.x then
      if p.y = q.y ∧ p.y ≠ 0 then opt (g2_d1 p) else none
    else opt (g2_d0a p q)

/-- `g2_neg`, 1:1 (`mk_g2` is the pair). -/
def g2Neg (q : Option (G2 Fp)) : Option (G2 Fp) :=
  match q with
  | some q => some ⟨q.x, (f2_neg q.y).out⟩
  | none => none

theorem two_ne : (2 : F2 Fp) ≠ 0 := by decide

theorem dbl_ne {y : F2 Fp} (h : y ≠ 0) : y + y ≠ 0 := by
  have : y + y = 2 * y := by ring_eq
  rw [this]; exact EcGroup.mul_ne F2fld two_ne h

theorem g2Add_eq (p q : G) : g2Add (ofE p) (ofE q) = ofE (p + q) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  show g2Add (ofPt p) (ofPt q) = ofPt (EcGroup.add F2fld 0 p q)
  cases p with
  | O => cases q <;> rfl
  | P x1 y1 =>
    cases q with
    | O => rfl
    | P x2 y2 =>
      show (if x1 = x2 then (if y1 = y2 ∧ y1 ≠ 0 then opt (g2_d1 ⟨x1, y1⟩) else none)
        else opt (g2_d0a ⟨x1, y1⟩ ⟨x2, y2⟩)) = _
      by_cases e : x1 = x2
      · rw [ite_eq_left e]
        by_cases c : y1 = y2 ∧ y1 ≠ 0
        · rw [ite_eq_left c]
          obtain ⟨ey, y0⟩ := c
          subst e ey
          have hok : TanOk ⟨x1, y1⟩ := norm_of_ne (dbl_ne y0)
          rw [opt_ok (by rw [g2_d1_ok]; exact hok), g2_d1_out]
          rw [show EcGroup.Pt.P x1 y1 = pt ⟨x1, y1⟩ from rfl, tan_add _ hok]
          rfl
        · rw [ite_eq_right c]
          have o : y1 + y2 = 0 := by
            apply Classical.byContradiction
            intro o
            have ey := EcGroup.dbl_y F2fld 0 bT hp hq e o
            apply c
            refine ⟨ey, fun y0 => o ?_⟩
            rw [← ey, y0]; ring_eq
          rw [EcGroup.add_opp F2fld 0 e o]; rfl
      · rw [ite_eq_right e]
        have hok : ChOk ⟨x1, y1⟩ ⟨x2, y2⟩ := by
          apply norm_of_ne
          show x2 - x1 ≠ 0
          intro h0; apply e; exact (Ring.sub_eq_zero_iff h0).symm
        rw [opt_ok (by rw [g2_d0a_ok]; exact hok), g2_d0a_out]
        rw [show EcGroup.Pt.P x1 y1 = pt ⟨x1, y1⟩ from rfl, show EcGroup.Pt.P x2 y2 = pt ⟨x2, y2⟩ from rfl,
          chd_add _ _ hok]
        rfl

theorem g2Neg_eq (p : G) : g2Neg (ofE p) = ofE (-p) := by
  obtain ⟨p, hp⟩ := p
  show g2Neg (ofPt p) = ofPt (EcGroup.neg p)
  cases p with
  | O => rfl
  | P x y =>
    show some (⟨x, (f2_neg y).out⟩ : G2 Fp) = some ⟨x, -y⟩
    rw [BlsRef.f2_neg_ref, rneg]

/-! ## psi -/

/-- psi's constants c1, c2. -/
abbrev C1 : F2 Fp := cst2 psiX
abbrev C2 : F2 Fp := cst2 psiY

theorem conj_ring : RingMap (Ref.conj : F2 Fp → F2 Fp) where
  add x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BlsTower.cst0, Field.add_def] <;> ring_eq
  sub x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BlsTower.cst0, Field.sub_def] <;> ring_eq
  mul x y := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BlsTower.cst0, Field.mul_def] <;> ring_eq
  three := by apply F2.ext <;> simp only [Ref.conj, Ref.fneg, BlsTower.cst0, Field.ofNat_def] <;> ring_eq
  inj x y h := by
    have h1 := congrArg F2.a h
    have h2 := congrArg F2.b h
    simp only [Ref.conj, Ref.fneg, BlsTower.cst0] at h1 h2
    apply F2.ext
    · exact h1
    · lin_comb (-1) * h2

theorem psi_cs : C2 * C2 = C1 * C1 * C1 ∧ Ref.conj bT * (C2 * C2) = bT ∧ C2 ≠ 0 ∧ C1 ≠ 0 := by
  decide +kernel

theorem c1_unit : C1 * F2fld.inv C1 = 1 := F2fld.mul_inv _ psi_cs.2.2.2

/-- psi on G: (x, y) -> (conj(x) c1, conj(y) c2). -/
def psiE (p : G) : G :=
  ⟨mapPt Ref.conj C1 C2 p.1, map_on conj_ring psi_cs.2.1 psi_cs.1 p.1 p.2⟩

/-- `psi_opt`, 1:1. -/
def psiOpt (q : Option (G2 Fp)) : Option (G2 Fp) :=
  match q with
  | some q => some (psi q).out
  | none => none

theorem psiOpt_eq (p : G) : psiOpt (ofE p) = ofE (psiE p) := by
  obtain ⟨p, hp⟩ := p
  show psiOpt (ofPt p) = ofPt (mapPt Ref.conj C1 C2 p)
  cases p with
  | O => rfl
  | P x y => show some (psi ⟨x, y⟩).out = _; rw [psi_ref]; rfl

/-- psi is a group endomorphism of E2. -/
theorem psiE_add (p q : G) : psiE (p + q) = psiE p + psiE q :=
  ext (map_add F2fld conj_ring c1_unit psi_cs.1 psi_cs.2.2.1 p.1 q.1 p.2 q.2)

theorem psiE_zero : psiE (0 : G) = 0 := rfl

theorem psiE_neg (p : G) : psiE (-p) = -psiE p := ext (map_neg conj_ring C1 C2 p.1)

theorem psiE_nsmul (p : G) : ∀ n : Nat, psiE (n • p) = n • psiE p
  | 0 => rfl
  | n + 1 => by rw [nsmul_succ, nsmul_succ, psiE_add, psiE_nsmul p n]

theorem psiE_zsmul (p : G) (k : Int) : psiE (k • p) = k • psiE p := by
  match k with
  | .ofNat n => exact psiE_nsmul p n
  | .negSucc n =>
    show psiE (-((n + 1) • p)) = -((n + 1) • psiE p)
    rw [psiE_neg, psiE_nsmul]

/-! ## `g2_xmul`: the chain of |x| -/

/-- |x|, x = -0xd201000000010000 the BLS parameter. -/
abbrev X0 : Nat := 0xd201000000010000

/-- `xsegs`: runs of k doublings, each followed by an addition of the
base when a. -/
def xsegs : List (Nat × Bool) := [(1, true), (2, true), (3, true), (9, true), (32, true), (16, false)]

/-- `while k > 4 { t = d4(t)?; k -= 4; }` -/
def loop4 {T : Type} (d4 : T → Option T) : Nat → T → Option (T × Nat)
  | k + 5, t => (d4 t).bind (loop4 d4 (k + 1))
  | k, t => some (t, k)

/-- `while k > 1 { t = d1(t)?; k -= 1; }` -/
def loop1 {T : Type} (d1 : T → Option T) : Nat → T → Option T
  | k + 2, t => (d1 t).bind (loop1 d1 (k + 1))
  | _, t => some t

/-- One segment (k, a) of `g2_xmul`'s loop body. -/
def seg {T : Type} (d1 d4 d1a d4a : T → Option T) (k : Nat) (a : Bool) (t : T) : Option T :=
  (loop4 d4 k t).bind fun tk =>
    if !a then d4 tk.1 else if tk.2 = 4 then d4a tk.1 else (loop1 d1 tk.2 tk.1).bind d1a

def chain {T : Type} (d1 d4 d1a d4a : T → Option T) : List (Nat × Bool) → T → Option T
  | [], t => some t
  | s :: ss, t => (seg d1 d4 d1a d4a s.1 s.2 t).bind (chain d1 d4 d1a d4a ss)

/-- `g2_xmul(q)`, 1:1: `t = q`, then the segments of `xsegs`. -/
def g2Xmul (q : G2 Fp) : Option (G2 Fp) :=
  chain (fun t => opt (g2_d1 t)) (fun t => opt (g2_d4 t)) (fun t => opt (g2_d1a t q)) (fun t => opt (g2_d4a t q))
    xsegs q

/-- The chain on multiples: d1 m = 2 m, d4 m = 16 m, d1a m = 2 m + 1, d4a m = 16 m + 1. -/
def chainN (segs : List (Nat × Bool)) (m : Nat) : Option Nat :=
  chain (fun m => some (2 * m)) (fun m => some (16 * m)) (fun m => some (2 * m + 1)) (fun m => some (16 * m + 1))
    segs m

theorem chainN_x : chainN xsegs 1 = some X0 := by decide

section Sim
variable {T S : Type} (R : T → S → Prop)

def Sim (f : T → Option T) (g : S → Option S) : Prop :=
  ∀ t s t', R t s → f t = some t' → ∃ s', g s = some s' ∧ R t' s'

theorem loop4_sim {d4 : T → Option T} {e4 : S → Option S} (h : Sim R d4 e4) :
    ∀ k t s tk, R t s → loop4 d4 k t = some tk → ∃ s', loop4 e4 k s = some (s', tk.2) ∧ R tk.1 s'
  | k + 5, t, s, tk, hr, ht => by
    simp only [loop4] at ht ⊢
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨s1, e1, r1⟩ := h t s t1 hr h1
    rw [e1, Option.bind_some]
    exact loop4_sim h (k + 1) t1 s1 tk r1 h2
  | 0, t, s, tk, hr, ht => by
    simp only [loop4] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 1, t, s, tk, hr, ht => by
    simp only [loop4] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 2, t, s, tk, hr, ht => by
    simp only [loop4] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 3, t, s, tk, hr, ht => by
    simp only [loop4] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 4, t, s, tk, hr, ht => by
    simp only [loop4] at ht; cases ht; exact ⟨s, rfl, hr⟩

theorem loop1_sim {d1 : T → Option T} {e1 : S → Option S} (h : Sim R d1 e1) :
    ∀ k t s t', R t s → loop1 d1 k t = some t' → ∃ s', loop1 e1 k s = some s' ∧ R t' s'
  | k + 2, t, s, t', hr, ht => by
    simp only [loop1] at ht ⊢
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨s1, e1, r1⟩ := h t s t1 hr h1
    rw [e1, Option.bind_some]
    exact loop1_sim h (k + 1) t1 s1 t' r1 h2
  | 0, t, s, t', hr, ht => by
    simp only [loop1] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | 1, t, s, t', hr, ht => by
    simp only [loop1] at ht; cases ht; exact ⟨s, rfl, hr⟩

theorem chain_sim {d1 d4 d1a d4a : T → Option T} {e1 e4 e1a e4a : S → Option S}
    (h1 : Sim R d1 e1) (h4 : Sim R d4 e4) (h1a : Sim R d1a e1a) (h4a : Sim R d4a e4a) :
    ∀ segs t s t', R t s → chain d1 d4 d1a d4a segs t = some t' →
      ∃ s', chain e1 e4 e1a e4a segs s = some s' ∧ R t' s'
  | [], t, s, t', hr, ht => by simp only [chain] at ht; cases ht; exact ⟨s, rfl, hr⟩
  | sg :: ss, t, s, t', hr, ht => by
    simp only [chain] at ht ⊢
    obtain ⟨t1, hs, hc⟩ := Option.bind_eq_some_iff.1 ht
    unfold seg at hs ⊢
    obtain ⟨tk, hl, hb⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨s0, el, r0⟩ := loop4_sim R h4 sg.1 t s tk hr hl
    rw [el, Option.bind_some]
    have hs1 : ∃ s1, (if !sg.2 then e4 s0 else if tk.2 = 4 then e4a s0 else (loop1 e1 tk.2 s0).bind e1a) = some s1 ∧
        R t1 s1 := by
      revert hb
      split
      · exact h4 _ _ _ r0
      · split
        · exact h4a _ _ _ r0
        · intro hb
          obtain ⟨t2, hl1, ha⟩ := Option.bind_eq_some_iff.1 hb
          obtain ⟨s2, e2, r2⟩ := loop1_sim R h1 tk.2 tk.1 s0 t2 r0 hl1
          rw [e2, Option.bind_some]
          exact h1a _ _ _ r2 ha
    obtain ⟨s1, e1', r1⟩ := hs1
    rw [e1', Option.bind_some]
    exact chain_sim h1 h4 h1a h4a ss t1 s1 t' r1 hc

end Sim

section Xmul
variable (Q : EcGroup.Pt (F2 Fp)) (hQ : EcGroup.OnC 0 bT Q)

abbrev sm (m : Nat) : EcGroup.Pt (F2 Fp) := EcGroup.smul F2fld 0 Q m

/-- t is the multiple m Q. -/
def Mul (t : G2 Fp) (m : Nat) : Prop := pt t = sm Q m

include hQ in
theorem tan_mul {t : G2 Fp} {m : Nat} (h : TanOk t) (hr : Mul Q t m) : Mul Q (tan t) (2 * m) := by
  unfold Mul at *
  rw [← tan_add t h, hr, ← EcGroup.smul_add F2fld 0 bT ellT Q hQ, Nat.two_mul]

theorem chd_mul {t q : G2 Fp} {m : Nat} (h : ChOk t q) (hr : Mul Q t m) (hq : pt q = Q) :
    Mul Q (chd t q) (m + 1) := by
  unfold Mul at *
  rw [← chd_add t q h, hr, hq]; rfl

include hQ in
theorem d1_sim : Sim (Mul Q) (fun t => opt (g2_d1 t)) (fun m => some (2 * m)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := opt_some ht
  rw [g2_d1_ok] at hok
  rw [← ho, g2_d1_out]
  exact ⟨_, rfl, tan_mul Q hQ hok hr⟩

include hQ in
theorem d4_sim : Sim (Mul Q) (fun t => opt (g2_d4 t)) (fun m => some (16 * m)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := opt_some ht
  rw [g2_d4_ok] at hok
  obtain ⟨o1, o2, o3, o4⟩ := hok
  rw [← ho, g2_d4_out]
  refine ⟨_, rfl, ?_⟩
  have := tan_mul Q hQ o4 (tan_mul Q hQ o3 (tan_mul Q hQ o2 (tan_mul Q hQ o1 hr)))
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

include hQ in
theorem d1a_sim (q : G2 Fp) (hq : pt q = Q) : Sim (Mul Q) (fun t => opt (g2_d1a t q)) (fun m => some (2 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := opt_some ht
  rw [g2_d1a_ok] at hok
  obtain ⟨o1, o2⟩ := hok
  rw [← ho, g2_d1a_out]
  exact ⟨_, rfl, chd_mul Q o2 (tan_mul Q hQ o1 hr) hq⟩

include hQ in
theorem d4a_sim (q : G2 Fp) (hq : pt q = Q) : Sim (Mul Q) (fun t => opt (g2_d4a t q)) (fun m => some (16 * m + 1)) := by
  intro t m t' hr ht
  obtain ⟨hok, ho⟩ := opt_some ht
  rw [g2_d4a_ok] at hok
  obtain ⟨o1, o2, o3, o4, o5⟩ := hok
  rw [← ho, g2_d4a_out]
  refine ⟨_, rfl, ?_⟩
  have := chd_mul Q o5 (tan_mul Q hQ o4 (tan_mul Q hQ o3 (tan_mul Q hQ o2 (tan_mul Q hQ o1 hr)))) hq
  rwa [show 2 * (2 * (2 * (2 * m))) = 16 * m by omega] at this

end Xmul

/-- When its circuits succeed, `g2_xmul` returns [|x|] q. -/
theorem g2Xmul_spec (q t : G2 Fp) (hq : BlsTwist.OnTwist q)
    (h : g2Xmul q = some t) : pt t = EcGroup.smul F2fld 0 (pt q) X0 := by
  have hQ := (onC_iff q).2 hq
  have r0 : Mul (pt q) q 1 := (EcGroup.smul_one F2fld 0 (pt q)).symm
  obtain ⟨m, hm, hr⟩ := chain_sim (Mul (pt q)) (d1_sim _ hQ) (d4_sim _ hQ) (d1a_sim _ hQ q rfl)
    (d4a_sim _ hQ q rfl) xsegs q 1 t r0 h
  have e : chainN xsegs 1 = some m := hm
  rw [chainN_x] at e
  cases e
  exact hr

/-! ## `g2_mul`, `g2_xmul_any` -/

/-- The first loop of `g2_mul`: `while bit != 0 && s & bit == 0 { bit /= 2 }`
from bit = 2^255, as the number i of bit positions left (bit = 2^(i - 1);
`s & bit != 0` is bit i - 1 of s). -/
def skipBits (s : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if s / 2 ^ i % 2 = 1 then i + 1 else skipBits s i

/-- The second loop: `acc = g2_add(acc, acc); if s & bit != 0 { acc =
g2_add(acc, q) }; bit /= 2`. -/
def mulLoop (q : Option (G2 Fp)) (s : Nat) : Nat → Option (G2 Fp) → Option (G2 Fp)
  | 0, acc => acc
  | i + 1, acc =>
    let acc := g2Add acc acc
    let acc := if s / 2 ^ i % 2 = 1 then g2Add acc q else acc
    mulLoop q s i acc

/-- `g2_mul(q, s)`, double-and-add from the top set bit. -/
def g2Mul (q : Option (G2 Fp)) (s : Nat) : Option (G2 Fp) := mulLoop q s (skipBits s 256) none

theorem skipBits_mod (s : Nat) : ∀ i, s % 2 ^ skipBits s i = s % 2 ^ i
  | 0 => rfl
  | i + 1 => by
    simp only [skipBits]
    split
    · rfl
    · rename_i h
      rw [skipBits_mod s i, Nat.mod_pow_succ]
      have : s / 2 ^ i % 2 = 0 := by omega
      rw [this, Nat.mul_zero, Nat.add_zero]

theorem ofE_zero : ofE (0 : G) = none := rfl

open AddCommMonoid AddCommGroup NatModule IntModule in
theorem mulLoop_eq (q : G) (s : Nat) :
    ∀ i (A : G), mulLoop (ofE q) s i (ofE A) = ofE (2 ^ i • A + (s % 2 ^ i) • q)
  | 0, A => by
    letI := intModule assocT
    show ofE A = ofE (1 • A + (s % 1) • q)
    rw [Nat.mod_one, one_nsmul, zero_nsmul, add_zero]
  | i + 1, A => by
    letI := intModule assocT
    simp only [mulLoop]
    rw [g2Add_eq]
    have step : (if s / 2 ^ i % 2 = 1 then g2Add (ofE (A + A)) (ofE q) else ofE (A + A)) =
        ofE (A + A + (s / 2 ^ i % 2) • q) := by
      split
      · rename_i h; rw [g2Add_eq, h, one_nsmul]
      · rename_i h
        have : s / 2 ^ i % 2 = 0 := by omega
        rw [this, zero_nsmul, add_zero]
    rw [step, mulLoop_eq q s i]
    congr 1
    rw [Nat.mod_pow_succ, Nat.pow_succ, Nat.mul_two, add_nsmul, add_nsmul, mul_nsmul, nsmul_add, nsmul_add]
    rw [add_assoc, add_assoc, add_assoc, add_comm ((s % 2 ^ i) • q)]

/-- `g2_mul q s` is s q (s < 2^256). -/
theorem g2Mul_eq (q : G) (s : Nat) (hs : s < 2 ^ 256) :
    g2Mul (ofE q) s = ofE (s • q) := by
  letI := intModule assocT
  unfold g2Mul
  rw [← ofE_zero, mulLoop_eq, NatModule.nsmul_zero, AddCommMonoid.zero_add, skipBits_mod, Nat.mod_eq_of_lt hs]

theorem ofE_val (p : G) : ofE p = ofPt p.1 := rfl

theorem xmul_some (q : G2 Fp) (hq : BlsTwist.OnTwist q) (t : G2 Fp)
    (h : g2Xmul q = some t) : some t = ofE (X0 • mkE q hq) := by
  rw [ofE_val, nsmul_val, ← g2Xmul_spec q t hq h]; rfl

/-- `g2_xmul_any`, 1:1. -/
def g2XmulAny (q : Option (G2 Fp)) : Option (G2 Fp) :=
  match q with
  | none => none
  | some qq =>
    match g2Xmul qq with
    | some t => some t
    | none => g2Mul q 0xd201000000010000

/-- `g2_xmul_any` is [|x|] q for every point. -/
theorem g2XmulAny_eq (q : G) : g2XmulAny (ofE q) = ofE (X0 • q) := by
  letI := intModule assocT
  obtain ⟨p, hp⟩ := q
  cases p with
  | O =>
    show none = ofE (X0 • (0 : G))
    rw [NatModule.nsmul_zero]; rfl
  | P x y =>
    show (match g2Xmul ⟨x, y⟩ with | some t => some t | none => g2Mul (ofE ⟨.P x y, hp⟩) X0) = _
    cases h : g2Xmul ⟨x, y⟩ with
    | some t => exact xmul_some ⟨x, y⟩ ((onC_iff ⟨x, y⟩).1 hp) t h
    | none => exact g2Mul_eq _ _ (by decide +kernel)

/-! ## psi^4 - psi^2 + 1 = 0 on E2 -/

/-- RFC 9380's psi2 constant c, a primitive cube root of unity. -/
abbrev cc : F2 Fp := cst2 (psi2c, 0)

theorem cc_cube : cc * cc + cc + 1 = 0 ∧ cc * cc ≠ 1 ∧ bT ≠ 0 := by decide +kernel

theorem psi2_val (x y : F2 Fp) (h : EcGroup.OnC (0 : F2 Fp) bT (.P x y)) :
    (psiE (psiE ⟨.P x y, h⟩)).1 = .P (x * cc) (-y) := by
  have e := psi_psi ⟨x, y⟩
  show EcGroup.Pt.P (psiR (psiR ⟨x, y⟩)).x (psiR (psiR ⟨x, y⟩)).y = _
  rw [e]

/-- psi^4(R) + R = psi^2(R): (c^2 x, y) + (x, y) = (c x, -y). -/
theorem psi4 (R : G) : psiE (psiE (psiE (psiE R))) + R = psiE (psiE R) := by
  obtain ⟨p, hp⟩ := R
  cases p with
  | O => rfl
  | P x y =>
    obtain ⟨hc, hc2, hb⟩ := cc_cube
    apply ext
    have e2 := psi2_val x y hp
    have hp2 := (psiE (psiE ⟨.P x y, hp⟩)).2
    have e4 : (psiE (psiE (psiE (psiE ⟨.P x y, hp⟩)))).1 = .P (x * cc * cc) (-(-y)) := by
      have := psi2_val (x * cc) (-y) (by rw [← e2]; exact hp2)
      rw [← this]
      congr 3
      exact ext e2
    show EcGroup.add F2fld 0 (psiE (psiE (psiE (psiE ⟨.P x y, hp⟩)))).1 (EcGroup.Pt.P x y) =
      (psiE (psiE ⟨.P x y, hp⟩)).1
    rw [e4, e2]
    by_cases hx : x * cc * cc = x
    · have x0 : x = 0 := by
        have h1 : x * (cc * cc - 1) = 0 := by lin_comb hx
        exact EcGroup.no_zero_div F2fld h1 (fun h0 => hc2 (Ring.sub_eq_zero_iff h0))
      subst x0
      have hy : y ≠ 0 := by
        intro h0
        have h' : y * y = 0 * 0 * 0 + 0 * 0 + bT := hp
        rw [h0] at h'
        exact hb (by lin_comb (-1) * h')
      rw [show (0 : F2 Fp) * cc * cc = 0 by ring_eq, show -(-y) = y by ring_eq]
      rw [EcGroup.add_dbl_of F2fld 0 (l := 0) (dbl_ne hy) (by ring_eq)]
      simp only [EcGroup.tx, EcGroup.ty]
      congr 1 <;> ring_eq
    · rw [EcGroup.add_chord_of F2fld 0 (l := 0) hx (by ring_eq)]
      simp only [EcGroup.tx, EcGroup.ty]
      congr 1
      · lin_comb (-x) * hc
      · ring_eq

/-! ## The cofactor clearing -/

/-- The trace of Frobenius minus one, negated: t = x + 1 = -(|x| - 1). -/
abbrev nE2 : Nat :=
  0x5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddfa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5 *
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- h_eff of RFC 9380 8.8.2 (BLS12381G2). -/
abbrev hEff : Nat :=
  0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

/-- Hypothesis (Frobenius): psi satisfies psi^2 - t psi + p = 0 on E2,
t = x + 1 = -(|x| - 1) the trace of the p-power Frobenius of E: psi is
the Frobenius of E carried to E2 by the twist (untwist-Frobenius-twist,
Galbraith-Scott), so it has the same characteristic polynomial. -/
def PsiFrob : Prop :=
  ∀ R : G, (blsP : Int) • R + (((X0 : Int) - 1) • psiE R + psiE (psiE R)) = 0

/-- Hypothesis (order): n = h2 r = #E2(Fp2) kills every point of E2
(Lagrange, with the point count of the twist). -/
def OrderE2 : Prop := ∀ R : G, (nE2 : Int) • R = 0

/-- f^i. -/
def iter (f : G → G) : Nat → G → G
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- psi^i R. -/
def atoms (R : G) (i : Nat) : G := iter psiE i R

theorem atoms_succ (R : G) : (fun i => atoms R (i + 1)) = atoms (psiE R) := rfl

theorem iter_comm (R : G) : ∀ i : Nat, psiE (iter psiE i R) = iter psiE i (psiE R)
  | 0 => rfl
  | i + 1 => iter_comm (psiE R) i

theorem atoms_zero (R : G) : atoms R 0 = R := rfl

theorem ev_rep (v : List Int) : ∀ (i : Nat) (R : G),
    (letI := intModule assocT; EcModule.ev (List.replicate i 0 ++ v) (atoms R)) =
      (letI := intModule assocT; EcModule.ev v (atoms (iter psiE i R)))
  | 0, R => rfl
  | i + 1, R => by
    letI := intModule assocT
    rw [List.replicate_succ, List.cons_append, ev_shift, atoms_succ, ev_rep v i]
    rfl

theorem ev_zeros (A : Nat → G) :
    ∀ (k : Nat), (letI := intModule assocT; EcModule.ev (List.replicate k 0) A) = 0
  | 0 => rfl
  | k + 1 => by
    letI := intModule assocT
    rw [List.replicate_succ, ev_shift, ev_zeros _ k]

theorem ev_pad (k : Nat) :
    ∀ (v : List Int) (A : Nat → G),
      (letI := intModule assocT; EcModule.ev (v ++ List.replicate k 0) A) = (letI := intModule assocT; EcModule.ev v A)
  | [], A => ev_zeros A k
  | c :: v, A => by
    letI := intModule assocT
    show c • A 0 + EcModule.ev (v ++ List.replicate k 0) _ = c • A 0 + EcModule.ev v _
    rw [ev_pad k v]

section Vec

open AddCommMonoid AddCommGroup IntModule

/-- f^2 + (|x| - 1) f + p: the Frobenius relation at psi^i. -/
def relF (i : Nat) : List Int := List.replicate i 0 ++ [(blsP : Int), (X0 : Int) - 1, 1]
/-- psi^4 - psi^2 + 1 at psi^i. -/
def relG (i : Nat) : List Int := List.replicate i 0 ++ [1, 0, -1, 0, 1]
/-- n at psi^i. -/
def relN (i : Nat) : List Int := List.replicate i 0 ++ [(nE2 : Int)]

def rels : List (List Int) := [relF 0, relF 1, relF 2, relF 3, relG 0, relG 1, relN 0, relN 1]

/-- h(psi) - h_eff with h(X) = (x^2 - x - 1) + (x - 1) X + 2 X^2, x = -|x|. -/
def heffD : List Int := [((X0 * X0 + X0 - 1 : Nat) : Int) - (hEff : Int), -((X0 : Int) + 1), 2]

/-- The certificate: h(X) - h_eff = A(X) (X^2 + (|x| - 1) X + p) +
B(X) (X^4 - X^2 + 1) + n C(X); the coefficients of A (degree 3), B and
C (degree 1). Found by lattice reduction in Z[X]/(X^2 - t X + p)
(scripts outside the repository; the kernel checks the result). -/
def heffCs : List Int :=
  [-283671284959990961914416931100880763245527330498438971753616931640623702063091013192583535867694378533597632045609730361519031752490588481965767891599993432024228667694052278446799139608250916906717171584138323950216064104885964957945527342296857474545895368086120462476771498351274106144322892061387156767743095256142079875433528980746855237156101734147860077861304371918949536943038925666677350472973585737746389766664317150134354328648998690961292768492241195913306682566098,
   -36303077166161992309314089487704094102341453010491899285224004414172168508064002997531531926399181009332442307578944809636259493490621704869379322248462174544270169666879419944597896145601082952427461031619841348025036127539287559218011592750626210517071693992593887763152504923972847591798114119185763410084640867461311342697611970224177409588205296443689111140215971180679699288885934633495584247040,
   70875126856996586718839998125684659583884161573911906352530198003965504860189648190723743640762027121338692128801502467209381977081674926063977638242254573746649864073548995022257114924967661513568918435757458080451701814699977726284227770068634841860974812217134006107976978666829313992645952710806262105692034927741784312483641751807383188453966724226501954960,
   9070305441081079305891758276669250881543995310215391005101791216623901909950420868333298162238563845513024242144970791474647080796074726224959278319796024579672573604232434654075348358760438132500826181638501534114477641435098947907817847783670994190991244521170728428002266576777159660,
   -70875126856996586718839998125684659583884161573911906352667453278356938394020170754107034195932325867135081288216979812494014667176918427937676900703414891240313599084471144457755665163146729555545587117126262054391293998398275959892665781980199265641358913636568900197972326226133724343392370319780223750652806170793046033857791571973529176419240126082710579620,
   -9070305441081079305891758276669250881543995310215391005101791216623901909950420868333298162238563845513024242144970791474647080796074726224959278319796024579672573604232434654075348358760438132500826181638501534114477641435098947907817847783670994190991244521170728428002266576777159660,
   70875126856996586718839998125684659583884161573911906352392942729574071326355070667260910977277070365603152044466532022549053205455967460125082626734757017150437422458415260219072345664467761836651396719253076390134199495637365595344308497417516605084443799016338175067644483950949674850335181944530393686124786091583533936029916836250812655256782645705830341560,
   9070305441081079306427689979635310036280952198188712441441282296683183647147047916495373122037450532592811875661610077953195134882615068413531319925101529880239046666282968510248127324287335102509528132787708379486323189996193414812975097985957531345371359799721992833099892355034375205]

theorem heff_cert : heffD ++ List.replicate 3 0 = lin heffCs rels := by decide +kernel

theorem rels_zero (hF : PsiFrob) (hN : OrderE2) (R : G) :
    ∀ v ∈ rels, (letI := intModule assocT; EcModule.ev v (atoms R)) = 0 := by
  letI := intModule assocT
  have hf : ∀ i, EcModule.ev (relF i) (atoms R) = 0 := by
    intro i
    rw [relF, ev_rep _]
    generalize iter psiE i R = S
    simp only [EcModule.ev, one_zsmul, add_zero]
    exact hF S
  have hg : ∀ i, EcModule.ev (relG i) (atoms R) = 0 := by
    intro i
    rw [relG, ev_rep _]
    generalize iter psiE i R = S
    simp only [EcModule.ev, one_zsmul, zero_zsmul, add_zero, zero_add, neg_zsmul]
    show S + (-(psiE (psiE S)) + psiE (psiE (psiE (psiE S)))) = 0
    rw [add_left_comm, add_comm S, psi4, neg_add_cancel]
  have hn : ∀ i, EcModule.ev (relN i) (atoms R) = 0 := by
    intro i
    rw [relN, ev_rep _]
    generalize iter psiE i R = S
    simp only [EcModule.ev, add_zero]
    exact hN S
  intro v hv
  simp only [rels, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h <;> subst h
  · exact hf 0
  · exact hf 1
  · exact hf 2
  · exact hf 3
  · exact hg 0
  · exact hg 1
  · exact hn 0
  · exact hn 1

end Vec

/-! ## `map_g2`'s tail is [h_eff] -/

/-- Any map that commutes with the four operations commutes with
`clearG2`. -/
theorem clearG2_hom {A B : Type} (f : A → B) (addA : A → A → A) (negA xA psiA : A → A)
    (addB : B → B → B) (negB xB psiB : B → B) (hadd : ∀ x y, f (addA x y) = addB (f x) (f y))
    (hneg : ∀ x, f (negA x) = negB (f x)) (hx : ∀ x, f (xA x) = xB (f x)) (hpsi : ∀ x, f (psiA x) = psiB (f x))
    (q : A) : f (BlsMapDriver.clearG2 addA negA xA psiA q) = BlsMapDriver.clearG2 addB negB xB psiB (f q) := by
  simp only [BlsMapDriver.clearG2, hadd, hneg, hx, hpsi]

/-- The runtime's `clearG2` is the group's. -/
theorem clearG2_ofE (q : G) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (ofE q) =
      ofE (BlsMapDriver.clearG2 (· + ·) (fun p => -p) (fun p => X0 • p) psiE q) :=
  (clearG2_hom ofE _ _ _ _ _ _ _ _ (fun x y => (g2Add_eq x y).symm) (fun x => (g2Neg_eq x).symm)
    (fun x => (g2XmulAny_eq x).symm) (fun x => (psiOpt_eq x).symm) q).symm

/-- `clearG2` on coefficient vectors over (Q, psi Q, psi^2 Q, ...). -/
def clearVec : List Int :=
  BlsMapDriver.clearG2 vadd (vsmul (-1)) (vsmul (X0 : Int)) (fun v => 0 :: v) [1]

/-- h(psi) = (x^2 - x - 1) + (x - 1) psi + 2 psi^2 with x = -|x|. -/
theorem clearVec_eq : clearVec = [((X0 * X0 + X0 - 1 : Nat) : Int), -((X0 : Int) + 1), 2] := by decide +kernel

theorem clearVec_heff : clearVec = vadd heffD [(hEff : Int)] := by decide +kernel

section
open AddCommMonoid AddCommGroup IntModule

theorem psiE_ev (P : G) (v : List Int) :
    psiE (letI := intModule assocT; EcModule.ev v (atoms P)) = (letI := intModule assocT; EcModule.ev (0 :: v) (atoms P)) := by
  letI := intModule assocT
  rw [ev_map psiE psiE_add psiE_zero (fun k x => psiE_zsmul x k), ev_shift]
  congr 1
  funext i
  exact iter_comm P i

/-- The group's `clearG2` is h(psi) Q. -/
theorem clearG2_vec (P : G) :
    BlsMapDriver.clearG2 (· + ·) (fun p => -p) (fun p => X0 • p) psiE P =
      (letI := intModule assocT; EcModule.ev clearVec (atoms P)) := by
  letI := intModule assocT
  have h := clearG2_hom (fun v => EcModule.ev v (atoms P)) vadd (vsmul (-1)) (vsmul (X0 : Int)) (fun v => 0 :: v)
    (· + ·) (fun p => -p) (fun p => X0 • p) psiE
    (fun x y => ev_vadd x y _)
    (fun x => by rw [ev_vsmul, neg_zsmul, one_zsmul])
    (fun x => by rw [ev_vsmul]; rfl)
    (fun x => (psiE_ev P x).symm) [1]
  rw [clearVec, h, ev_single]
  rfl

end

/-- `map_g2`'s tail, with the runtime's operations, is RFC 9380's h(psi):
[x^2 - x - 1] Q + [x - 1] psi(Q) + [2] psi^2(Q), x = -|x|. -/
theorem clearG2_poly (q : G) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (ofE q) =
      ofE (((X0 * X0 + X0 - 1 : Nat) : Int) • q + ((-((X0 : Int) + 1)) • psiE q + (2 : Int) • psiE (psiE q))) := by
  letI := intModule assocT
  rw [clearG2_ofE, clearG2_vec, clearVec_eq]
  simp only [EcModule.ev, AddCommMonoid.add_zero]
  rfl

/-- `map_g2`'s tail is [h_eff] Q, h_eff of RFC 9380 8.8.2, given
the Frobenius relation of psi and the group order. -/
theorem clearG2_heff_of (hF : PsiFrob) (hN : OrderE2) (q : G) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (ofE q) = ofE (hEff • q) := by
  letI := intModule assocT
  rw [clearG2_ofE, clearG2_vec, clearVec_heff, ev_vadd]
  have h0 : EcModule.ev heffD (atoms q) = 0 := by
    rw [← ev_pad 3]
    exact cert (atoms q) rels (rels_zero hF hN q) _ heffCs heff_cert
  rw [h0, AddCommMonoid.zero_add, ev_one_nat, atoms_zero]

/-- [h_eff] q in the runtime's encoding. -/
def heffPt (q : G2 Fp) : Option (G2 Fp) := ofPt (EcGroup.smul F2fld 0 (pt q) hEff)

theorem heffPt_def (q : G2 Fp) : ofPt (EcGroup.smul F2fld 0 (pt q) hEff) = heffPt q := rfl

theorem ofE_nsmul (n : Nat) (q : G2 Fp) (hq : BlsTwist.OnTwist q) :
    ofE (n • mkE q hq) = ofPt (EcGroup.smul F2fld 0 (pt q) n) := rfl

/-- On an affine point of the twist: the same, [h_eff] q with `smul` of
EcScalar (`heffPt`). -/
theorem clearG2_heff_pt_of (hF : PsiFrob) (hN : OrderE2) (q : G2 Fp)
    (hq : BlsTwist.OnTwist q) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (some q) = heffPt q := by
  rw [show some q = ofE (mkE q hq) from rfl, clearG2_heff_of hF hN, ofE_nsmul]
  exact heffPt_def q

/-- `map_g2(u)`, 1:1: SWU and the isogeny (`BlsMapDriver.mapIso2`: None
when a denominator of the isogeny vanishes), then the tail. -/
def mapG2 (u : F2 Fp) : Option (G2 Fp) :=
  (BlsMapDriver.mapIso2 u).bind fun q => BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (some q)

/-- `map_g2(u)` is [h_eff] of the isogeny's point (RFC 9380 iso_map of
map_to_curve_simple_swu(u), `BlsMapDriver.mapIso2_spec`), and None (the
identity) when the isogeny's denominator vanishes: RFC 9380's
map_to_curve then clear_cofactor. Given `PsiFrob` and
`OrderE2` (theorems in BlsE2Order.lean: `mapG2_some`). -/
theorem mapG2_def (u : F2 Fp) : mapG2 u =
    (BlsMapDriver.mapIso2 u).bind fun q => BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (some q) := rfl

theorem mapG2_some_of (hF : PsiFrob) (hN : OrderE2) (u : F2 Fp) (q : G2 Fp)
    (h : BlsMapDriver.mapIso2 u = some q) : mapG2 u = heffPt q := by
  have e := clearG2_heff_pt_of hF hN q (BlsMapDriver.mapIso2_spec u q h).2.2
  rw [mapG2_def, h, Option.bind_some]
  exact e

end

end Hyperdrive.PrecompileProof.BlsG2
