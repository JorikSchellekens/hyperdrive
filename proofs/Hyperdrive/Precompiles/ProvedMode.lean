import Hyperdrive.Precompiles.G2Subgroup
import Hyperdrive.Precompiles.BlsE2Order

/-!
# The proved mode: subgroup checks by [r] q = O, cofactor clearing by [h_eff]

With hyperdrive.toml `[precompiles] proved_g2 = true` the bls12-381 and
bn254 precompiles compute the definitions instead of the endomorphism
shortcuts, with operations proved here to be the group law. The default
shortcuts are proved to the same statements too (SubgroupOrder.lean,
BnE2Order.lean, G1Order.lean, BlsE2Order.lean), so the proofs do not
need this mode:

- `ProvedMode.mulLoop_eq`, `mul_eq`, `mulWide_eq`: the double-and-add
  loops of `g1_mul`, `g2_mul` and `g2_mul_wide`, over any encoding whose
  addition is the group's, compute s q (s < 2^256; for `g2_mul_wide` the
  number whose base-2^256 digits are the limbs).
- bls12-381 MAP_FP2_TO_G2 (`map_g2_heff`, runtime/rt/bls.cairo):
  `BlsG2.mapG2Heff_some`: when the isogeny returns a point q
  (`BlsMapDriver.mapIso2`, RFC 9380's iso_map of SWU(u)), the output is
  [h_eff] q, RFC 9380's clear_cofactor; None (the identity) otherwise.
  The default `map_g2` reaches the same value through h(psi)
  (`BlsG2.mapG2Heff_eq_mapG2`).
- bls12-381 G1 (`in_g1_r`): `G1Bls.g1Add_eq`, `g1Mul_eq`: `g1_add` and
  `g1_mul` are + and s p on y^2 = x^3 + 4 over Fp; `inG1R_iff`: the check
  is true exactly when r p = O.
- bls12-381 G2 (`in_g2_r`): `G2SubBls.inG2R_iff`: true exactly when
  r q = O, by `BlsG2.g2Mul_eq`.
- bn254 G2 (`in_subgroup_r`, runtime/rt/pairing.cairo): `G2SubBn.g2Add_eq`,
  `g2Mul_eq`: `g2_add` and `g2_mul` are + and s q on the twist;
  `inSubgroupR_iff`: true exactly when r q = O.

r q = O is the definition of membership in the order-r subgroup (r
prime; EcOrder.lean `ord_dvd`: then q = O or q has order r).
-/

namespace Hyperdrive.PrecompileProof.ProvedMode

open Hyperdrive.PrecompileProof
open EcGroup EcModule
open Lean.Grind

/-! ## Double-and-add over an encoding of the group -/

section Generic
variable {α : Type} [CommRing α] [DecidableEq α] {F : Fld α} {a b : α}
variable {P : Type} (enc : E F a b → P) (add : P → P → P)

/-- The loop of `g1_mul` / `g2_mul` after its leading zeros, and of each
limb of `g2_mul_wide`: i bit positions left (bit i - 1 of s is
`s & bit != 0`): `acc = add(acc, acc); if bit set { acc = add(acc, q) }`. -/
def mulLoop (q : P) (s : Nat) : Nat → P → P
  | 0, acc => acc
  | i + 1, acc =>
    let acc := add acc acc
    let acc := if s / 2 ^ i % 2 = 1 then add acc q else acc
    mulLoop q s i acc

/-- `g1_mul(q, s)` / `g2_mul(q, s)`: skip the leading zeros of s (from bit
255, `BlsG2.skipBits`), then the loop from infinity `o`. -/
def mul (o : P) (q : P) (s : Nat) : P := mulLoop add q s (BlsG2.skipBits s 256) o

/-- `g2_mul_wide(q, limbs)`: the loop over all 256 bits of each limb,
most significant limb first, from infinity `o`. -/
def mulWide (o : P) (q : P) (limbs : List Nat) : P := limbs.foldl (fun acc l => mulLoop add q l 256 acc) o

/-- The number whose base-2^256 digits (most significant first) are the limbs. -/
def wideVal (limbs : List Nat) : Nat := limbs.foldl (fun n l => n * 2 ^ 256 + l) 0

variable (hA : Assoc F a b) (hadd : ∀ x y, add (enc x) (enc y) = enc (x + y))
include hA hadd

open AddCommMonoid AddCommGroup NatModule IntModule in
theorem mulLoop_eq (q : E F a b) (s : Nat) :
    ∀ i (A : E F a b), mulLoop add (enc q) s i (enc A) = enc (2 ^ i • A + (s % 2 ^ i) • q)
  | 0, A => by
    letI := intModule hA
    show enc A = enc (1 • A + (s % 1) • q)
    rw [Nat.mod_one, one_nsmul, zero_nsmul, add_zero]
  | i + 1, A => by
    letI := intModule hA
    simp only [mulLoop]
    rw [hadd]
    have step : (if s / 2 ^ i % 2 = 1 then add (enc (A + A)) (enc q) else enc (A + A)) =
        enc (A + A + (s / 2 ^ i % 2) • q) := by
      split
      · rename_i h; rw [hadd, h, one_nsmul]
      · rename_i h
        have : s / 2 ^ i % 2 = 0 := by omega
        rw [this, zero_nsmul, add_zero]
    rw [step, mulLoop_eq q s i]
    congr 1
    rw [Nat.mod_pow_succ, Nat.pow_succ, Nat.mul_two, add_nsmul, add_nsmul, mul_nsmul, nsmul_add, nsmul_add]
    rw [add_assoc, add_assoc, add_assoc, add_comm ((s % 2 ^ i) • q)]

/-- The loop with its leading zeros skipped is s q (s < 2^256). -/
theorem mul_eq (o : P) (ho : enc 0 = o) (q : E F a b) (s : Nat) (hs : s < 2 ^ 256) :
    mul add o (enc q) s = enc (s • q) := by
  letI := intModule hA
  unfold mul
  rw [← ho, mulLoop_eq enc add hA hadd, NatModule.nsmul_zero, AddCommMonoid.zero_add, BlsG2.skipBits_mod,
    Nat.mod_eq_of_lt hs]

open AddCommMonoid AddCommGroup NatModule IntModule in
theorem mulWide_fold (q : E F a b) :
    ∀ (limbs : List Nat) (n : Nat), (∀ l ∈ limbs, l < 2 ^ 256) →
      limbs.foldl (fun acc l => mulLoop add (enc q) l 256 acc) (enc (n • q)) =
        enc (limbs.foldl (fun n l => n * 2 ^ 256 + l) n • q)
  | [], n, _ => rfl
  | l :: ls, n, h => by
    letI := intModule hA
    simp only [List.foldl_cons]
    rw [mulLoop_eq enc add hA hadd, Nat.mod_eq_of_lt (h l (by simp)), ← mul_nsmul, ← add_nsmul, Nat.mul_comm]
    exact mulWide_fold q ls _ (fun l' hl => h l' (by simp [hl]))

/-- `g2_mul_wide` is (the limbs' value) q. -/
theorem mulWide_eq (o : P) (ho : enc 0 = o) (q : E F a b) (limbs : List Nat) (h : ∀ l ∈ limbs, l < 2 ^ 256) :
    mulWide add o (enc q) limbs = enc (wideVal limbs • q) := by
  unfold mulWide wideVal
  rw [← ho, show (0 : E F a b) = (0 : Nat) • q from rfl]
  exact mulWide_fold enc add hA hadd q limbs 0 h

end Generic

end Hyperdrive.PrecompileProof.ProvedMode

/-! ## bls12-381 G2: `map_g2_heff` and `in_g2_r` -/

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls EcModule ProvedMode

noncomputable section

/-- `heff_limbs()`: h_eff in 256-bit limbs, most significant first. -/
def heffLimbs : List Nat :=
  [0xbc69f08f2ee75b3584c6a0ea91b3528, 0x88e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b0,
   0x2ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551]

theorem heffLimbs_val : wideVal heffLimbs = hEff := by decide

theorem heffLimbs_lt : ∀ l ∈ heffLimbs, l < 2 ^ 256 := by decide

/-- `g2_mul_wide(q, limbs)`, 1:1. -/
def g2MulWide (q : Option (G2 Fp)) (limbs : List Nat) : Option (G2 Fp) := mulWide g2Add none q limbs

theorem g2MulWide_eq (q : G) (limbs : List Nat) (h : ∀ l ∈ limbs, l < 2 ^ 256) :
    g2MulWide (ofE q) limbs = ofE (wideVal limbs • q) :=
  mulWide_eq ofE g2Add assocT g2Add_eq none rfl q limbs h

/-- `map_g2_heff(u)`, 1:1: the isogeny's point (`map_iso2`), then
`g2_mul_wide` by h_eff. -/
def mapG2Heff (u : F2 Fp) : Option (G2 Fp) :=
  (BlsMapDriver.mapIso2 u).bind fun q => g2MulWide (some q) heffLimbs

/-- `map_g2_heff(u)` is [h_eff] of the isogeny's point (RFC 9380's
iso_map of map_to_curve_simple_swu(u), `BlsMapDriver.mapIso2_spec`):
RFC 9380's clear_cofactor(P) = h_eff * P, with no hypothesis. -/
theorem mapG2Heff_some (u : F2 Fp) (q : G2 Fp) (h : BlsMapDriver.mapIso2 u = some q) :
    mapG2Heff u = heffPt q := by
  have hq := (BlsMapDriver.mapIso2_spec u q h).2.2
  unfold mapG2Heff
  rw [h, Option.bind_some, show some q = ofE (mkE q hq) from rfl, g2MulWide_eq _ _ heffLimbs_lt,
    heffLimbs_val, ofE_nsmul]
  exact heffPt_def q

/-- When a denominator of the isogeny vanishes, the output is None (the
identity), as in `map_g2`. -/
theorem mapG2Heff_none (u : F2 Fp) (h : BlsMapDriver.mapIso2 u = none) : mapG2Heff u = none := by
  unfold mapG2Heff; rw [h]; rfl

/-- On every input both maps agree (`mapG2_some`, with the Frobenius
relation and the order of the twist proved in BlsE2Order.lean): the
proved mode returns the same point as the default. -/
theorem mapG2Heff_eq_mapG2 (u : F2 Fp) : mapG2Heff u = mapG2 u := by
  cases h : BlsMapDriver.mapIso2 u with
  | none => rw [mapG2Heff_none u h, mapG2_def, h]; rfl
  | some q => rw [mapG2Heff_some u q h, mapG2_some u q h]

end

end Hyperdrive.PrecompileProof.BlsG2

namespace Hyperdrive.PrecompileProof.G2SubBls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule BlsG2

noncomputable section

/-- r, the order of G1 and G2 (`R` in rt/bls.cairo). -/
abbrev rB : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- The runtime's encoding is None exactly at O. -/
theorem ofE_none (p : G) : ofE p = none ↔ p = 0 := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | O => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | P x y => exact ⟨fun h => absurd h (by simp [ofE, ofPt]), fun h => absurd (congrArg Subtype.val h) (by simp)⟩

/-- `in_g2_r(q)`, 1:1: `g2_mul(q, R)` is None. -/
def inG2R (q : Option (G2 Fp)) : Bool :=
  match g2Mul q rB with
  | some _ => false
  | none => true

/-- `in_g2_r` is true exactly when r q = O in the group of the twist (q = O
included): the definition of q in G2. -/
theorem inG2R_iff (q : G) : inG2R (ofE q) = true ↔ rB • q = 0 := by
  rw [← ofE_none]
  unfold inG2R
  rw [g2Mul_eq q rB (by decide)]
  cases ofE (rB • q) <;> simp

end

end Hyperdrive.PrecompileProof.G2SubBls

/-! ## bls12-381 G1: `g1_add`, `g1_mul`, `in_g1_r` -/

namespace Hyperdrive.PrecompileProof.G1Bls

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls EcModule BlsRef BlsTower ProvedMode
open Lean.Grind

noncomputable section

set_option maxRecDepth 100000

abbrev F : EcGroup.Fld Fp := EcScalar.fld blsP_prime

/-- y^2 = x^3 + 4 is nonsingular over Fp. -/
theorem ell : EcGroup.Ell (0 : Fp) 4 := EcGroup.ell_of_disc F 0 4 (by decide) (by decide)

/-- Associativity of the group law on G1's curve (`EcGroup.assoc`). -/
theorem assocG : EcGroup.Assoc F 0 4 := EcGroup.assoc F 0 4 ell

/-- The points of y^2 = x^3 + 4 over Fp, O included. -/
abbrev G := E F 0 4

/-- The runtime's encoding: None for O. -/
def ofPt : EcGroup.Pt Fp → Option (G1 Fp)
  | .O => none
  | .P x y => some ⟨x, y⟩

def ofE (p : G) : Option (G1 Fp) := ofPt p.1

/-- `g1_add`, 1:1. -/
def g1Add (p q : Option (G1 Fp)) : Option (G1 Fp) :=
  match p, q with
  | none, q => q
  | some p, none => some p
  | some p, some q =>
    if p.x = q.x then
      if p.y = q.y ∧ p.y ≠ 0 then BlsG2.opt (g1_d1 p) else none
    else BlsG2.opt (g1_d0a p q)

theorem two_ne : (2 : Fp) ≠ 0 := by decide

theorem dbl_ne {y : Fp} (h : y ≠ 0) : y + y ≠ 0 := by
  have : y + y = 2 * y := by ring_eq
  rw [this]; exact EcGroup.mul_ne F two_ne h

theorem g1Add_eq (p q : G) : g1Add (ofE p) (ofE q) = ofE (p + q) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  show g1Add (ofPt p) (ofPt q) = ofPt (EcGroup.add F 0 p q)
  cases p with
  | O => cases q <;> rfl
  | P x1 y1 =>
    cases q with
    | O => rfl
    | P x2 y2 =>
      show (if x1 = x2 then (if y1 = y2 ∧ y1 ≠ 0 then BlsG2.opt (g1_d1 ⟨x1, y1⟩) else none)
        else BlsG2.opt (g1_d0a ⟨x1, y1⟩ ⟨x2, y2⟩)) = _
      by_cases e : x1 = x2
      · rw [ite_eq_left e]
        by_cases c : y1 = y2 ∧ y1 ≠ 0
        · rw [ite_eq_left c]
          obtain ⟨ey, y0⟩ := c
          subst e ey
          have hok : (g1_d1 ⟨x1, y1⟩).ok := by rw [g1_d1_ok]; exact dbl_ne y0
          obtain ⟨l, hl, ho⟩ := g1_d1_eq _ hok
          rw [BlsG2.opt_ok hok, ho]
          rw [EcGroup.add_dbl_of F 0 (l := l) (dbl_ne y0) (by unfold Tower.Tangent1 at hl; lin_comb hl)]
          rfl
        · rw [ite_eq_right c]
          have o : y1 + y2 = 0 := by
            apply Classical.byContradiction
            intro o
            have ey := EcGroup.dbl_y F 0 4 hp hq e o
            apply c
            refine ⟨ey, fun y0 => o ?_⟩
            rw [← ey, y0]; ring_eq
          rw [EcGroup.add_opp F 0 e o]; rfl
      · rw [ite_eq_right e]
        have hok : (g1_d0a ⟨x1, y1⟩ ⟨x2, y2⟩).ok := by
          rw [g1_d0a_ok]
          show x2 - x1 ≠ 0
          intro h0; apply e; exact (Ring.sub_eq_zero_iff h0).symm
        obtain ⟨l, hl, ho⟩ := g1_d0a_eq _ _ hok
        rw [BlsG2.opt_ok hok, ho]
        rw [EcGroup.add_chord_of F 0 (l := l) e (by unfold Tower.Chord1 at hl; exact hl)]
        rfl

/-- `g1_mul(p, s)`, double-and-add from the top set bit. -/
def g1Mul (p : Option (G1 Fp)) (s : Nat) : Option (G1 Fp) := mul g1Add none p s

/-- `g1_mul p s` is s p (s < 2^256). -/
theorem g1Mul_eq (p : G) (s : Nat) (hs : s < 2 ^ 256) : g1Mul (ofE p) s = ofE (s • p) :=
  mul_eq ofE g1Add assocG g1Add_eq none rfl p s hs

theorem ofE_none (p : G) : ofE p = none ↔ p = 0 := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | O => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | P x y => exact ⟨fun h => absurd h (by simp [ofE, ofPt]), fun h => absurd (congrArg Subtype.val h) (by simp)⟩

/-- `in_g1_r(p)`, 1:1: `g1_mul(p, R)` is None. -/
def inG1R (p : Option (G1 Fp)) : Bool :=
  match g1Mul p G2SubBls.rB with
  | some _ => false
  | none => true

/-- `in_g1_r` is true exactly when r p = O (p = O included): the
definition of p in G1. -/
theorem inG1R_iff (p : G) : inG1R (ofE p) = true ↔ G2SubBls.rB • p = 0 := by
  rw [← ofE_none]
  unfold inG1R
  rw [g1Mul_eq p G2SubBls.rB (by decide)]
  cases ofE (G2SubBls.rB • p) <;> simp

end

end Hyperdrive.PrecompileProof.G1Bls

/-! ## bn254 G2: `g2_add`, `g2_mul`, `in_subgroup_r` -/

namespace Hyperdrive.PrecompileProof.G2SubBn

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bn254 BnRef EcModule ProvedMode
open Lean.Grind

noncomputable section

set_option maxRecDepth 100000

theorem g2_d0a_ok (t q : G2 Fp) : (g2_d0a t q).ok = ChOk t q := by kernel_rfl
theorem g2_d0a_out (t q : G2 Fp) : (g2_d0a t q).out = chd t q := g2_d0a_ref t q

theorem norm_of_ne {v : F2 Fp} (h : v ≠ 0) : norm2 v ≠ 0 := norm_ne_zero bnP_prime bnP_mod4 neg_one_ne v h

/-- The runtime's encoding: None for O. -/
def ofPt : EcGroup.Pt (F2 Fp) → Option (G2 Fp)
  | .O => none
  | .P x y => some ⟨x, y⟩

def ofE (p : G) : Option (G2 Fp) := ofPt p.1

/-- `g2_add`, 1:1. -/
def g2Add (p q : Option (G2 Fp)) : Option (G2 Fp) :=
  match p, q with
  | none, q => q
  | some p, none => some p
  | some p, some q =>
    if p.x = q.x then
      if p.y = q.y ∧ p.y ≠ 0 then BlsG2.opt (g2_d1 p) else none
    else BlsG2.opt (g2_d0a p q)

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
      show (if x1 = x2 then (if y1 = y2 ∧ y1 ≠ 0 then BlsG2.opt (g2_d1 ⟨x1, y1⟩) else none)
        else BlsG2.opt (g2_d0a ⟨x1, y1⟩ ⟨x2, y2⟩)) = _
      by_cases e : x1 = x2
      · rw [ite_eq_left e]
        by_cases c : y1 = y2 ∧ y1 ≠ 0
        · rw [ite_eq_left c]
          obtain ⟨ey, y0⟩ := c
          subst e ey
          have hok : TanOk ⟨x1, y1⟩ := norm_of_ne (dbl_ne y0)
          rw [BlsG2.opt_ok (by rw [g2_d1_ok]; exact hok), g2_d1_out]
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
        rw [BlsG2.opt_ok (by rw [g2_d0a_ok]; exact hok), g2_d0a_out]
        rw [show EcGroup.Pt.P x1 y1 = pt ⟨x1, y1⟩ from rfl, show EcGroup.Pt.P x2 y2 = pt ⟨x2, y2⟩ from rfl,
          chd_add _ _ hok]
        rfl

/-- `g2_mul(q, s)`, double-and-add from the top set bit. -/
def g2Mul (q : Option (G2 Fp)) (s : Nat) : Option (G2 Fp) := mul g2Add none q s

/-- `g2_mul q s` is s q (s < 2^256). -/
theorem g2Mul_eq (q : G) (s : Nat) (hs : s < 2 ^ 256) : g2Mul (ofE q) s = ofE (s • q) :=
  mul_eq ofE g2Add assocT g2Add_eq none rfl q s hs

theorem ofE_none (p : G) : ofE p = none ↔ p = 0 := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | O => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | P x y => exact ⟨fun h => absurd h (by simp [ofE, ofPt]), fun h => absurd (congrArg Subtype.val h) (by simp)⟩

/-- r, the order of G2 (`R` in rt/pairing.cairo). -/
abbrev rN : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

/-- `in_subgroup_r(q)`, 1:1: `g2_mul(Some(q), R)` is None. -/
def inSubgroupR (q : G2 Fp) : Bool :=
  match g2Mul (some q) rN with
  | some _ => false
  | none => true

/-- For q on the twist, `in_subgroup_r(q)` is true exactly when r q = O:
the definition of q in G2. -/
theorem inSubgroupR_iff (q : G2 Fp) (hq : BnTwist.OnTwist q) : inSubgroupR q = true ↔ rN • mkE q hq = 0 := by
  rw [← ofE_none]
  unfold inSubgroupR
  rw [show some q = ofE (mkE q hq) from rfl, g2Mul_eq _ rN (by decide)]
  cases ofE (rN • mkE q hq) <;> simp

end

end Hyperdrive.PrecompileProof.G2SubBn
