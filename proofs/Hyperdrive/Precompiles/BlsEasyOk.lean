import Hyperdrive.Precompiles.BlsMillerOk
import Hyperdrive.Precompiles.F12Norm

/-!
# The bls12-381 pairing check without hypotheses

`MillerFinal.bls_check` assumes that the Cairo `miller` succeeds and that
`easy` succeeds (its Fp12 inverse gate's argument `inv12Arg` is nonzero).
Both hold on valid inputs:

- `cairoMillerOf_ok` (BlsMillerOk.lean): the Miller loop's circuits succeed
  when every P has y != 0 and every Q is on the twist with [r] Q = O.
- `miller_unit`: its result f is a unit of Fp12. The driver's accumulator
  starts at 1 and is multiplied by squares and by lines
  (`BlsTower.mulLine_eq`); a line's w^3 coefficient is 1, so it is nonzero
  and, by `F12Norm.inv12Arg_ne`, a unit; products of units are units.
- `unit_arg`: a unit f has `inv12Arg f != 0` (`F12Norm.inv12Arg_ne`: f != 0).

`inv12Arg_ne`'s hypotheses on xi = 1 + u are kernel computations: N(xi) = 2
is neither a square nor a cube mod p (`hcube`, `hsq`, by `Fermat.fpow`).

`bls_check_valid`: PAIRING_CHECK's equation with no hypothesis beyond the
inputs' validity (what the precompile's guards establish).
-/

namespace Hyperdrive.PrecompileProof.BlsEasyOk

open Hyperdrive.PrecompileProof
open Circuit Circuits.Bls Miller BlsMiller BlsG2 BlsRef BlsMillerOk F12Ring
open Lean.Grind

theorem hX : Ref.norm2 BlsTower.X ≠ 0 := by decide +kernel
theorem p3 : blsP % 3 = 1 := by decide +kernel
theorem hcube : Ref.norm2 BlsTower.X ^ ((blsP - 1) / 3) ≠ 1 := by
  rw [← Fermat.fpow_eq _ 384 _ (by decide)]; decide +kernel
theorem hsq : Ref.norm2 BlsTower.X ^ ((blsP - 1) / 2) ≠ 1 := by
  rw [← Fermat.fpow_eq _ 384 _ (by decide)]; decide +kernel

/-- `inv12Arg f != 0` for every nonzero f of bls12-381's Fp12. -/
theorem arg_ne (f : F12 Fp) (hf : ¬ (f.c0 = 0 ∧ f.c1 = 0 ∧ f.c2 = 0 ∧ f.c3 = 0 ∧ f.c4 = 0 ∧ f.c5 = 0)) :
    inv12Arg xi f ≠ 0 :=
  F12Norm.inv12Arg_ne BlsTower.X xi BlsFinal.hxi blsP_prime blsP_mod4 neg_one_ne hX p3 hcube hsq f hf

/-- f is a unit of Fp12. -/
def Unit (f : F12 Fp) : Prop := ∃ g : BlsFinal.G, g * BlsFinal.M f = 1

theorem unit_of_arg {f : F12 Fp} (h : inv12Arg xi f ≠ 0) : Unit f :=
  ⟨_, inv12_mul BlsTower.X xi BlsFinal.hxi blsP_prime f h⟩

theorem unit_arg {f : F12 Fp} (h : Unit f) : inv12Arg xi f ≠ 0 := by
  apply arg_ne
  intro ⟨z0, z1, z2, z3, z4, z5⟩
  obtain ⟨g, hg⟩ := h
  have hz : BlsFinal.M f = 0 := by
    apply F12Ring.ext <;> simp only [BlsFinal.M, c_mk, zero_c] <;> assumption
  rw [hz, Semiring.mul_zero] at hg
  have := congrArg (fun x : BlsFinal.G => x.c.c0) hg
  simp only [zero_c, one_c] at this
  exact absurd this (by decide +kernel)

theorem unit_mul {f g : F12 Fp} (hf : Unit f) (hg : Unit g) : Unit (Tower.F12.mul BlsTower.X f g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, ?_⟩
  show a * b * (BlsFinal.M f * BlsFinal.M g) = 1
  rw [show a * b * (BlsFinal.M f * BlsFinal.M g) = (a * BlsFinal.M f) * (b * BlsFinal.M g) by ring_eq, ha, hb]
  ring_eq

theorem unit_line (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) : Unit (BlsTower.lineAt l t pa pb) := by
  apply unit_of_arg
  apply arg_ne
  intro ⟨_, _, _, z3, _, _⟩
  have e : (BlsTower.lineAt l t pa pb).c3 = Tower.F2.one := rfl
  rw [e] at z3
  exact absurd z3 (by decide +kernel)

theorem unit_mulLine {f : F12 Fp} (hf : Unit f) (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) :
    Unit (mulLine f l t pa pb) := by
  rw [BlsTower.mulLine_eq]
  exact unit_mul hf (unit_line l t pa pb)

theorem unit_one : Unit Tower.F12.one := ⟨1, by show (1 : BlsFinal.G) * 1 = 1; ring_eq⟩

/-- The Miller loop on valid pairs succeeds with a unit of Fp12. -/
theorem miller_unit (prs : List (Pair (G2 Fp) (G1 Fp)))
    (hq : ∀ pr ∈ prs, ∃ h : BlsTwist.OnTwist pr.1, G2SubBls.rB • mkE pr.1 h = 0) :
    (cairoMiller prs).ok ∧ Unit (cairoMiller prs).out := by
  refine miller_spec circOps Unit PR ?_ ?_ ?_ prs unit_one (init_pr prs hq)
  · intro k pr t f hk hf h
    have := dbl_step true k pr t f hk h
    refine ⟨this.1, ?_, this.2⟩
    show Unit (circOps.dblSq f t pr.2).out.1
    rw [dblSq_out, BlsTower.sq12_eq]
    exact unit_mulLine (unit_mul hf hf) _ _ _ _
  · intro k pr t f hk hf h
    have := dbl_step false k pr t f hk h
    refine ⟨this.1, ?_, this.2⟩
    show Unit (circOps.dbl f t pr.2).out.1
    rw [dbl_out]
    exact unit_mulLine hf _ _ _ _
  · intro k pr t f hk h2 hf h
    have := add_step k pr t f hk h2 h
    refine ⟨this.1, ?_, this.2⟩
    rw [add_out]
    exact unit_mulLine hf _ _ _ _

/-- The pairs `pairing` and `kzg` build: the loop succeeds and `easy`'s
inverse gate argument is nonzero. -/
theorem cairoMillerOf_easy (ins : List (G1 Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.1.y ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BlsTwist.OnTwist i.2, G2SubBls.rB • mkE i.2 h = 0) :
    (MillerBlsRef.cairoMillerOf ins).ok ∧ (easy (MillerBlsRef.cairoMillerOf ins).out).ok := by
  refine ⟨cairoMillerOf_ok ins hy hq, ?_⟩
  have hu : Unit (MillerBlsRef.cairoMillerOf ins).out := by
    unfold MillerBlsRef.cairoMillerOf
    rw [circ_bind_out]
    rw [(MillerBlsRef.mapA_pairs ins).1]
    apply (miller_unit _ _).2
    intro pr hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpr
    exact hq i hi
  generalize (MillerBlsRef.cairoMillerOf ins).out = f at hu ⊢
  rw [BlsFinal.easy_ok]
  exact unit_arg hu

/-- PAIRING_CHECK (EIP-2537): for pairs with y_P != 0 and Q on the twist
with [r] Q = O, `final_exp(miller(pairs)) == 1` exactly when the product
of the Miller functions to (p^12 - 1)/r is 1. No assumption on the
circuits. -/
theorem bls_check_valid (ins : List (G1 Fp × G2 Fp)) (hy : ∀ i ∈ ins, i.1.y ≠ 0)
    (hq : ∀ i ∈ ins, ∃ h : BlsTwist.OnTwist i.2, G2SubBls.rB • mkE i.2 h = 0) :
    BlsFinal.M (BlsFinal.finalExp (MillerBlsRef.cairoMillerOf ins).out) = 1 ↔
      MillerAlg.prodL (ins.map (fun i => MillerBlsRef.refMiller (MillerFp12.emb12 blsP BlsTower.X) i.1 i.2))
        ^ MillerFp12.blsN = 1 :=
  MillerFinal.bls_check ins (cairoMillerOf_easy ins hy hq).1 (cairoMillerOf_easy ins hy hq).2

/-! ## KZG (0x0a) -/

section Kzg
open AddCommMonoid AddCommGroup NatModule IntModule

theorem neg_kill {M : Type} [IntModule M] (r : Nat) {b : M} (hb : r • b = 0) : r • (-b) = 0 := by
  have h : r • (-b) + r • b = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
  rw [hb, add_zero] at h
  exact h

theorem kill_lin {M : Type} [IntModule M] (r : Nat) {a b : M} (ha : r • a = 0) (hb : r • b = 0) (y : Nat) :
    r • (a + -(y • b)) = 0 := by
  rw [nsmul_add, ha, zero_add]
  apply neg_kill
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, hb, nsmul_zero]

/-- A point of G1 of order r has y != 0 (else [2] P = O). -/
theorem g1_y_ne (P : G1Bls.G) (hr : G2SubBls.rB • P = 0) (p : G1 Fp) (hp : G1Bls.ofE P = some p) : p.y ≠ 0 := by
  obtain ⟨pt, hon⟩ := P
  cases pt with
  | O => cases hp
  | P x y =>
    have hp' : some (⟨x, y⟩ : G1 Fp) = some p := hp
    cases Option.some.inj hp'
    intro hy0
    have hK := G1Bls.noSmall_of_r (Q := ⟨.P x y, hon⟩) (fun e => by cases congrArg Subtype.val e) hr
    apply hK 2 (by decide) (by decide)
    apply EcModule.ext
    rw [show (2 : Nat) = 1 + 1 from rfl, add_nsmul, one_nsmul]
    show EcGroup.add G1Bls.F 0 (.P x y) (.P x y) = .O
    exact EcGroup.add_opp G1Bls.F 0 rfl (by simp only at hy0; rw [hy0]; ring_eq)

/-- A point of the twist's group with [r] Q = O, as the runtime encodes it. -/
theorem g2_on (Q : BlsG2.G) (hr : G2SubBls.rB • Q = 0) (q : G2 Fp) (hq : BlsG2.ofE Q = some q) :
    ∃ h : BlsTwist.OnTwist q, G2SubBls.rB • mkE q h = 0 := by
  obtain ⟨pt, hon⟩ := Q
  cases pt with
  | O => cases hq
  | P x y =>
    have hq' : some (⟨x, y⟩ : G2 Fp) = some q := hq
    cases Option.some.inj hq'
    exact ⟨(onC_iff _).1 hon, hr⟩

theorem pairOf_valid (P : G1Bls.G) (Q : BlsG2.G) (hP : G2SubBls.rB • P = 0) (hQ : G2SubBls.rB • Q = 0) :
    ∀ i ∈ KzgProof.pairOf (G1Bls.ofE P) (BlsG2.ofE Q),
      i.1.y ≠ 0 ∧ ∃ h : BlsTwist.OnTwist i.2, G2SubBls.rB • mkE i.2 h = 0 := by
  intro i hi
  cases hp : G1Bls.ofE P with
  | none => rw [hp] at hi; simp [KzgProof.pairOf] at hi
  | some p =>
    cases hq : BlsG2.ofE Q with
    | none => rw [hp, hq] at hi; simp [KzgProof.pairOf] at hi
    | some q =>
      rw [hp, hq] at hi
      simp only [KzgProof.pairOf, List.mem_singleton] at hi
      subst hi
      exact ⟨g1_y_ne P hP p hp, g2_on Q hQ q hq⟩

/-- KZG point evaluation (0x0a): for C and W in G1 (what the precompile's
decompression and subgroup checks establish), the check accepts exactly
when no pair is left or EIP-4844's pairing equation holds. No assumption
on the circuits. -/
theorem accepts_valid (C W : G1Bls.G) (z y : Nat) (hC : G2SubBls.rB • C = 0) (hW : G2SubBls.rB • W = 0) :
    KzgProof.accepts (G1Bls.ofE C) (G1Bls.ofE W) z y ↔
      KzgProof.ins (G1Bls.ofE C) (G1Bls.ofE W) z y = [] ∨
        MillerAlg.prodL ((KzgProof.pairOf (G1Bls.ofE (C + -(y • G1Bls.gG))) (BlsG2.ofE (-KzgProof.gG2)) ++
            KzgProof.pairOf (G1Bls.ofE W) (BlsG2.ofE (KzgProof.gTau + -(z • KzgProof.gG2)))).map
          (fun i => MillerBlsRef.refMiller (MillerFp12.emb12 blsP BlsTower.X) i.1 i.2)) ^ MillerFp12.blsN = 1 := by
  have hv : ∀ i ∈ KzgProof.ins (G1Bls.ofE C) (G1Bls.ofE W) z y,
      i.1.y ≠ 0 ∧ ∃ h : BlsTwist.OnTwist i.2, G2SubBls.rB • mkE i.2 h = 0 := by
    rw [KzgProof.ins_eq]
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact pairOf_valid _ _ (kill_lin _ hC G1Bls.gG_r y) (neg_kill _ KzgProof.gG2_r) i hi
    · exact pairOf_valid _ _ hW (kill_lin _ KzgProof.gTau_r KzgProof.gG2_r z) i hi
  obtain ⟨hm, he⟩ := cairoMillerOf_easy _ (fun i hi => (hv i hi).1) (fun i hi => (hv i hi).2)
  exact KzgProof.accepts_iff C W z y hm he

end Kzg

end Hyperdrive.PrecompileProof.BlsEasyOk
