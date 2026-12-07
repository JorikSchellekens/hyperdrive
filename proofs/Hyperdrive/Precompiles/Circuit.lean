import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Generalize
import Hyperdrive.Precompiles.PrimeCerts

/-!
# The modular-arithmetic circuits: model

The runtime's elliptic-curve and pairing code (`runtime/rt/pairing.cairo`,
`runtime/rt/bls.cairo`, the `ecdsa` module of `runtime/rt/precompile.cairo`)
runs on `core::circuit`: a function builds a circuit of `circuit_add`,
`circuit_sub`, `circuit_mul` and `circuit_inverse` gates over inputs given
as `u384` (four 96-bit limbs), evaluates it modulo a `CircuitModulus` and
reads the outputs. The transcriptions (Circuits/*.lean, generated from the
Cairo by crates/hd-cairo/tests/circuits_lean.rs) model this as arithmetic
in `Fin p`:

- a gate is `+`, `-`, `*` of `Fin p` (addition, subtraction, multiplication
  mod p), or `inv` (the inverse mod p; `inv 0 = 0` is never used, see `ok`);
- an input `u384 { limb0: l0, .. }` is `u384 l0 l1 l2 l3`, the value
  `l0 + 2^96 l1 + 2^192 l2 + 2^288 l3` mod p; a runtime input is a `Fin p`
  (the guards keep inputs below p: Guards.lean);
- a circuit returns `Circ`: its outputs and `ok`, the condition under which
  `eval` succeeds: every inverse gate's argument is nonzero. Otherwise the
  Cairo function panics (`.unwrap()`) or returns None.

Trusted (corelib and the AddMod/MulMod builtins): `eval` computes each gate
mod the modulus, fails exactly when an inverse gate meets a non-invertible
value, and `get_output` returns the reduced residue. With p prime (the
`*_prime` theorems) the inverse of a nonzero value is its field inverse
(`mul_inv`).

Fields used by the specs: `F2 α` = α[u]/(u^2 + 1) (`a + b u`), `F12 α` =
F2[w]/(w^6 - xi) (`c0 + c1 w + ... + c5 w^5`), points as pairs of
coordinates.
-/

/-- `kernel_rfl` closes `a = b` with `Eq.refl a`, leaving the definitional
equality to the kernel (the elaborator's own check unfolds the large
circuit terms far more slowly). The kernel still checks it: a false
`kernel_rfl` fails with a kernel type mismatch. -/
syntax (name := kernelRfl) "kernel_rfl" : tactic

open Lean Elab Tactic Meta in
@[tactic kernelRfl] def evalKernelRfl : Tactic := fun _ => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (α, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
  let u ← getLevel α
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) α a)
  replaceMainGoal []

/-- `gen_inv` replaces every `Circuit.inv e` in the goal and the
hypotheses by a fresh variable (the facts about it stay as hypotheses),
so that `grind` treats the inverses as atoms. -/
syntax (name := genInv) "gen_inv" : tactic

open Lean Elab Tactic Meta in
@[tactic genInv] def evalGenInv : Tactic := fun _ => do
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    let g ← getMainGoal
    let found ← g.withContext do
      let mut cands : Array Expr := #[(← instantiateMVars (← g.getType))]
      for d in (← getLCtx) do
        if !d.isImplementationDetail then cands := cands.push (← instantiateMVars d.type)
      let mut r : Option Expr := none
      for c in cands do
        if r.isNone then
          r := c.find? (fun e => e.isAppOfArity `Hyperdrive.PrecompileProof.Circuit.inv 3)
      return r
    let some e := found | return
    let hyps ← g.withContext do
      let mut hs : Array FVarId := #[]
      for d in (← getLCtx) do
        if !d.isImplementationDetail && ((← instantiateMVars d.type).find? (· == e)).isSome then
          hs := hs.push d.fvarId
      return hs
    let (_, _, g') ← g.withContext <| g.generalizeHyp #[{ expr := e, xName? := `I }] hyps
    replaceMainGoal [g']

namespace Hyperdrive.PrecompileProof.Circuit

open Hyperdrive.PrecompileProof

/-! ## The moduli -/

/-- bn254 (alt_bn128) base field. -/
abbrev bnP : Nat := 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
/-- bls12-381 base field. -/
abbrev blsP : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
/-- secp256k1 base field. -/
abbrev k1P : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
/-- secp256r1 (P-256) base field. -/
abbrev r1P : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

instance : NeZero bnP := ⟨by decide⟩
instance : NeZero blsP := ⟨by decide⟩
instance : NeZero k1P := ⟨by decide⟩
instance : NeZero r1P := ⟨by decide⟩

theorem bnP_prime : Prime.IsPrime bnP := Prime.bn254_p_prime
theorem blsP_prime : Prime.IsPrime blsP := Prime.bls12_p_prime
theorem k1P_prime : Prime.IsPrime k1P := Prime.secp256k1_p_prime
theorem r1P_prime : Prime.IsPrime r1P := Prime.secp256r1_p_prime

/-! ## Values -/

/-- The value of four 96-bit limbs. -/
def u384N (l0 l1 l2 l3 : Nat) : Nat := l0 + 2 ^ 96 * l1 + 2 ^ 192 * l2 + 2 ^ 288 * l3

/-- A constant circuit input `u384 { limb0: l0, .. }`, written `cst v` with
v = l0 + 2^96 l1 + 2^192 l2 + 2^288 l3 (the generator reads the limbs as
24-digit hex strings, most significant first); also the generator's
`c.const(v)`. -/
def cst {n : Nat} [NeZero n] (v : Nat) : Fin n := Fin.ofNat n v

/-- A literal constant is the numeral. -/
@[simp] theorem cst_ofNat {n : Nat} [NeZero n] (k : Nat) :
    (cst (OfNat.ofNat k) : Fin n) = OfNat.ofNat k := rfl

/-- `x` with x^-1 x = 1 if there is one, else 0. -/
noncomputable def inv {n : Nat} [NeZero n] (a : Fin n) : Fin n :=
  open Classical in if h : ∃ b : Fin n, a * b = 1 then Classical.choose h else 0

/-- A circuit run: `ok` holds when `eval` succeeds (no inverse of zero). -/
structure Circ (α : Type) where
  ok : Prop
  out : α

@[ext] structure F2 (α : Type) where
  a : α
  b : α
deriving DecidableEq

@[ext] structure F12 (α : Type) where
  c0 : F2 α
  c1 : F2 α
  c2 : F2 α
  c3 : F2 α
  c4 : F2 α
  c5 : F2 α
deriving DecidableEq

/-- An affine point on the twist (coordinates in F2). -/
@[ext] structure G2 (α : Type) where
  x : F2 α
  y : F2 α
deriving DecidableEq

/-- An affine point (coordinates in the base field). -/
@[ext] structure G1 (α : Type) where
  x : α
  y : α
deriving DecidableEq

abbrev Pt := G1

/-- Karabina's compressed cyclotomic element (f2, f4, f1, f5). -/
@[ext] structure K4 (α : Type) where
  g1 : F2 α
  g2 : F2 α
  g3 : F2 α
  g5 : F2 α
deriving DecidableEq

/-! ## Inverses mod a prime -/

theorem exists_inv (n : Nat) (hp : Prime.IsPrime n) (a : Nat) (ha : a % n ≠ 0) : ∃ b, b < n ∧ a * b % n = 1 := by
  have n2 := hp.two_le
  apply Classical.byContradiction
  intro hno
  have hne : ∀ b, b < n → a * b % n ≠ 1 := fun b hb h => hno ⟨b, hb, h⟩
  let f := fun i => if a * i % n = 0 then 0 else a * i % n - 1
  have inj : ∀ i j, i < n → j < n → a * i % n = a * j % n → i = j := by
    intro i j hi hj e
    rcases Nat.lt_trichotomy i j with h | h | h
    · have hm : (a * j - a * i) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq e.symm
      rw [← Nat.mul_sub] at hm
      rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero hm) with d | d
      · exact absurd (Nat.mod_eq_zero_of_dvd d) ha
      · have := Nat.le_of_dvd (by omega) d; omega
    · exact h
    · have hm : (a * i - a * j) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq e
      rw [← Nat.mul_sub] at hm
      rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero hm) with d | d
      · exact absurd (Nat.mod_eq_zero_of_dvd d) ha
      · have := Nat.le_of_dvd (by omega) d; omega
  have := Prime.pigeon (n - 1) n f
    (by
      intro i hi
      have := Nat.mod_lt (a * i) (show 0 < n by omega)
      simp only [f]; split <;> omega)
    (by
      intro i j hi hj e
      apply inj i j hi hj
      have h1 := hne i hi
      have h2 := hne j hj
      simp only [f] at e
      split at e <;> split at e <;> omega)
  omega

theorem mul_inv {n : Nat} [NeZero n] (hp : Prime.IsPrime n) (a : Fin n) (ha : a ≠ 0) : a * inv a = 1 := by
  have n2 := hp.two_le
  have : ∃ b : Fin n, a * b = 1 := by
    have av : a.val % n ≠ 0 := by
      rw [Nat.mod_eq_of_lt a.isLt]
      intro h; exact ha (Fin.ext (by rw [h]; rfl))
    obtain ⟨b, hb, e⟩ := exists_inv n hp a.val av
    refine ⟨⟨b, hb⟩, Fin.ext ?_⟩
    rw [Fin.val_mul, e]
    show 1 = 1 % n
    rw [Nat.mod_eq_of_lt (by omega)]
  unfold inv
  split
  · rename_i h; exact Classical.choose_spec h
  · contradiction

end Hyperdrive.PrecompileProof.Circuit
