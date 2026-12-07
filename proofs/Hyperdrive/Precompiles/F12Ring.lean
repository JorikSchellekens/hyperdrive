import Hyperdrive.Precompiles.Field
import Hyperdrive.Precompiles.CircuitRef

/-!
# Fp12 as a commutative ring

`R12 n xi` is `F12 (Fin n)` with Tower.lean's product `F12.mul xi` (the
product in F2[w]/(w^6 - xi)), as a type of its own so that it carries a
`Lean.Grind.CommRing` instance (`commRing`) and a power `f ^ k` (repeated
multiplication). The ring axioms are coordinate identities over Fp2,
closed by `ring_eq` with Fp2 values as atoms (Field.lean makes Fp2 a
commutative ring).

`mul_def` is the product written out (`F12.mul` is a fold over the
schoolbook coefficients); `conj` (w -> -w) and `sig z` (w -> z w, z^6 = 1)
are multiplicative (`conj_mul`, `sig_mul`); `pow_mul'`, `pow_mod` and
`eq_one_of_bezout` are the monoid laws the final exponentiation needs.

For a curve's `Xi` whose `mulxi` is multiplication by X:

- `mul12_eq`, `sq12_eq`, `conj12_eq`: the generator's compositions are
  the ring operations.
- `Cyc z f`: f conj(f) = 1 and sig(sig f) f = sig f (the equations
  f^(p^4 - p^2 + 1) = 1 gives, FinalFrob.lean); closed under products and
  powers (`Cyc.mul`, `Cyc.pow`).
- `cycSq_eq`: the Granger-Scott squaring is f^2 when sig(sig f) f = sig f.
- `ksq_compress` (a ring identity), `ksq_iter`: k compressed squarings of
  a cyclotomic f are the compression of f^(2^k); `kdec_compress`: the
  decompression recovers a cyclotomic f when its inverse gate's argument
  `kdecArg` is nonzero (n prime).
- `inv12_mul`: `inv12 f` is the inverse of f when the argument of its
  inverse gate `inv12Arg` is nonzero (n prime).
-/

/-- Remove metadata annotations from an expression (`simp` can leave them
in a goal, and `ring_eq`'s reification does not look through them). -/
partial def Hyperdrive.PrecompileProof.F12Ring.stripMData (e : Lean.Expr) : Lean.Expr :=
  e.replace fun e => if let .mdata _ b := e then some (stripMData b) else none

/-- `strip_mdata`: the goal without metadata (a definitional change). -/
syntax (name := stripMDataTac) "strip_mdata" : tactic

open Lean Elab Tactic Meta in
@[tactic stripMDataTac] def evalStripMData : Tactic := fun _ => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  replaceMainGoal [← g.replaceTargetDefEq (Hyperdrive.PrecompileProof.F12Ring.stripMData t)]

namespace Hyperdrive.PrecompileProof.F12Ring

open Hyperdrive.PrecompileProof
open Circuit Tower Field

set_option linter.unusedSectionVars false

/-- Fp12 with a fixed xi. -/
def R12 (n : Nat) (_xi : F2 (Fin n)) : Type := F12 (Fin n)

variable {n : Nat} [NeZero n] {xi : F2 (Fin n)}

/-- An `F12` value as an element of `R12 n xi`. -/
def mk (n : Nat) (xi : F2 (Fin n)) (f : F12 (Fin n)) : R12 n xi := f

/-- Its coefficients. -/
def R12.c (f : R12 n xi) : F12 (Fin n) := f

instance : Add (R12 n xi) := ⟨fun f g =>
  (⟨f.c.c0 + g.c.c0, f.c.c1 + g.c.c1, f.c.c2 + g.c.c2, f.c.c3 + g.c.c3, f.c.c4 + g.c.c4, f.c.c5 + g.c.c5⟩ : F12 (Fin n))⟩
instance : Sub (R12 n xi) := ⟨fun f g =>
  (⟨f.c.c0 - g.c.c0, f.c.c1 - g.c.c1, f.c.c2 - g.c.c2, f.c.c3 - g.c.c3, f.c.c4 - g.c.c4, f.c.c5 - g.c.c5⟩ : F12 (Fin n))⟩
instance : Neg (R12 n xi) := ⟨fun f =>
  (⟨-f.c.c0, -f.c.c1, -f.c.c2, -f.c.c3, -f.c.c4, -f.c.c5⟩ : F12 (Fin n))⟩
instance : Mul (R12 n xi) := ⟨fun f g => F12.mul xi f.c g.c⟩
/-- An element of Fp2 as an element of Fp12. -/
def emb (a : F2 (Fin n)) : R12 n xi := (⟨a, 0, 0, 0, 0, 0⟩ : F12 (Fin n))
instance (k : Nat) : OfNat (R12 n xi) k := ⟨emb (OfNat.ofNat k)⟩
instance : NatCast (R12 n xi) := ⟨fun k => emb (k : F2 (Fin n))⟩
instance : IntCast (R12 n xi) := ⟨fun k => emb (k : F2 (Fin n))⟩
instance : SMul Nat (R12 n xi) := ⟨fun k a => (k : R12 n xi) * a⟩
instance : SMul Int (R12 n xi) := ⟨fun k a => (k : R12 n xi) * a⟩

/-- f^k by repeated multiplication. -/
def npow (a : R12 n xi) : Nat → R12 n xi
  | 0 => 1
  | k + 1 => npow a k * a

instance : HPow (R12 n xi) Nat (R12 n xi) := ⟨npow⟩

@[ext] theorem ext {f g : R12 n xi} (h0 : f.c.c0 = g.c.c0) (h1 : f.c.c1 = g.c.c1) (h2 : f.c.c2 = g.c.c2)
    (h3 : f.c.c3 = g.c.c3) (h4 : f.c.c4 = g.c.c4) (h5 : f.c.c5 = g.c.c5) : f = g :=
  F12.ext h0 h1 h2 h3 h4 h5

/-- The product, coefficient by coefficient. -/
def mulC (xi : F2 (Fin n)) (f g : F12 (Fin n)) : F12 (Fin n) :=
  ⟨f.c0 * g.c0 + xi * (f.c1 * g.c5 + f.c2 * g.c4 + f.c3 * g.c3 + f.c4 * g.c2 + f.c5 * g.c1),
   f.c0 * g.c1 + f.c1 * g.c0 + xi * (f.c2 * g.c5 + f.c3 * g.c4 + f.c4 * g.c3 + f.c5 * g.c2),
   f.c0 * g.c2 + f.c1 * g.c1 + f.c2 * g.c0 + xi * (f.c3 * g.c5 + f.c4 * g.c4 + f.c5 * g.c3),
   f.c0 * g.c3 + f.c1 * g.c2 + f.c2 * g.c1 + f.c3 * g.c0 + xi * (f.c4 * g.c5 + f.c5 * g.c4),
   f.c0 * g.c4 + f.c1 * g.c3 + f.c2 * g.c2 + f.c3 * g.c1 + f.c4 * g.c0 + xi * (f.c5 * g.c5),
   f.c0 * g.c5 + f.c1 * g.c4 + f.c2 * g.c3 + f.c3 * g.c2 + f.c4 * g.c1 + f.c5 * g.c0⟩

theorem fmul_eq (xi : F2 (Fin n)) (f g : F12 (Fin n)) : F12.mul xi f g = mulC xi f g := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := g
  simp only [F12.mul, F12.prodCoeff, F12.coeffs, mulC]
  simp [List.range, List.range.loop, List.filterMap, List.foldl, List.getD, F2.add_eq, F2.mul_eq, F2.zero_eq]
  all_goals ring_eq

theorem mul_def (f g : R12 n xi) : f * g = mulC xi f.c g.c := fmul_eq xi f g

@[simp] theorem c_mk (f : F12 (Fin n)) : (mk n xi f).c = f := rfl
@[simp] theorem add_c (f g : R12 n xi) : (f + g).c =
    ⟨f.c.c0 + g.c.c0, f.c.c1 + g.c.c1, f.c.c2 + g.c.c2, f.c.c3 + g.c.c3, f.c.c4 + g.c.c4, f.c.c5 + g.c.c5⟩ := rfl
@[simp] theorem sub_c (f g : R12 n xi) : (f - g).c =
    ⟨f.c.c0 - g.c.c0, f.c.c1 - g.c.c1, f.c.c2 - g.c.c2, f.c.c3 - g.c.c3, f.c.c4 - g.c.c4, f.c.c5 - g.c.c5⟩ := rfl
@[simp] theorem neg_c (f : R12 n xi) : (-f).c = ⟨-f.c.c0, -f.c.c1, -f.c.c2, -f.c.c3, -f.c.c4, -f.c.c5⟩ := rfl
@[simp] theorem mul_c (f g : R12 n xi) : (f * g).c = mulC xi f.c g.c := mul_def f g
@[simp] theorem emb_c (a : F2 (Fin n)) : (emb a : R12 n xi).c = ⟨a, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem ofNat_c (k : Nat) : (OfNat.ofNat k : R12 n xi).c = ⟨OfNat.ofNat k, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem zero_c : (0 : R12 n xi).c = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem one_c : (1 : R12 n xi).c = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem natCast_c (k : Nat) : ((k : R12 n xi)).c = ⟨(k : F2 (Fin n)), 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem intCast_c (k : Int) : ((k : R12 n xi)).c = ⟨(k : F2 (Fin n)), 0, 0, 0, 0, 0⟩ := rfl

/-- Split an equation of `R12` values into six equations of Fp2 values. -/
macro "r12_ext" : tactic => `(tactic| (apply ext <;> simp only [add_c, sub_c, neg_c, mul_c, emb_c, ofNat_c,
  zero_c, one_c, natCast_c, intCast_c, mulC]))

instance commRing : Lean.Grind.CommRing (R12 n xi) where
  add_assoc a b c := by r12_ext <;> ring_eq
  add_comm a b := by r12_ext <;> ring_eq
  add_zero a := by r12_ext <;> ring_eq
  neg_add_cancel a := by r12_ext <;> ring_eq
  mul_assoc a b c := by r12_ext <;> ring_eq
  mul_comm a b := by r12_ext <;> ring_eq
  mul_one a := by r12_ext <;> ring_eq
  left_distrib a b c := by r12_ext <;> ring_eq
  zero_mul a := by r12_ext <;> ring_eq
  one_mul a := by r12_ext <;> ring_eq
  mul_zero a := by r12_ext <;> ring_eq
  right_distrib a b c := by r12_ext <;> ring_eq
  pow_zero a := rfl
  pow_succ a k := rfl
  ofNat_succ k := by
    r12_ext <;> first
      | exact Lean.Grind.Semiring.ofNat_succ k
      | ring_eq
  ofNat_eq_natCast k := by
    r12_ext <;> first
      | exact Lean.Grind.Semiring.ofNat_eq_natCast k
      | rfl
  nsmul_eq_natCast_mul k a := rfl
  sub_eq_add_neg a b := by r12_ext <;> ring_eq
  intCast_neg i := by
    r12_ext <;> first
      | exact Lean.Grind.Ring.intCast_neg i
      | ring_eq
  intCast_ofNat k := by
    r12_ext <;> first
      | exact Lean.Grind.Ring.intCast_ofNat k
      | rfl
  neg_zsmul i a := by
    show (((-i : Int) : R12 n xi)) * a = -(((i : Int) : R12 n xi) * a)
    r12_ext <;> rw [Lean.Grind.Ring.intCast_neg] <;> ring_eq
  zsmul_natCast_eq_nsmul k a := by
    show (((k : Nat) : Int) : R12 n xi) * a = ((k : Nat) : R12 n xi) * a
    congr 1

/-! ## Monoid laws in any commutative ring -/

section Pow

variable {α : Type} [Lean.Grind.CommRing α]
open Lean.Grind

theorem pow_mul' (a : α) (m : Nat) : ∀ k, a ^ (m * k) = (a ^ m) ^ k
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | k + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul' a m k, Semiring.pow_succ]

/-- If a^N = 1, exponents count mod N. -/
theorem pow_mod {a : α} {N : Nat} (h : a ^ N = 1) (e : Nat) : a ^ e = a ^ (e % N) := by
  conv => lhs; rw [← Nat.div_add_mod e N]
  rw [Semiring.pow_add, pow_mul', h, Semiring.one_pow, Semiring.one_mul]

/-- A unit cancels. -/
theorem cancel {a b u v : α} (huv : u * v = 1) (h : a * u = b * u) : a = b := by
  have : a * u * v = b * u * v := by rw [h]
  rwa [Semiring.mul_assoc, Semiring.mul_assoc, huv, Semiring.mul_one, Semiring.mul_one] at this

/-- From a^r = 1 and a^m = 1 with a m' = 1 + b r (Bezout), a = 1. -/
theorem eq_one_of_bezout {a : α} {r m m' b : Nat} (hr : a ^ r = 1) (hm : a ^ m = 1) (hb : m * m' = 1 + b * r) :
    a = 1 := by
  have h1 : a ^ (m * m') = 1 := by rw [pow_mul', hm, Semiring.one_pow]
  rw [hb, Semiring.pow_add, Nat.mul_comm, pow_mul', hr, Semiring.one_pow, Semiring.mul_one,
    Semiring.pow_one] at h1
  exact h1

end Pow

/-! ## The Fp2 dictionary: the generator's Fp2 operations are the ring's -/

section Dict

open Ref

theorem cst0 : (cst 0 : Fin n) = 0 := rfl
theorem cst1 : (cst 1 : Fin n) = 1 := rfl

theorem fneg_eq (a : Fin n) : fneg a = -a := by
  simp only [fneg, cst0]; ring_eq

theorem ref_add (x y : F2 (Fin n)) : Ref.add x y = x + y := rfl
theorem ref_sub (x y : F2 (Fin n)) : Ref.sub x y = x - y := rfl
theorem ref_mul (x y : F2 (Fin n)) : Ref.mul x y = x * y := rfl
theorem ref_neg (x : F2 (Fin n)) : Ref.neg x = -x := by
  simp only [Ref.neg, fneg_eq]; rfl
theorem ref_sq (x : F2 (Fin n)) : Ref.sq x = x * x := by
  obtain ⟨a, b⟩ := x
  apply F2.ext <;> simp only [Ref.sq, Field.mul_def] <;> ring_eq
theorem ref_conj (x : F2 (Fin n)) : Ref.conj x = F2.conj x := by
  simp only [Ref.conj, F2.conj, fneg_eq]
theorem ref_scl (x : F2 (Fin n)) (k : Fin n) : Ref.scl x k = x * F2.ofF k := by
  obtain ⟨a, b⟩ := x
  apply F2.ext <;> simp only [Ref.scl, F2.ofF, Field.mul_def] <;> ring_eq
theorem ref_zero2 : (Ref.zero2 : F2 (Fin n)) = 0 := rfl
theorem f2_conj_eq (x : F2 (Fin n)) : F2.conj x = ⟨x.a, -x.b⟩ := rfl

/-- The inverse of the norm gives the inverse in Fp2 (n prime). -/
theorem inv2_mul (hp : Prime.IsPrime n) (x : F2 (Fin n)) (h : norm2 x ≠ 0) : x * inv2 x = 1 := by
  have hi := mul_inv hp _ h
  obtain ⟨a, b⟩ := x
  simp only [norm2, inv2, fneg_eq] at hi ⊢
  generalize Circuit.inv (a * a + b * b) = i at hi ⊢
  apply F2.ext
  · show a * (a * i) - b * -(b * i) = 1
    lin_comb hi
  · show a * -(b * i) + b * (a * i) = 0
    ring_eq

end Dict

/-! ## conj, the cyclotomic subgroup equations

`conj` is w -> -w (the p^6-power map, FinalFrob.lean), `sig z` is
w -> z w (with z the sixth root of unity xi^((p^2 - 1)/6), the
p^2-power map). An element of the cyclotomic subgroup (order dividing
p^4 - p^2 + 1) satisfies `Cyc z f`: f conj(f) = 1 and
sig(sig f) f = sig f (f^(p^4) f = f^(p^2)). These two polynomial
conditions are all that Granger-Scott squaring and Karabina's
decompression need (checked numerically first: f conj(f) = 1 alone is not
enough for either). -/

section Cyc

/-- w -> -w. -/
def conj (f : R12 n xi) : R12 n xi := (⟨f.c.c0, -f.c.c1, f.c.c2, -f.c.c3, f.c.c4, -f.c.c5⟩ : F12 (Fin n))

/-- w -> z w. -/
def sig (z : F2 (Fin n)) (f : R12 n xi) : R12 n xi :=
  (⟨f.c.c0, z * f.c.c1, z ^ 2 * f.c.c2, z ^ 3 * f.c.c3, z ^ 4 * f.c.c4, z ^ 5 * f.c.c5⟩ : F12 (Fin n))

@[simp] theorem conj_c (f : R12 n xi) : (conj f).c = ⟨f.c.c0, -f.c.c1, f.c.c2, -f.c.c3, f.c.c4, -f.c.c5⟩ := rfl
@[simp] theorem sig_c (z : F2 (Fin n)) (f : R12 n xi) :
    (sig z f).c = ⟨f.c.c0, z * f.c.c1, z ^ 2 * f.c.c2, z ^ 3 * f.c.c3, z ^ 4 * f.c.c4, z ^ 5 * f.c.c5⟩ := rfl

/-- `r12_ext` with `conj` and `sig` unfolded too. -/
macro "r12x" : tactic => `(tactic| (apply ext <;> simp only [add_c, sub_c, neg_c, mul_c, emb_c, ofNat_c,
  zero_c, one_c, natCast_c, intCast_c, conj_c, sig_c, c_mk, mulC]))

/-- The cyclotomic-subgroup equations. -/
structure Cyc (z : F2 (Fin n)) (f : R12 n xi) : Prop where
  unit : f * conj f = 1
  frob2 : sig z (sig z f) * f = sig z f

theorem conj_mul (f g : R12 n xi) : conj (f * g) = conj f * conj g := by
  r12x <;> ring_eq

theorem conj_one : conj (1 : R12 n xi) = 1 := by
  r12x <;> ring_eq

theorem sig_mul (z : F2 (Fin n)) (hz : z ^ 6 = 1) (f g : R12 n xi) : sig z (f * g) = sig z f * sig z g := by
  r12x
  · lin_comb (-xi * (f.c.c1 * g.c.c5 + f.c.c2 * g.c.c4 + f.c.c3 * g.c.c3 + f.c.c4 * g.c.c2 + f.c.c5 * g.c.c1)) * hz
  · lin_comb (-xi * z * (f.c.c2 * g.c.c5 + f.c.c3 * g.c.c4 + f.c.c4 * g.c.c3 + f.c.c5 * g.c.c2)) * hz
  · lin_comb (-xi * z ^ 2 * (f.c.c3 * g.c.c5 + f.c.c4 * g.c.c4 + f.c.c5 * g.c.c3)) * hz
  · lin_comb (-xi * z ^ 3 * (f.c.c4 * g.c.c5 + f.c.c5 * g.c.c4)) * hz
  · lin_comb (-f.c.c5 * g.c.c5 * xi * z ^ 4) * hz
  · ring_eq

theorem sig_one (z : F2 (Fin n)) : sig z (1 : R12 n xi) = 1 := by
  r12x <;> ring_eq

theorem z6 {z : F2 (Fin n)} (hz : z ^ 2 = z - 1) : z ^ 6 = 1 := by
  lin_comb (z ^ 4 + z ^ 3 - z - 1) * hz

theorem Cyc.one (z : F2 (Fin n)) : Cyc z (1 : R12 n xi) :=
  ⟨by rw [conj_one, Lean.Grind.Semiring.mul_one], by rw [sig_one, sig_one, Lean.Grind.Semiring.mul_one]⟩

theorem Cyc.mul {z : F2 (Fin n)} (hz : z ^ 2 = z - 1) {f g : R12 n xi} (hf : Cyc z f) (hg : Cyc z g) :
    Cyc z (f * g) := by
  have h6 := z6 hz
  constructor
  · rw [conj_mul]
    have e : f * g * (conj f * conj g) = (f * conj f) * (g * conj g) := by ring_eq
    rw [e, hf.unit, hg.unit, Lean.Grind.Semiring.mul_one]
  · rw [sig_mul z h6, sig_mul z h6]
    have e : sig z (sig z f) * sig z (sig z g) * (f * g) = (sig z (sig z f) * f) * (sig z (sig z g) * g) := by
      ring_eq
    rw [e, hf.frob2, hg.frob2]

theorem Cyc.pow {z : F2 (Fin n)} (hz : z ^ 2 = z - 1) {f : R12 n xi} (hf : Cyc z f) : ∀ k : Nat, Cyc z (f ^ k)
  | 0 => Cyc.one z
  | k + 1 => Cyc.mul hz (Cyc.pow hz hf k) hf

end Cyc

/-! ## The generator's Fp12 compositions are ring operations

For a curve's `Xi` whose `mulxi` is multiplication by X (`hxi`). -/

section Gen

open Ref

variable (X : F2 (Fin n)) (gx : Xi n) (hxi : ∀ x, mulxi gx x = X * x)
include hxi

theorem mul12_eq (f g : F12 (Fin n)) : mk n X (Ref.mul12 gx f g) = mk n X f * mk n X g := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := g
  r12x <;> simp only [Ref.mul12, Ref.mul6, Ref.add6, Ref.sub6, Ref.mulv6, Ref.lo, Ref.hi, Ref.merge, ref_add, ref_sub,
    ref_mul, hxi] <;> ring_eq

theorem sq12_eq (f : F12 (Fin n)) : mk n X (Ref.sq12 gx f) = mk n X f * mk n X f := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  r12x <;> simp only [Ref.sq12, Ref.mul6, Ref.add6, Ref.sub6, Ref.mulv6, Ref.lo, Ref.hi, Ref.merge, ref_add, ref_sub,
    ref_mul, hxi] <;> ring_eq

omit hxi in
theorem conj12_eq (f : F12 (Fin n)) : mk n X (Ref.conj12 f) = conj (mk n X f) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  r12x <;> simp only [Ref.conj12, ref_neg]

/-- `cycSq` (Granger-Scott) is the square on the cyclotomic subgroup; only
the frob2 equation is used (certificates from sympy, see the module doc). -/
theorem cycSq_eq (z : F2 (Fin n)) (hz : z ^ 2 = z - 1) (f : F12 (Fin n))
    (h : sig z (sig z (mk n X f)) * mk n X f = sig z (mk n X f)) :
    mk n X (cycSq gx f) = mk n X f * mk n X f := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := f
  have h0 := congrArg (fun g : R12 n X => g.c.c0) h
  have h1 := congrArg (fun g : R12 n X => g.c.c1) h
  have h2 := congrArg (fun g : R12 n X => g.c.c2) h
  have h3 := congrArg (fun g : R12 n X => g.c.c3) h
  have h4 := congrArg (fun g : R12 n X => g.c.c4) h
  have h5 := congrArg (fun g : R12 n X => g.c.c5) h
  simp only [mul_c, sig_c, c_mk, mulC] at h0 h1 h2 h3 h4 h5
  r12x <;> simp only [cycSq, sq4, tmt, tpt, ref_add, ref_sub, ref_mul, ref_sq, hxi]
  · lin_comb (2) * h0, (-2*c1*c5*X*z^8 - 2*c1*c5*X*z^7 + 2*c1*c5*X*z^5 + 2*c1*c5*X*z^4 - 2*c1*c5*X*z^2
      - 2*c1*c5*X*z - 2*c1*c5*X - 2*c2*c4*X*z^6 - 2*c2*c4*X*z^5 + 2*c2*c4*X*z^3 - 2*c2*c4*X*z - 2*c2*c4*X
      - 2*c3^2*X*z^4 - 2*c3^2*X*z^3 + 2*c3^2*X*z + 2*c3^2*X) * hz
  · lin_comb (2*z - 2) * h1, (-2*c0*c1*z + 2*c1 - 2*c2*c5*X*z^9 + 2*c2*c5*X*z^7 + 2*c2*c5*X*z^6 - 2*c2*c5*X*z^4
      - 4*c2*c5*X*z^3 + 4*c2*c5*X*z + 4*c2*c5*X - 2*c3*c4*X*z^7 + 2*c3*c4*X*z^4 + 2*c3*c4*X*z^3 - 2*c3*c4*X*z
      - 2*c3*c4*X) * hz
  · lin_comb (-2*z) * h2, (2*c0*c2*z^3 + 2*c0*c2*z^2 - 2*c0*c2 + 2*c1^2*z + 2*c1^2 - 2*c2*z - 2*c2
      + 2*c3*c5*X*z^9 + 2*c3*c5*X*z^8 - 2*c3*c5*X*z^6 + 2*c3*c5*X*z^4 + 2*c3*c5*X*z^3 - 2*c3*c5*X*z - 2*c3*c5*X
      + 2*c4^2*X*z^7 + 2*c4^2*X*z^6 - 2*c4^2*X*z^4 - 2*c4^2*X*z^3 + 2*c4^2*X*z + 2*c4^2*X) * hz
  · lin_comb (2) * h3, (-2*c0*c3*z^4 - 2*c0*c3*z^3 + 2*c0*c3*z + 2*c0*c3 - 2*c1*c2*z^2 - 2*c1*c2*z - 2*c1*c2
      + 2*c3*z + 2*c3 - 2*c4*c5*X*z^8 - 2*c4*c5*X*z^7 - 2*c4*c5*X*z^6 + 2*c4*c5*X*z^4 + 2*c4*c5*X*z^3
      - 2*c4*c5*X*z - 2*c4*c5*X) * hz
  · lin_comb (2*z - 2) * h4, (-2*c0*c4*z^7 + 2*c0*c4*z^5 + 2*c0*c4*z^4 - 2*c0*c4*z^2 - 2*c0*c4*z - 2*c1*c3*z^5
      + 2*c1*c3*z^3 + 2*c1*c3*z^2 - 2*c1*c3*z - 2*c1*c3 - 2*c2^2*z^3 + 2*c2^2*z + 2*c2^2 + 2*c4*z^3 - 2*c4*z
      - 2*c4 - 2*c5^2*X*z^9 + 2*c5^2*X*z^7 + 2*c5^2*X*z^6 - 2*c5^2*X*z^4 - 2*c5^2*X*z^3 + 2*c5^2*X*z
      + 2*c5^2*X) * hz
  · lin_comb (-2*z) * h5, (2*c0*c5*z^9 + 2*c0*c5*z^8 - 2*c0*c5*z^6 - 2*c0*c5*z^5 + 2*c0*c5*z^3 + 2*c0*c5*z^2
      - 2*c0*c5 + 2*c1*c4*z^7 + 2*c1*c4*z^6 - 2*c1*c4*z^4 - 2*c1*c4*z^3 + 4*c1*c4*z + 4*c1*c4 + 2*c2*c3*z^5
      + 2*c2*c3*z^4 + 2*c2*c3*z^3 - 2*c2*c3*z - 2*c2*c3 - 2*c5*z^4 - 2*c5*z^3 + 2*c5*z + 2*c5) * hz

end Gen

/-! ## Karabina's compressed squaring, as `scripts/circuits.py` builds it

`Tower.ksq` and `Tower.kdec`, gate for gate (the BLS file bridges the
`ksq1`, `ksq4`, `kdec` circuits to these by `kernel_rfl`). A K4 value
(g1, g2, g3, g5) is (f2, f4, f1, f5) (`compress`). -/

section Karabina

open Ref

/-- `K4V { g1: r.c2, g2: r.c4, g3: r.c1, g5: r.c5 }`. -/
def compress (f : F12 (Fin n)) : K4 (Fin n) := ⟨f.c2, f.c4, f.c1, f.c5⟩

/-- `Tower.ksq`. -/
def ksq (gx : Xi n) (g : K4 (Fin n)) : K4 (Fin n) :=
  let dbl := fun x : F2 (Fin n) => add x x
  let t0 := sq g.g1
  let t1 := sq g.g5
  let t2 := sq g.g3
  let tb := sq g.g2
  let t5 := dbl (mul g.g1 g.g5)
  let t6 := mulxi gx t5
  let z3 := add (dbl (add t6 g.g3)) t6
  let u := add t0 (mulxi gx t1)
  let z2 := add (dbl (sub u g.g2)) u
  let v := add t2 (mulxi gx tb)
  let z1 := add (dbl (sub v g.g1)) v
  let w := dbl (mul g.g2 g.g3)
  let z5 := add (dbl (add w g.g5)) w
  ⟨z1, z2, z3, z5⟩

/-- k compressed squarings. -/
def ksqN (gx : Xi n) : Nat → K4 (Fin n) → K4 (Fin n)
  | 0, g => g
  | k + 1, g => ksq gx (ksqN gx k g)

/-- The argument of `kdec`'s inverse gate: the norm of 4 g3 (= 4 f1). -/
def kdecArg (g : K4 (Fin n)) : Fin n := norm2 (add (add g.g3 g.g3) (add g.g3 g.g3))

/-- `Tower.kdec`. -/
noncomputable def kdec (gx : Xi n) (g : K4 (Fin n)) : F12 (Fin n) :=
  let dbl := fun x : F2 (Fin n) => add x x
  let t0 := sq g.g1
  let num := add (mulxi gx (sq g.g5)) (add (dbl (sub t0 g.g2)) t0)
  let g4 := mul num (inv2 (dbl (dbl g.g3)))
  let t1 := mul g.g2 g.g1
  let t2 := sub (dbl (sub (sq g4) t1)) t1
  let g0 := mulxi gx (add t2 (mul g.g3 g.g5))
  let g0 : F2 (Fin n) := ⟨g0.a + cst 1, g0.b⟩
  ⟨g0, g.g3, g.g1, g4, g.g2, g.g5⟩

variable (X : F2 (Fin n)) (gx : Xi n) (hxi : ∀ x, mulxi gx x = X * x)
include hxi

/-- A compressed squaring is the compression of the Granger-Scott square
(a ring identity: no condition on f). -/
theorem ksq_compress (f : F12 (Fin n)) : ksq gx (compress f) = compress (cycSq gx f) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := f
  simp only [ksq, compress, cycSq, sq4, tmt, tpt, ref_add, ref_sub, ref_mul, ref_sq, hxi]
  congr 1 <;> ring_eq

/-- On the cyclotomic subgroup: compressing then squaring is squaring then
compressing. -/
theorem ksq_sq (z : F2 (Fin n)) (hz : z ^ 2 = z - 1) (f : R12 n X) (hf : Cyc z f) :
    ksq gx (compress f.c) = compress (f * f).c := by
  rw [ksq_compress X gx hxi]
  have := cycSq_eq X gx hxi z hz f.c hf.frob2
  exact congrArg (fun g : R12 n X => compress g.c) this

/-- k compressed squarings of a cyclotomic f give the compression of
f^(2^k). -/
theorem ksq_iter (z : F2 (Fin n)) (hz : z ^ 2 = z - 1) (f : R12 n X) (hf : Cyc z f) :
    ∀ k : Nat, ksqN gx k (compress f.c) = compress (f ^ (2 ^ k)).c
  | 0 => by
    show compress f.c = compress (f ^ 1).c
    rw [Lean.Grind.Semiring.pow_one]
  | k + 1 => by
    rw [ksqN, ksq_iter z hz f hf k, ksq_sq X gx hxi z hz _ (hf.pow hz _),
      Nat.pow_succ, pow_mul', Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_one]

/-- Decompression recovers a cyclotomic f from its compression, when the
inverse gate's argument is nonzero (n prime). -/
theorem kdec_compress (hp : Prime.IsPrime n) (z : F2 (Fin n)) (hz : z ^ 2 = z - 1) (f : F12 (Fin n))
    (hf : Cyc z (mk n X f)) (hok : kdecArg (compress f) ≠ 0) : kdec gx (compress f) = f := by
  have hI := inv2_mul hp _ hok
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := f
  have hu := hf.unit
  have h := hf.frob2
  have g0 := congrArg (fun g : R12 n X => g.c.c0) hu
  have h0 := congrArg (fun g : R12 n X => g.c.c0) h
  have h1 := congrArg (fun g : R12 n X => g.c.c1) h
  have h2 := congrArg (fun g : R12 n X => g.c.c2) h
  have h3 := congrArg (fun g : R12 n X => g.c.c3) h
  have h4 := congrArg (fun g : R12 n X => g.c.c4) h
  have h5 := congrArg (fun g : R12 n X => g.c.c5) h
  simp only [mul_c, sig_c, conj_c, one_c, c_mk, mulC] at g0 h0 h1 h2 h3 h4 h5
  simp only [compress, ref_add] at hI
  simp only [kdec, compress, ref_add, ref_sub, ref_mul, ref_sq, hxi]
  generalize inv2 (c1 + c1 + (c1 + c1)) = I at hI ⊢
  have T1 : 4 * c1 * c3 = X * c5 ^ 2 + 3 * c2 ^ 2 - 2 * c4 := by
    lin_comb (c4) * h0, (c3*z - c3) * h1, (-c2*z) * h2, (c1) * h3, (c0*z - c0 - 2*z + 2) * h4, (-c5*X*z) * h5,
      (-c0^2*c4*z^7 + c0^2*c4*z^5 + c0^2*c4*z^4 - c0^2*c4*z^2 - c0^2*c4*z - c0*c1*c3*z^5 - c0*c1*c3*z^4
      + c0*c1*c3*z^2 - c0*c1*c3*z + c0*c2^2*z^2 + c0*c2^2*z + 2*c0*c4*z^7 - 2*c0*c4*z^5 - 2*c0*c4*z^4
      + c0*c4*z^3 + 2*c0*c4*z^2 + c0*c4*z - c0*c4 + c0*c5^2*X*z^8 + c0*c5^2*X*z^7 - c0*c5^2*X*z^5
      - c0*c5^2*X*z^4 + c0*c5^2*X*z^2 + c0*c5^2*X*z - c1^2*c2*z^2 + 2*c1*c3*z^5 - 2*c1*c3*z^3 - 2*c1*c3*z^2
      + 3*c1*c3*z + 4*c1*c3 - 2*c1*c4*c5*X*z^8 - c1*c4*c5*X*z^7 + c1*c4*c5*X*z^5 + c1*c4*c5*X*z^4
      - c1*c4*c5*X*z^2 + 2*c2^2*z^3 - 3*c2^2*z - 3*c2^2 + c2*c3*c5*X*z^8 + c2*c3*c5*X*z^7 + c2*c3*c5*X*z^5
      + c2*c3*c5*X*z^4 + c2*c4^2*X*z^7 - c2*c4^2*X*z^5 - c2*c4^2*X*z^4 - c3^2*c4*X*z^7 - 2*c4*z^3 + 2*c4*z
      + 2*c4 + 2*c5^2*X*z^9 - 2*c5^2*X*z^7 - 2*c5^2*X*z^6 + c5^2*X*z^4 + c5^2*X*z^3 - c5^2*X*z
      - c5^2*X) * hz
  have e4 : (X * c5 ^ 2 + 3 * c2 ^ 2 - 2 * c4) * I = c3 := by
    lin_comb (-I) * T1, (c3) * hI
  have T2 : c0 = X * (2 * c3 ^ 2 - 3 * c2 * c4 + c1 * c5) + 1 := by
    lin_comb g0, (-1) * h0, (c1*c5*X*z^8 + c1*c5*X*z^7 - c1*c5*X*z^5 - c1*c5*X*z^4 + c1*c5*X*z^2
      + c1*c5*X*z + c1*c5*X + c2*c4*X*z^6 + c2*c4*X*z^5 - c2*c4*X*z^3 + c2*c4*X*z + c2*c4*X + c3^2*X*z^4
      + c3^2*X*z^3 - c3^2*X*z - c3^2*X) * hz
  apply F12.ext <;> dsimp only
  · have e : ∀ a : F2 (Fin n), (⟨a.a + cst 1, a.b⟩ : F2 (Fin n)) = a + 1 := by
      intro a; apply F2.ext <;> simp [cst1]
    rw [e]
    lin_comb (2 * X * ((X * c5 ^ 2 + 3 * c2 ^ 2 - 2 * c4) * I + c3)) * e4, (-1) * T2
  · lin_comb e4

end Karabina

/-! ## `inv12` is the inverse -/

section Inv

open Ref

/-- The argument of `inv12`'s inverse gate: the norm of the determinant of
f conj(f) over Fp6. -/
noncomputable def inv12Arg (gx : Xi n) (f : F12 (Fin n)) : Fin n :=
  let nn := Ref.mul12 gx f (conj12 f)
  norm2 (inv6parts gx nn.c0 nn.c2 nn.c4).2.2.2

variable (X : F2 (Fin n)) (gx : Xi n) (hxi : ∀ x, mulxi gx x = X * x)

omit [NeZero n] in
theorem toL_c (f : F12 (Fin n)) : toL f = [some f.c0, some f.c1, some f.c2, some f.c3, some f.c4, some f.c5] := rfl

include hxi

/-- The sparse product of `inv12`: f times an element of Fp6 (even
coefficients only). -/
theorem mul12s_even (f : F12 (Fin n)) (i0 i2 i4 : F2 (Fin n)) :
    mk n X (mul12s gx (toL f) [some i0, none, some i2, none, some i4, none]) =
      mk n X f * mk n X ⟨i0, 0, i2, 0, i4, 0⟩ := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  r12x <;> simp [mul12s, reduce, coef, sumL, toL_c, List.range, List.range.loop, List.filterMap, List.foldl,
    List.flatMap, List.filter, List.getD, ref_add, ref_mul, ref_zero2, hxi, -Field.mul_def, -Field.add_def,
    -Field.sub_def, -Field.neg_def, -Field.ofNat_def]
  all_goals (strip_mdata; ring_eq)

theorem inv12_mul (hp : Prime.IsPrime n) (f : F12 (Fin n)) (h : inv12Arg gx f ≠ 0) :
    mk n X (inv12 gx f) * mk n X f = 1 := by
  simp only [inv12Arg] at h
  have e : inv12 gx f = (let nn := Ref.mul12 gx f (conj12 f); let P := inv6parts gx nn.c0 nn.c2 nn.c4;
      mul12s gx (toL (conj12 f)) [some (mul P.1 (inv2 P.2.2.2)), none, some (mul P.2.1 (inv2 P.2.2.2)), none,
        some (mul P.2.2.1 (inv2 P.2.2.2)), none]) := rfl
  rw [e]
  dsimp only
  rw [mul12s_even X gx hxi]
  generalize hnn : Ref.mul12 gx f (conj12 f) = nn at h ⊢
  have hnn' : mk n X nn = mk n X f * conj (mk n X f) := by
    rw [← hnn, mul12_eq X gx hxi, conj12_eq X]
  have e1 := congrArg (fun g : R12 n X => g.c.c1) hnn'
  have e3 := congrArg (fun g : R12 n X => g.c.c3) hnn'
  have e5 := congrArg (fun g : R12 n X => g.c.c5) hnn'
  simp only [mul_c, conj_c, c_mk, mulC] at e1 e3 e5
  have hodd : mk n X nn = mk n X ⟨nn.c0, 0, nn.c2, 0, nn.c4, 0⟩ := by
    apply ext <;> simp only [c_mk]
    · rw [e1]; ring_eq
    · rw [e3]; ring_eq
    · rw [e5]; ring_eq
  clear e1 e3 e5
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := nn
  simp only at h hodd ⊢
  have hd := inv2_mul hp _ h
  generalize inv2 (inv6parts gx a0 a2 a4).2.2.2 = di at hd ⊢
  have adj : mk n X ⟨a0, 0, a2, 0, a4, 0⟩ *
      mk n X ⟨(inv6parts gx a0 a2 a4).1, 0, (inv6parts gx a0 a2 a4).2.1, 0, (inv6parts gx a0 a2 a4).2.2.1, 0⟩ =
      emb (inv6parts gx a0 a2 a4).2.2.2 := by
    r12x <;> simp only [inv6parts, ref_add, ref_sub, ref_mul, hxi] <;> ring_eq
  have sc : mk n X ⟨mul (inv6parts gx a0 a2 a4).1 di, 0, mul (inv6parts gx a0 a2 a4).2.1 di, 0,
      mul (inv6parts gx a0 a2 a4).2.2.1 di, 0⟩ =
      mk n X ⟨(inv6parts gx a0 a2 a4).1, 0, (inv6parts gx a0 a2 a4).2.1, 0, (inv6parts gx a0 a2 a4).2.2.1, 0⟩ *
        emb di := by
    r12x <;> (try simp only [ref_mul]) <;> ring_eq
  have ed : (emb (inv6parts gx a0 a2 a4).2.2.2 : R12 n X) * emb di = 1 := by
    r12x <;> first | lin_comb hd | ring_eq
  rw [sc, conj12_eq X, ← ed, ← adj, ← hodd, hnn']
  ring_eq

end Inv

end Hyperdrive.PrecompileProof.F12Ring
