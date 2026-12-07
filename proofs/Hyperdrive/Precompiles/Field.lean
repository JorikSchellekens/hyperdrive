import Hyperdrive.Ring
import Hyperdrive.Precompiles.Tower

/-!
# Fp2 as a commutative ring

`F2 (Fin n)` with Tower.lean's operations (`F2.add`, `F2.mul`, ...: the
product with u^2 = -1) is a commutative ring of characteristic n
(`Lean.Grind.CommRing`, `Lean.Grind.IsCharP`). With it, `ring_eq` and
`lin_comb` (Ring.lean) work with Fp2 values as atoms: an identity that
holds in every commutative ring (the curve law, say) is proved once over
Fp2 instead of coordinate-wise over Fp.
-/

namespace Hyperdrive.PrecompileProof.Field

open Hyperdrive.PrecompileProof
open Circuit Tower

set_option linter.unusedSectionVars false

variable {n : Nat} [NeZero n]

open Fin.NatCast Fin.IntCast

instance : Add (F2 (Fin n)) := ⟨F2.add⟩
instance : Mul (F2 (Fin n)) := ⟨F2.mul⟩
instance : Neg (F2 (Fin n)) := ⟨F2.neg⟩
instance : Sub (F2 (Fin n)) := ⟨F2.sub⟩
instance : NatCast (F2 (Fin n)) := ⟨fun k => ⟨(k : Fin n), 0⟩⟩
instance : IntCast (F2 (Fin n)) := ⟨fun k => ⟨(k : Fin n), 0⟩⟩
instance (k : Nat) : OfNat (F2 (Fin n)) k := ⟨⟨OfNat.ofNat k, 0⟩⟩
instance : SMul Nat (F2 (Fin n)) := ⟨fun k a => (k : F2 (Fin n)) * a⟩
instance : SMul Int (F2 (Fin n)) := ⟨fun k a => (k : F2 (Fin n)) * a⟩

/-- x^k by repeated multiplication. -/
def npow (a : F2 (Fin n)) : Nat → F2 (Fin n)
  | 0 => 1
  | k + 1 => npow a k * a

instance : HPow (F2 (Fin n)) Nat (F2 (Fin n)) := ⟨npow⟩

@[simp] theorem add_def (x y : F2 (Fin n)) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
@[simp] theorem mul_def (x y : F2 (Fin n)) : x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl
@[simp] theorem neg_def (x : F2 (Fin n)) : -x = ⟨-x.a, -x.b⟩ := rfl
@[simp] theorem sub_def (x y : F2 (Fin n)) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
@[simp] theorem ofNat_def (k : Nat) : (OfNat.ofNat k : F2 (Fin n)) = ⟨OfNat.ofNat k, 0⟩ := rfl

theorem F2.add_eq (x y : F2 (Fin n)) : F2.add x y = x + y := rfl
theorem F2.mul_eq (x y : F2 (Fin n)) : F2.mul x y = x * y := rfl
theorem F2.sub_eq (x y : F2 (Fin n)) : F2.sub x y = x - y := rfl
theorem F2.neg_eq (x : F2 (Fin n)) : F2.neg x = -x := rfl
theorem F2.zero_eq : (F2.zero : F2 (Fin n)) = 0 := rfl
theorem F2.one_eq : (F2.one : F2 (Fin n)) = 1 := rfl

private theorem natCast_fin (k : Nat) : ((k : Nat) : Fin n) = (OfNat.ofNat k : Fin n) := by
  rw [Lean.Grind.Semiring.ofNat_eq_natCast]

instance commRing : Lean.Grind.CommRing (F2 (Fin n)) where
  add_assoc a b c := by apply F2.ext <;> simp <;> grind
  add_comm a b := by apply F2.ext <;> simp <;> grind
  add_zero a := by apply F2.ext <;> simp <;> grind
  neg_add_cancel a := by apply F2.ext <;> simp <;> grind
  mul_assoc a b c := by apply F2.ext <;> simp <;> grind
  mul_comm a b := by apply F2.ext <;> simp <;> grind
  mul_one a := by apply F2.ext <;> simp <;> grind
  left_distrib a b c := by apply F2.ext <;> simp <;> grind
  zero_mul a := by apply F2.ext <;> simp <;> grind
  one_mul a := by apply F2.ext <;> simp <;> grind
  mul_zero a := by apply F2.ext <;> simp <;> grind
  right_distrib a b c := by apply F2.ext <;> simp <;> grind
  pow_zero a := rfl
  pow_succ a k := rfl
  ofNat_succ k := by apply F2.ext <;> simp <;> grind
  ofNat_eq_natCast k := by
    show (⟨OfNat.ofNat k, 0⟩ : F2 (Fin n)) = ⟨(k : Fin n), 0⟩
    rw [natCast_fin]
  nsmul_eq_natCast_mul k a := rfl
  sub_eq_add_neg a b := by apply F2.ext <;> simp <;> grind
  intCast_neg i := by
    show (⟨((-i : Int) : Fin n), 0⟩ : F2 (Fin n)) = ⟨-((i : Int) : Fin n), -0⟩
    apply F2.ext
    · exact Lean.Grind.Ring.intCast_neg i
    · show (0 : Fin n) = -0; grind
  intCast_ofNat k := by
    show (⟨((OfNat.ofNat k : Int) : Fin n), 0⟩ : F2 (Fin n)) = ⟨OfNat.ofNat k, 0⟩
    rw [Lean.Grind.Ring.intCast_ofNat]
  neg_zsmul i a := by
    show (((-i : Int) : F2 (Fin n))) * a = -(((i : Int) : F2 (Fin n)) * a)
    show (⟨((-i : Int) : Fin n), 0⟩ : F2 (Fin n)) * a = -((⟨((i : Int) : Fin n), 0⟩ : F2 (Fin n)) * a)
    rw [Lean.Grind.Ring.intCast_neg]
    apply F2.ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul k a := by
    show (⟨(((k : Nat) : Int) : Fin n), 0⟩ : F2 (Fin n)) * a = ⟨((k : Nat) : Fin n), 0⟩ * a
    congr 2

instance isCharP : Lean.Grind.IsCharP (F2 (Fin n)) n where
  ofNat_ext_iff {x y} := by
    show (⟨OfNat.ofNat x, 0⟩ : F2 (Fin n)) = ⟨OfNat.ofNat y, 0⟩ ↔ _
    rw [← Lean.Grind.IsCharP.ofNat_ext_iff (α := Fin n) n]
    constructor
    · intro h; exact congrArg F2.a h
    · intro h; simp only [h]

/-- The base field in Fp2. -/
theorem ofF_add (a b : Fin n) : F2.ofF (a + b) = F2.ofF a + F2.ofF b := by
  apply F2.ext <;> simp [F2.ofF]
theorem ofF_mul (a b : Fin n) : F2.ofF (a * b) = F2.ofF a * F2.ofF b := by
  apply F2.ext <;> simp [F2.ofF] <;> grind

end Hyperdrive.PrecompileProof.Field
