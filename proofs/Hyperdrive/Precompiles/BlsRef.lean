import Hyperdrive.Precompiles.CircuitRef
import Hyperdrive.Precompiles.Circuits.Bls

/-!
# The bls12-381 circuits are the generator's compositions

As BnRef.lean, for `runtime/rt/bls.cairo` (Circuits/Bls.lean, generated
by `scripts/bls/gen.py`): each circuit below is definitionally the
composition of the generator's building blocks (CircuitRef.lean)
(`kernel_rfl`). The algebra is in BlsTower.lean.

Constants (`scripts/bls/ref.py`): xi = 1 + u; `gamma` the Frobenius
coefficients xi^(i (p - 1)/6); `b2` = 4 xi (the M-type twist).
-/

namespace Hyperdrive.PrecompileProof.BlsRef

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls

noncomputable section

set_option maxRecDepth 1000000

/-- xi = 1 + u. -/
def xi : Xi blsP := ⟨fun s => s, fun s => s⟩

def gamma : List (Nat × Nat) :=
  [(0x1, 0x0),
   (0x1904d3bf02bb0667c231beb4202c0d1f0fd603fd3cbd5f4f7b2443d784bab9c4f67ea53d63e7813d8d0775ed92235fb8, 0xfc3e2b36c4e03288e9e902231f9fb854a14787b6c7b36fec0c8ec971f63c5f282d5ac14d6c7ec22cf78a126ddc4af3),
   (0x0, 0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaac),
   (0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09, 0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09),
   (0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaad, 0x0),
   (0x5b2cfd9013a5fd8df47fa6b48b1e045f39816240c0b8fee8beadf4d8e9c0566c63a3e6e257f87329b18fae980078116, 0x144e4211384586c16bd3ad4afa99cc9170df3560e77982d0db45f3536814f0bd5871c1908bd478cd1ee605167ff82995)]

def b2 : Nat × Nat := (4, 4)

/-! ## gen.py's own compositions -/

/-- `mul_line` (M-type): f times (l x_T - y_T) pa + (l pb) w^2 + w^3. -/
def mulLine (f : F12 Fp) (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) : F12 Fp :=
  mulSparse xi f [(0, some (scl (sub (mul l t.x) t.y) pa)), (2, some (scl l pb)), (3, none)]

def millerDbl (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) : F12 Fp × G2 Fp :=
  let f := if sq then sq12 xi f else f
  let (l, t2) := tangent t
  (mulLine f l t p.x p.y, t2)

def millerAdd (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) : F12 Fp × G2 Fp :=
  let (l, t2) := chord t q
  (mulLine f l t p.x p.y, t2)

def g2Steps (k : Nat) (t : G2 Fp) (q : Option (G2 Fp)) : G2 Fp :=
  let t := (List.range k).foldl (fun t _ => (tangent t).2) t
  match q with
  | none => t
  | some q => (chord t q).2

def g1Steps (k : Nat) (t : G1 Fp) (q : Option (G1 Fp)) : G1 Fp :=
  let t := (List.range k).foldl (fun t _ => fpTangent t) t
  match q with
  | none => t
  | some q => fpChord t q

/-! ## The circuits -/

theorem mul12_ref (f g : F12 Fp) : (mul12 f g).out = Ref.mul12 xi f g := by kernel_rfl
theorem frob12_ref (f : F12 Fp) : (frob12 f).out = Ref.frob12 gamma f := by kernel_rfl
theorem conj12_ref (f : F12 Fp) : (Circuits.Bls.conj12 f).out = Ref.conj12 f := by kernel_rfl
theorem easy_ref (f : F12 Fp) : (easy f).out = Ref.easy xi gamma f := by kernel_rfl
theorem cyc1_ref (f : F12 Fp) : (cyc1 f).out = cycSq xi f := by kernel_rfl
theorem miller_dbl_sq_ref (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (miller_dbl_sq f t p).out = millerDbl true f t p := by kernel_rfl
theorem miller_dbl_ref (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (miller_dbl f t p).out = millerDbl false f t p := by kernel_rfl
theorem miller_add_ref (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) :
    (miller_add f t q p).out = millerAdd f t q p := by kernel_rfl
theorem miller_prep_ref (p : G1 Fp) : (miller_prep p).out = ⟨inv p.y, fneg (p.x * inv p.y)⟩ := by kernel_rfl
theorem g2_d0a_ref (t q : G2 Fp) : (g2_d0a t q).out = g2Steps 0 t (some q) := by kernel_rfl
theorem g2_d1_ref (t : G2 Fp) : (g2_d1 t).out = g2Steps 1 t none := by kernel_rfl
theorem g2_d1a_ref (t q : G2 Fp) : (g2_d1a t q).out = g2Steps 1 t (some q) := by kernel_rfl
theorem g2_d4_ref (t : G2 Fp) : (g2_d4 t).out = g2Steps 4 t none := by kernel_rfl
theorem g2_d4a_ref (t q : G2 Fp) : (g2_d4a t q).out = g2Steps 4 t (some q) := by kernel_rfl
theorem g1_d0a_ref (t q : G1 Fp) : (g1_d0a t q).out = g1Steps 0 t (some q) := by kernel_rfl
theorem g1_d1_ref (t : G1 Fp) : (g1_d1 t).out = g1Steps 1 t none := by kernel_rfl
theorem g1_d1a_ref (t q : G1 Fp) : (g1_d1a t q).out = g1Steps 1 t (some q) := by kernel_rfl
theorem g1_d4_ref (t : G1 Fp) : (g1_d4 t).out = g1Steps 4 t none := by kernel_rfl
theorem g1_d4a_ref (t q : G1 Fp) : (g1_d4a t q).out = g1Steps 4 t (some q) := by kernel_rfl
theorem g1_curve_ref (p : G1 Fp) : (g1_curve p).out = p.y * p.y - p.x * p.x * p.x - cst 4 := by kernel_rfl
theorem g2_curve_ref (q : G2 Fp) :
    (g2_curve q).out = sub (sub (sq q.y) (mul (sq q.x) q.x)) (cst2 b2) := by kernel_rfl
theorem f2_neg_ref (v : F2 Fp) : (f2_neg v).out = neg v := by kernel_rfl

/-! ## The inverse gates' arguments (`ok`) -/

theorem miller_prep_ok (p : G1 Fp) : (miller_prep p).ok = (p.y ≠ 0) := by kernel_rfl
theorem miller_dbl_ok (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (miller_dbl f t p).ok = (norm2 (add t.y t.y) ≠ 0) := by kernel_rfl
theorem miller_dbl_sq_ok (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    (miller_dbl_sq f t p).ok = (norm2 (add t.y t.y) ≠ 0) := by kernel_rfl
theorem miller_add_ok (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) :
    (miller_add f t q p).ok = (norm2 (sub q.x t.x) ≠ 0) := by kernel_rfl
theorem g1_d1_ok (t : G1 Fp) : (g1_d1 t).ok = (t.y + t.y ≠ 0) := by kernel_rfl
theorem g1_d0a_ok (t q : G1 Fp) : (g1_d0a t q).ok = (q.x - t.x ≠ 0) := by kernel_rfl

end

end Hyperdrive.PrecompileProof.BlsRef
