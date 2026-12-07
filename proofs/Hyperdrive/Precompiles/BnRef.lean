import Hyperdrive.Precompiles.CircuitRef
import Hyperdrive.Precompiles.Circuits.Bn254

/-!
# The bn254 circuits are the generator's compositions

Every circuit of `runtime/rt/pairing.cairo` (transcribed in
Circuits/Bn254.lean) is definitionally the composition of the generator's
building blocks (CircuitRef.lean) that `scripts/pairing/gen.py` names for
it: `mul12_ref`, `easy_ref`, `miller_dbl_ref`, ... (`kernel_rfl`: the
kernel unfolds both sides). The `ok` theorems name the arguments of each
circuit's inverse gates. The algebra is in BnTower.lean.

Constants (`scripts/pairing/ref.py`): xi = 9 + u; `gamma` the Frobenius
coefficients xi^(i (p - 1)/6), `g12` = xi^((p - 1)/3), `g13` =
xi^((p - 1)/2), `b2` = 3/xi (checked in BnTower.lean).
-/

namespace Hyperdrive.PrecompileProof.BnRef

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bn254

noncomputable section

set_option maxRecDepth 1000000

/-- xi = 9 + u. -/
def xi : Xi bnP := ⟨fun s => cst 9 * s, fun s => s⟩

def gamma : List (Nat × Nat) :=
  [(0x1, 0x0),
   (0x1284b71c2865a7dfe8b99fdd76e68b605c521e08292f2176d60b35dadcc9e470, 0x246996f3b4fae7e6a6327cfe12150b8e747992778eeec7e5ca5cf05f80f362ac),
   (0x2fb347984f7911f74c0bec3cf559b143b78cc310c2c3330c99e39557176f553d, 0x16c9e55061ebae204ba4cc8bd75a079432ae2a1d0b7c9dce1665d51c640fcba2),
   (0x63cf305489af5dcdc5ec698b6e2f9b9dbaae0eda9c95998dc54014671a0135a, 0x7c03cbcac41049a0704b5a7ec796f2b21807dc98fa25bd282d37f632623b0e3),
   (0x5b54f5e64eea80180f3c0b75a181e84d33365f7be94ec72848a1f55921ea762, 0x2c145edbe7fd8aee9f3a80b03b0b1c923685d2ea1bdec763c13b4711cd2b8126),
   (0x183c1e74f798649e93a3661a4353ff4425c459b55aa1bd32ea2c810eab7692f, 0x12acf2ca76fd0675a27fb246c7729f7db080cb99678e2ac024c6b8ee6e0c2c4b)]

def g12 : Nat × Nat :=
  (0x2fb347984f7911f74c0bec3cf559b143b78cc310c2c3330c99e39557176f553d, 0x16c9e55061ebae204ba4cc8bd75a079432ae2a1d0b7c9dce1665d51c640fcba2)
def g13 : Nat × Nat :=
  (0x63cf305489af5dcdc5ec698b6e2f9b9dbaae0eda9c95998dc54014671a0135a, 0x7c03cbcac41049a0704b5a7ec796f2b21807dc98fa25bd282d37f632623b0e3)
def b2 : Nat × Nat :=
  (0x2b149d40ceb8aaae81be18991be06ac3b5b4c5e559dbefa33267e6dc24a138e5, 0x9713b03af0fed4cd2cafadeed8fdf4a74fa084e52d1852e4a2bd0685c315d2)

/-! ## gen.py's own compositions -/

/-- `mul_line`: f times the line 1 + (l pb) w + (l x_T - y_T) pa w^3. -/
def mulLine (f : F12 Fp) (l : F2 Fp) (t : G2 Fp) (pa pb : Fp) : F12 Fp :=
  mulSparse xi f [(0, none), (1, some (scl l pb)), (3, some (scl (sub (mul l t.x) t.y) pa))]

def millerDbl (sq : Bool) (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) : F12 Fp × G2 Fp :=
  let f := if sq then sq12 xi f else f
  let (l, t2) := tangent t
  (mulLine f l t pa pb, t2)

def millerAdd (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) : F12 Fp × G2 Fp :=
  let (l, t2) := chord t q
  (mulLine f l t pa pb, t2)

def frobG2 (q : G2 Fp) : G2 Fp := ⟨mul (conj q.x) (cst2 g12), mul (conj q.y) (cst2 g13)⟩

/-- `g2_steps(k, add_q)`: k tangents, then a chord with q. -/
def g2Steps (k : Nat) (t : G2 Fp) (q : Option (G2 Fp)) : G2 Fp :=
  let t := (List.range k).foldl (fun t _ => (tangent t).2) t
  match q with
  | none => t
  | some q => (chord t q).2

def g2Check (q t : G2 Fp) : F2 Fp × F2 Fp :=
  let p1 := frobG2 t
  let p2 := frobG2 p1
  let lhs := (chord (chord (chord t q).2 p1).2 p2).2
  let rhs := frobG2 (frobG2 (frobG2 (tangent t).2))
  (sub lhs.x rhs.x, sub lhs.y rhs.y)

def frobPt (q : G2 Fp) : G2 Fp :=
  ⟨mul (conj q.x) (cst2 (gamma.getD 2 (0, 0))), mul (conj q.y) (cst2 (gamma.getD 3 (0, 0)))⟩

def frobPts (q : G2 Fp) : G2 Fp × G2 Fp :=
  let q1 := frobPt q
  let q2 := frobPt q1
  (q1, ⟨q2.x, neg q2.y⟩)

def g1Tangent (t : G1 Fp) : G1 Fp :=
  let xx := t.x * t.x
  let l := (xx + xx + xx) * inv (t.y + t.y)
  let x3 := l * l - t.x - t.x
  ⟨x3, l * (t.x - x3) - t.y⟩

def g1Steps (k : Nat) (t : G1 Fp) (q : Option (G1 Fp)) : G1 Fp :=
  let t := (List.range k).foldl (fun t _ => g1Tangent t) t
  match q with
  | none => t
  | some q => fpChord t q

/-! ## The circuits -/

theorem mul12_ref (f g : F12 Fp) : (mul12 f g).out = Ref.mul12 xi f g := by kernel_rfl
theorem frob12_ref (f : F12 Fp) : (frob12 f).out = Ref.frob12 gamma f := by kernel_rfl
theorem conj12_ref (f : F12 Fp) : (Circuits.Bn254.conj12 f).out = Ref.conj12 f := by kernel_rfl
theorem easy_ref (f : F12 Fp) : (easy f).out = Ref.easy xi gamma f := by kernel_rfl
theorem miller_dbl_sq_ref (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (miller_dbl_sq f t pa pb).out = millerDbl true f t pa pb := by kernel_rfl
theorem miller_dbl_ref (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (miller_dbl f t pa pb).out = millerDbl false f t pa pb := by kernel_rfl
theorem miller_add_ref (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) :
    (miller_add f t q pa pb).out = millerAdd f t q pa pb := by kernel_rfl
theorem cyc1_ref (f : F12 Fp) : (cyc1 f).out = cycSq xi f := by kernel_rfl
theorem cyc4_ref (f : F12 Fp) : (cyc4 f).out = cycSq xi (cycSq xi (cycSq xi (cycSq xi f))) := by kernel_rfl
theorem g2_d0a_ref (t q : G2 Fp) : (g2_d0a t q).out = g2Steps 0 t (some q) := by kernel_rfl
theorem g2_d1_ref (t : G2 Fp) : (g2_d1 t).out = g2Steps 1 t none := by kernel_rfl
theorem g2_d1a_ref (t q : G2 Fp) : (g2_d1a t q).out = g2Steps 1 t (some q) := by kernel_rfl
theorem g2_d2a_ref (t q : G2 Fp) : (g2_d2a t q).out = g2Steps 2 t (some q) := by kernel_rfl
theorem g2_d3a_ref (t q : G2 Fp) : (g2_d3a t q).out = g2Steps 3 t (some q) := by kernel_rfl
theorem g2_d4a_ref (t q : G2 Fp) : (g2_d4a t q).out = g2Steps 4 t (some q) := by kernel_rfl
theorem miller_prep_ref (x y : Fp) : (miller_prep x y).out = (inv y, fneg (x * inv y)) := by kernel_rfl
theorem g2_check_ref (q t : G2 Fp) : (g2_check q t).out = g2Check q t := by kernel_rfl
theorem frob_pts_ref (q : G2 Fp) : (frob_pts q).out = frobPts q := by kernel_rfl
theorem g1_curve_ref (x y : Fp) : (g1_curve x y).out = y * y - x * x * x - cst 3 := by kernel_rfl
theorem f2_neg_ref (v : F2 Fp) : (f2_neg v).out = neg v := by kernel_rfl
theorem g2_curve_ref (q : G2 Fp) :
    (g2_curve q).out = ((sub (sub (sq q.y) (mul (sq q.x) q.x)) (cst2 b2)).a,
      (sub (sub (sq q.y) (mul (sq q.x) q.x)) (cst2 b2)).b) := by kernel_rfl
def pair (p : G1 Fp) : Fp × Fp := (p.x, p.y)

theorem g1_dbl_ref (x y : Fp) : (g1_dbl x y).out = pair (g1Steps 1 ⟨x, y⟩ none) := by kernel_rfl
theorem g1_add_ref (x y qx qy : Fp) : (g1_add x y qx qy).out = pair (g1Steps 0 ⟨x, y⟩ (some ⟨qx, qy⟩)) := by kernel_rfl
theorem g1_dbl4_ref (x y : Fp) : (g1_dbl4 x y).out = pair (g1Steps 4 ⟨x, y⟩ none) := by kernel_rfl
theorem g1_dbl4_add_ref (x y qx qy : Fp) :
    (g1_dbl4_add x y qx qy).out = pair (g1Steps 4 ⟨x, y⟩ (some ⟨qx, qy⟩)) := by kernel_rfl

/-! ## The inverse gates' arguments (`ok`) -/

theorem miller_prep_ok (x y : Fp) : (miller_prep x y).ok = (y ≠ 0) := by kernel_rfl
theorem g1_dbl_ok (x y : Fp) : (g1_dbl x y).ok = (y + y ≠ 0) := by kernel_rfl
theorem g1_add_ok (x y qx qy : Fp) : (g1_add x y qx qy).ok = (qx - x ≠ 0) := by kernel_rfl
theorem miller_dbl_ok (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (miller_dbl f t pa pb).ok = (norm2 (add t.y t.y) ≠ 0) := by kernel_rfl
theorem miller_dbl_sq_ok (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    (miller_dbl_sq f t pa pb).ok = (norm2 (add t.y t.y) ≠ 0) := by kernel_rfl
theorem miller_add_ok (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) :
    (miller_add f t q pa pb).ok = (norm2 (sub q.x t.x) ≠ 0) := by kernel_rfl

end

end Hyperdrive.PrecompileProof.BnRef
