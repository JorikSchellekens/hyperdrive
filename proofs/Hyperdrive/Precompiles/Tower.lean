import Hyperdrive.Precompiles.Circuit

/-!
# The tower fields and the curve law, algebraically

Specs for the circuits, over `Fin n` for any modulus n (the instances are
the bn254 and bls12-381 base fields). No inverses appear: a quotient is
named by the equation that defines it.

- F2 = Fp[u]/(u^2 + 1): `a + b u`; `mul` is the product with u^2 = -1.
- F12 = F2[w]/(w^6 - xi): `c0 + c1 w + ... + c5 w^5`; `mul` is the
  schoolbook product of the two polynomials in w (11 coefficients), then
  w^(6 + k) = xi w^k.
- `conj` (u -> -u on F2), `F12.conj` (w -> -w, the p^6-power map),
  `F12.frob g` (c_i -> conj(c_i) g_i, the p-power map when
  g_i = xi^(i (p - 1)/6); the constants are checked by the kernel in the
  curve files).
- Affine points: `Tangent x y l` says l is the tangent slope at (x, y) of
  y^2 = x^3 + b (l 2y = 3x^2), `Chord` the chord slope through two points
  (l (x2 - x1) = y2 - y1); `dblL`, `addL` the resulting points.
-/

namespace Hyperdrive.PrecompileProof.Tower

open Hyperdrive.PrecompileProof.Circuit

variable {n : Nat} [NeZero n]

namespace F2

def add (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : F2 (Fin n)) : F2 (Fin n) := ⟨-x.a, -x.b⟩
def mul (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : F2 (Fin n)) : F2 (Fin n) := ⟨x.a, -x.b⟩
def zero : F2 (Fin n) := ⟨0, 0⟩
def one : F2 (Fin n) := ⟨1, 0⟩
/-- An element of the base field. -/
def ofF (k : Fin n) : F2 (Fin n) := ⟨k, 0⟩

/-- x^e by square and multiply over the low f bits of e. -/
def pow (x : F2 (Fin n)) : Nat → Nat → F2 (Fin n)
  | 0, _ => one
  | f + 1, e =>
    let r := pow x f (e / 2)
    if e % 2 = 1 then mul (mul r r) x else mul r r

end F2

namespace F12

def coeffs (f : F12 (Fin n)) : List (F2 (Fin n)) := [f.c0, f.c1, f.c2, f.c3, f.c4, f.c5]

/-- The coefficient of w^k in the product of the two polynomials in w. -/
def prodCoeff (f g : F12 (Fin n)) (k : Nat) : F2 (Fin n) :=
  ((List.range 6).filterMap (fun i => if i ≤ k ∧ k - i < 6 then some (i, k - i) else none)).foldl
    (fun acc ij => F2.add acc (F2.mul ((coeffs f).getD ij.1 F2.zero) ((coeffs g).getD ij.2 F2.zero))) F2.zero

/-- The product in F2[w]/(w^6 - xi). -/
def mul (xi : F2 (Fin n)) (f g : F12 (Fin n)) : F12 (Fin n) :=
  let c := prodCoeff f g
  ⟨F2.add (c 0) (F2.mul xi (c 6)), F2.add (c 1) (F2.mul xi (c 7)), F2.add (c 2) (F2.mul xi (c 8)),
   F2.add (c 3) (F2.mul xi (c 9)), F2.add (c 4) (F2.mul xi (c 10)), c 5⟩

/-- w -> -w. -/
def conj (f : F12 (Fin n)) : F12 (Fin n) := ⟨f.c0, F2.neg f.c1, f.c2, F2.neg f.c3, f.c4, F2.neg f.c5⟩

/-- c_i -> conj(c_i) g_i (g_0 = 1). -/
def frob (g : Nat → F2 (Fin n)) (f : F12 (Fin n)) : F12 (Fin n) :=
  ⟨F2.conj f.c0, F2.mul (F2.conj f.c1) (g 1), F2.mul (F2.conj f.c2) (g 2),
   F2.mul (F2.conj f.c3) (g 3), F2.mul (F2.conj f.c4) (g 4), F2.mul (F2.conj f.c5) (g 5)⟩

def one : F12 (Fin n) := ⟨F2.one, F2.zero, F2.zero, F2.zero, F2.zero, F2.zero⟩

/-- An element of F2[w] given by its coefficients of 1, w and w^3 (a line). -/
def line (c0 c1 c3 : F2 (Fin n)) : F12 (Fin n) := ⟨c0, c1, F2.zero, c3, F2.zero, F2.zero⟩

end F12

/-! ## Affine curve law (over Fp or F2) -/

/-- l is the tangent slope at (x, y): l 2y = 3 x^2. -/
def Tangent1 (x y l : Fin n) : Prop := l * (2 * y) = 3 * (x * x)
/-- l is the chord slope through (x1, y1), (x2, y2): l (x2 - x1) = y2 - y1. -/
def Chord1 (x1 y1 x2 y2 l : Fin n) : Prop := l * (x2 - x1) = y2 - y1

/-- The point with slope l through (x1, y1) and (x2, y2) (x2 = x1 for the
tangent): (l^2 - x1 - x2, l (x1 - x3) - y1). -/
def third1 (x1 y1 x2 l : Fin n) : Fin n × Fin n :=
  let x3 := l * l - x1 - x2
  (x3, l * (x1 - x3) - y1)

def Tangent2 (t : G2 (Fin n)) (l : F2 (Fin n)) : Prop :=
  F2.mul l (F2.add t.y t.y) = F2.mul (F2.ofF 3) (F2.mul t.x t.x)
def Chord2 (t q : G2 (Fin n)) (l : F2 (Fin n)) : Prop :=
  F2.mul l (F2.sub q.x t.x) = F2.sub q.y t.y

def third2 (t : G2 (Fin n)) (x2 : F2 (Fin n)) (l : F2 (Fin n)) : G2 (Fin n) :=
  let x3 := F2.sub (F2.sub (F2.mul l l) t.x) x2
  ⟨x3, F2.sub (F2.mul l (F2.sub t.x x3)) t.y⟩

/-- The tangent rule maps a point of y^2 = x^3 + b to one (2y invertible). -/
theorem tangent_closure (x y l b I : Fin n) (hI : (y + y) * I = 1) (hl : Tangent1 x y l)
    (hc : y * y = x * x * x + b) :
    (third1 x y x l).2 * (third1 x y x l).2 = (third1 x y x l).1 * (third1 x y x l).1 * (third1 x y x l).1 + b := by
  simp only [third1, Tangent1] at *
  grind

/-- The chord rule maps two points of y^2 = x^3 + b to one (x2 - x1
invertible). -/
theorem chord_closure (x1 y1 x2 y2 l b I : Fin n) (hI : (x2 - x1) * I = 1) (hl : Chord1 x1 y1 x2 y2 l)
    (hc1 : y1 * y1 = x1 * x1 * x1 + b) (hc2 : y2 * y2 = x2 * x2 * x2 + b) :
    (third1 x1 y1 x2 l).2 * (third1 x1 y1 x2 l).2 = (third1 x1 y1 x2 l).1 * (third1 x1 y1 x2 l).1 * (third1 x1 y1 x2 l).1 + b := by
  simp only [third1, Chord1] at *
  grind

end Hyperdrive.PrecompileProof.Tower
