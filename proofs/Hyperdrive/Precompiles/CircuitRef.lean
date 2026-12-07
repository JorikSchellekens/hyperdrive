import Hyperdrive.Precompiles.Circuit

/-!
# The circuit generator's building blocks, in Lean

`scripts/circuits.py` builds every circuit of the pairing, BLS and ECDSA
code from a few functions (`Tower.mul`, `mul6`, `mul12`, `cyc_sq`,
`chord`, `tangent`, ...). This file restates them over `Fin n`, gate for
gate (same operations, same operands, `neg a` as `0 - a`, constants as
`Fin.ofNat`), so that each transcribed circuit is definitionally the
composition of these functions: the curve files prove `circuit = Ref...`
by `kernel_rfl`. Those equalities are the bridge between the generated
gates and the algebraic specs (Tower.lean), which are proved about the
functions here.

Fp12 values in the generator are lists of six Fp2 symbols, some possibly
`None` (a known zero) in sparse products; here dense values are `F12`,
sparse operands lists of `Option (F2 _)`.
-/

namespace Hyperdrive.PrecompileProof.Ref

open Hyperdrive.PrecompileProof.Circuit

noncomputable section

variable {n : Nat} [NeZero n]

/-- `neg(c, a) = sub(c, c.const(0), a)`. -/
def fneg (a : Fin n) : Fin n := cst 0 - a

/-! ## Fp2 -/

def add (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : F2 (Fin n)) : F2 (Fin n) := ⟨fneg x.a, fneg x.b⟩
def mul (x y : F2 (Fin n)) : F2 (Fin n) := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩
def sq (x : F2 (Fin n)) : F2 (Fin n) := let ab := x.a * x.b; ⟨(x.a + x.b) * (x.a - x.b), ab + ab⟩
def scl (x : F2 (Fin n)) (k : Fin n) : F2 (Fin n) := ⟨x.a * k, x.b * k⟩
def conj (x : F2 (Fin n)) : F2 (Fin n) := ⟨x.a, fneg x.b⟩

/-- xi = a + b u as the generator multiplies by its coefficients: `k(v, s)`
is s when v = 1 and `const(v) * s` otherwise (`ka`, `kb`, fixed per
curve: no branch left for the kernel to decide). -/
structure Xi (n : Nat) where
  ka : Fin n → Fin n
  kb : Fin n → Fin n

/-- `mulxi`: (x0 + x1 u)(a + b u) = (a x0 - b x1) + (b x0 + a x1) u. -/
def mulxi (xi : Xi n) (x : F2 (Fin n)) : F2 (Fin n) :=
  ⟨xi.ka x.a - xi.kb x.b, xi.kb x.a + xi.ka x.b⟩
def inv2 (x : F2 (Fin n)) : F2 (Fin n) :=
  let nn := x.a * x.a + x.b * x.b
  let i := inv nn
  ⟨x.a * i, fneg (x.b * i)⟩
/-- The argument of `inv2`'s inverse gate. -/
def norm2 (x : F2 (Fin n)) : Fin n := x.a * x.a + x.b * x.b
def cst2 (v : Nat × Nat) : F2 (Fin n) := ⟨cst v.1, cst v.2⟩

/-! ## Fp6 = Fp2[v]/(v^3 - xi) and dense Fp12 -/

structure F6 (α : Type) where
  a0 : F2 α
  a1 : F2 α
  a2 : F2 α

def add6 (a b : F6 (Fin n)) : F6 (Fin n) := ⟨add a.a0 b.a0, add a.a1 b.a1, add a.a2 b.a2⟩
def sub6 (a b : F6 (Fin n)) : F6 (Fin n) := ⟨sub a.a0 b.a0, sub a.a1 b.a1, sub a.a2 b.a2⟩
def mulv6 (xi : Xi n) (a : F6 (Fin n)) : F6 (Fin n) := ⟨mulxi xi a.a2, a.a0, a.a1⟩
def mul6 (xi : Xi n) (a b : F6 (Fin n)) : F6 (Fin n) :=
  let v0 := mul a.a0 b.a0
  let v1 := mul a.a1 b.a1
  let v2 := mul a.a2 b.a2
  let t0 := sub (sub (mul (add a.a1 a.a2) (add b.a1 b.a2)) v1) v2
  let t1 := sub (sub (mul (add a.a0 a.a1) (add b.a0 b.a1)) v0) v1
  let t2 := sub (mul (add a.a0 a.a2) (add b.a0 b.a2)) v0
  ⟨add v0 (mulxi xi t0), add t1 (mulxi xi v2), sub (add t2 v1) v2⟩
def lo (f : F12 (Fin n)) : F6 (Fin n) := ⟨f.c0, f.c2, f.c4⟩
def hi (f : F12 (Fin n)) : F6 (Fin n) := ⟨f.c1, f.c3, f.c5⟩
def merge (a b : F6 (Fin n)) : F12 (Fin n) := ⟨a.a0, b.a0, a.a1, b.a1, a.a2, b.a2⟩

/-- Dense `mul12`: Karatsuba over Fp6. -/
def mul12 (xi : Xi n) (f g : F12 (Fin n)) : F12 (Fin n) :=
  let ad := mul6 xi (lo f) (lo g)
  let be := mul6 xi (hi f) (hi g)
  let s := mul6 xi (add6 (lo f) (hi f)) (add6 (lo g) (hi g))
  merge (add6 ad (mulv6 xi be)) (sub6 (sub6 s ad) be)

/-- `sq12`: complex squaring. -/
def sq12 (xi : Xi n) (f : F12 (Fin n)) : F12 (Fin n) :=
  let a := lo f
  let b := hi f
  let ab := mul6 xi a b
  let t := mul6 xi (add6 a b) (add6 a (mulv6 xi b))
  merge (sub6 (sub6 t ab) (mulv6 xi ab)) (add6 ab ab)

/-! ## Sparse Fp12 products

The generator accumulates `acc[k] = t if acc[k] is None else add(acc[k],
t)` over its loops. Here each coefficient is computed on its own: the
products landing on w^k, in loop order, summed left to right (`sumL`). -/

def zero2 : F2 (Fin n) := ⟨cst 0, cst 0⟩

/-- `t0`, then `add(..., t1)`, ...; `none` for no terms. -/
def sumL : List (F2 (Fin n)) → Option (F2 (Fin n))
  | [] => none
  | t :: ts => some (ts.foldl add t)

/-- The accumulated coefficient of w^k. -/
def coef (contribs : List (Nat × F2 (Fin n))) (k : Nat) : Option (F2 (Fin n)) :=
  sumL ((contribs.filter (fun p => p.1 == k)).map Prod.snd)

/-- `_reduce`: w^(6 + k) = xi w^k; a missing coefficient is the constant 0. -/
def reduce (xi : Xi n) (acc : Nat → Option (F2 (Fin n))) : F12 (Fin n) :=
  let out := fun k =>
    match acc k, acc (k + 6) with
    | a, none => a.getD zero2
    | none, some h => mulxi xi h
    | some a, some h => add a (mulxi xi h)
  ⟨out 0, out 1, out 2, out 3, out 4, out 5⟩

/-- Sparse `mul12` (an operand with known-zero coefficients): schoolbook. -/
def mul12s (xi : Xi n) (f g : List (Option (F2 (Fin n)))) : F12 (Fin n) :=
  let contribs := (List.range 6).flatMap (fun i => (List.range 6).filterMap (fun j =>
    match f.getD i none, g.getD j none with
    | some fi, some gj => some (i + j, mul fi gj)
    | _, _ => none))
  reduce xi (coef contribs)

/-- `mul_sparse(f, terms)`: f times sum v w^k; `none` is the known 1. -/
def mulSparse (xi : Xi n) (f : F12 (Fin n)) (terms : List (Nat × Option (F2 (Fin n)))) : F12 (Fin n) :=
  let fl := [f.c0, f.c1, f.c2, f.c3, f.c4, f.c5]
  let contribs := terms.flatMap (fun kv => (List.range 6).map (fun i =>
    let fi := fl.getD i zero2
    (i + kv.1, match kv.2 with | none => fi | some v => mul fi v)))
  reduce xi (coef contribs)

def toL (f : F12 (Fin n)) : List (Option (F2 (Fin n))) :=
  [some f.c0, some f.c1, some f.c2, some f.c3, some f.c4, some f.c5]

def conj12 (f : F12 (Fin n)) : F12 (Fin n) := ⟨f.c0, neg f.c1, f.c2, neg f.c3, f.c4, neg f.c5⟩

def frob12 (gamma : List (Nat × Nat)) (f : F12 (Fin n)) : F12 (Fin n) :=
  let g := fun i => cst2 (gamma.getD i (0, 0))
  ⟨conj f.c0, mul (conj f.c1) (g 1), mul (conj f.c2) (g 2), mul (conj f.c3) (g 3),
   mul (conj f.c4) (g 4), mul (conj f.c5) (g 5)⟩

/-- `inv6`'s determinant (the argument of its inverse gate) and adjugate. -/
def inv6parts (xi : Xi n) (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) × F2 (Fin n) × F2 (Fin n) × F2 (Fin n) :=
  let t0 := sub (mul a0 a0) (mulxi xi (mul a1 a2))
  let t1 := sub (mulxi xi (mul a2 a2)) (mul a0 a1)
  let t2 := sub (mul a1 a1) (mul a0 a2)
  let d := add (mul a0 t0) (mulxi xi (add (mul a2 t1) (mul a1 t2)))
  (t0, t1, t2, d)

def inv6 (xi : Xi n) (a0 a1 a2 : F2 (Fin n)) : F2 (Fin n) × F2 (Fin n) × F2 (Fin n) :=
  let (t0, t1, t2, d) := inv6parts xi a0 a1 a2
  let di := inv2 d
  (mul t0 di, mul t1 di, mul t2 di)

def inv12 (xi : Xi n) (f : F12 (Fin n)) : F12 (Fin n) :=
  let cj := conj12 f
  let nn := mul12 xi f cj
  let (i0, i2, i4) := inv6 xi nn.c0 nn.c2 nn.c4
  mul12s xi (toL cj) [some i0, none, some i2, none, some i4, none]

/-- `easy`: f^((p^6 - 1)(p^2 + 1)). -/
def easy (xi : Xi n) (gamma : List (Nat × Nat)) (f : F12 (Fin n)) : F12 (Fin n) :=
  let g := mul12 xi (conj12 f) (inv12 xi f)
  mul12 xi (frob12 gamma (frob12 gamma g)) g

/-! ## Cyclotomic squaring (Granger-Scott) -/

def sq4 (xi : Xi n) (a0 a1 : F2 (Fin n)) : F2 (Fin n) × F2 (Fin n) :=
  let t0 := sq a0
  let t1 := sq a1
  let t2 := mul a0 a1
  (add t0 (mulxi xi t1), add t2 t2)
/-- 3x - 2a. -/
def tmt (x a : F2 (Fin n)) : F2 (Fin n) := let d := sub x a; add (add d d) x
/-- 3x + 2a. -/
def tpt (x a : F2 (Fin n)) : F2 (Fin n) := let d := add x a; add (add d d) x
def cycSq (xi : Xi n) (f : F12 (Fin n)) : F12 (Fin n) :=
  let A := sq4 xi f.c0 f.c3
  let B := sq4 xi f.c1 f.c4
  let C := sq4 xi f.c2 f.c5
  let sC := (mulxi xi C.2, C.1)
  ⟨tmt A.1 f.c0, tpt sC.1 f.c1, tmt B.1 f.c2, tpt A.2 f.c3, tmt sC.2 f.c4, tpt B.2 f.c5⟩

/-! ## Affine points over Fp2 (the twist) and Fp -/

/-- `Tower.chord(T, Q)`: the slope and T + Q. -/
def chord (T Q : G2 (Fin n)) : F2 (Fin n) × G2 (Fin n) :=
  let l := mul (sub Q.y T.y) (inv2 (sub Q.x T.x))
  let x3 := sub (sub (sq l) T.x) Q.x
  (l, ⟨x3, sub (mul l (sub T.x x3)) T.y⟩)

/-- `Tower.tangent(T)`: the slope and 2 T. -/
def tangent (T : G2 (Fin n)) : F2 (Fin n) × G2 (Fin n) :=
  let l := mul (scl (sq T.x) (cst 3)) (inv2 (add T.y T.y))
  let x3 := sub (sub (sq l) T.x) T.x
  (l, ⟨x3, sub (mul l (sub T.x x3)) T.y⟩)

/-- `fp_chord`. -/
def fpChord (T Q : G1 (Fin n)) : G1 (Fin n) :=
  let l := (Q.y - T.y) * inv (Q.x - T.x)
  let x3 := l * l - T.x - Q.x
  ⟨x3, l * (T.x - x3) - T.y⟩

/-- `fp_tangent`. -/
def fpTangent (T : G1 (Fin n)) : G1 (Fin n) :=
  let l := cst 3 * (T.x * T.x) * inv (T.y + T.y)
  let x3 := l * l - T.x - T.x
  ⟨x3, l * (T.x - x3) - T.y⟩

end

end Hyperdrive.PrecompileProof.Ref
