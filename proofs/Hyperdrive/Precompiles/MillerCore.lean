import Hyperdrive.Precompiles.CircuitRef

/-!
# Shared machinery for the Miller loop drivers

The Miller loop drivers (`miller` in `runtime/rt/pairing.cairo` and
`runtime/rt/bls.cairo`) are loops over circuit calls. BnMiller.lean and
BlsMiller.lean transcribe them once, generic over a monad `m` and over the
step functions (the circuits), and run the same text in three monads:

- `Circ` (`circMonad`): the circuits themselves. A bind runs both parts and
  its `ok` is the conjunction, so the driver's `ok` is the conjunction of
  every step's `ok`: the Cairo function panics exactly when one step does.
- `Option`: computable steps whose inverses are certified by a check
  (`invC`, then `a * i = 1`), for the differential test (MillerDiff.lean).
- `Circ` again with the steps' specs (`specOps`: the generator's
  compositions, `ok` the nonzero gate arguments), related to the circuits
  by `circCirc`, for the correctness theorems.

`MRel` relates two monads; `optCirc` (a computable run that succeeds gives
the circuit run, which succeeds) and `circCirc` (a circuit run that
succeeds gives the spec run, which succeeds, with the same value) are the
ones used. The drivers' parametricity
theorems carry step-wise relations to whole runs.

Also here: the generator's `inv2`, `tangent` and `chord` with the inverse
as a parameter (`inv2W`, `tangentW`, `chordW`), equal by `rfl` to
CircuitRef.lean's at the actual inverse, and `inv_eq_of_mul`: an inverse
checked by `a * i = 1` is `Circuit.inv a`.
-/

namespace Hyperdrive.PrecompileProof.Miller

open Hyperdrive.PrecompileProof
open Circuit

/-! ## Circuit runs as a monad -/

/-- `pure` is a run with no gates; a bind runs both, `ok` the conjunction. -/
scoped instance circMonad : Monad Circ where
  pure a := ⟨True, a⟩
  bind c k := ⟨c.ok ∧ (k c.out).ok, (k c.out).out⟩

theorem circ_bind_ok {α β : Type} (c : Circ α) (k : α → Circ β) :
    (c >>= k).ok = (c.ok ∧ (k c.out).ok) := rfl
theorem circ_bind_out {α β : Type} (c : Circ α) (k : α → Circ β) :
    (c >>= k).out = (k c.out).out := rfl
theorem circ_pure {α : Type} (a : α) : (pure a : Circ α) = ⟨True, a⟩ := rfl

/-! ## Relations between monads -/

/-- A relation between runs in two monads, preserved by `pure` and bind. -/
structure MRel (m n : Type → Type) [Monad m] [Monad n] where
  R : {α : Type} → m α → n α → Prop
  pure_rel : ∀ {α : Type} (a : α), R (pure a) (pure a)
  bind_rel : ∀ {α β : Type} (x : m α) (y : n α) (k : α → m β) (k' : α → n β),
    R x y → (∀ a, R (k a) (k' a)) → R (x >>= k) (y >>= k')

/-- A computable run that returns `some a` certifies the circuit run: it
succeeds and returns a. -/
def optCirc : MRel Option Circ where
  R o c := ∀ a, o = some a → c.ok ∧ c.out = a
  pure_rel a := by
    intro b h
    cases h
    exact ⟨trivial, rfl⟩
  bind_rel x y k k' hxy hk := by
    intro b hb
    cases hx : x with
    | none => rw [hx] at hb; cases hb
    | some a =>
      rw [hx] at hb
      obtain ⟨hy, hyo⟩ := hxy a hx
      obtain ⟨hk1, hk2⟩ := hk a b hb
      refine ⟨⟨hy, ?_⟩, ?_⟩
      · show (k' y.out).ok
        rw [hyo]; exact hk1
      · show (k' y.out).out = b
        rw [hyo]; exact hk2

/-- Two circuit runs: when the first succeeds, so does the second, with the
same result. -/
def circCirc : MRel Circ Circ where
  R c c' := c.ok → c'.ok ∧ c.out = c'.out
  pure_rel _ _ := ⟨trivial, rfl⟩
  bind_rel x y k k' hxy hk := by
    intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hy, he⟩ := hxy h1
    rw [he] at h2
    obtain ⟨hk1, hk2⟩ := hk y.out h2
    refine ⟨⟨hy, hk1⟩, ?_⟩
    show (k x.out).out = (k' y.out).out
    rw [he]
    exact hk2

/-- `circCirc` from the circuit's `ok` and `out` equations. -/
theorem circCirc_of {α : Type} {c : Circ α} {P : Prop} {v : α} (hok : c.ok = P) (hout : c.out = v) :
    circCirc.R c ⟨P, v⟩ := by
  intro h
  rw [hok] at h
  exact ⟨h, hout⟩

/-- `optCirc` from the circuit's `ok` and `out` equations. -/
theorem optCirc_of {α : Type} {c : Circ α} {P : Prop} {v : α} {o : Option α} (hok : c.ok = P)
    (hout : c.out = v) (h : ∀ a, o = some a → P ∧ v = a) : optCirc.R o c := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨?_, ?_⟩
  · rw [hok]; exact h1
  · rw [hout]; exact h2

theorem foldlM_rel {m n : Type → Type} [Monad m] [Monad n] (R : MRel m n) {α β : Type}
    (g : β → α → m β) (g' : β → α → n β) (hg : ∀ b a, R.R (g b a) (g' b a)) :
    ∀ (l : List α) (b : β), R.R (l.foldlM g b) (l.foldlM g' b)
  | [], b => R.pure_rel b
  | a :: l, b => by
    simp only [List.foldlM_cons]
    exact R.bind_rel _ _ _ _ (hg b a) (fun b' => foldlM_rel R g g' hg l b')

/-! ## Inverses -/

variable {n : Nat} [NeZero n]

/-- a^e by square and multiply over the low `fuel` bits of e. -/
def powF (a : Fin n) : Nat → Nat → Fin n
  | 0, _ => 1
  | k + 1, e =>
    let r := powF a k (e / 2)
    if e % 2 = 1 then r * r * a else r * r

/-- A candidate inverse: a^(n - 2) (Fermat; nothing relies on it being
right, the steps check `a * invC a = 1`). -/
def invC (a : Fin n) : Fin n := powF a 512 (n - 2)

/-- An inverse checked by multiplication is the circuits' `inv`. -/
theorem inv_eq_of_mul (a b : Fin n) (h : a * b = 1) : inv a = b := by
  have hex : ∃ c : Fin n, a * c = 1 := ⟨b, h⟩
  unfold inv
  split
  · rename_i hex'
    have hc := Classical.choose_spec hex'
    generalize Classical.choose hex' = c at hc ⊢
    have e : c = c * (a * b) := by rw [h]; grind
    rw [e]
    grind
  · contradiction

theorem ne_zero_of_mul (a b : Fin n) (h1 : (1 : Fin n) ≠ 0) (h : a * b = 1) : a ≠ 0 := by
  intro e; rw [e] at h; apply h1; rw [← h]; grind

/-! ## The generator's inverse-using blocks, with the inverse as a parameter -/

open Ref

def inv2W (i : Fin n) (x : F2 (Fin n)) : F2 (Fin n) := ⟨x.a * i, fneg (x.b * i)⟩

def tangentW (i : Fin n) (T : G2 (Fin n)) : F2 (Fin n) × G2 (Fin n) :=
  let l := mul (scl (sq T.x) (cst 3)) (inv2W i (add T.y T.y))
  let x3 := sub (sub (sq l) T.x) T.x
  (l, ⟨x3, sub (mul l (sub T.x x3)) T.y⟩)

def chordW (i : Fin n) (T Q : G2 (Fin n)) : F2 (Fin n) × G2 (Fin n) :=
  let l := mul (sub Q.y T.y) (inv2W i (sub Q.x T.x))
  let x3 := sub (sub (sq l) T.x) Q.x
  (l, ⟨x3, sub (mul l (sub T.x x3)) T.y⟩)

theorem tangent_eqW (T : G2 (Fin n)) : tangent T = tangentW (inv (norm2 (add T.y T.y))) T := rfl
theorem chord_eqW (T Q : G2 (Fin n)) : chord T Q = chordW (inv (norm2 (sub Q.x T.x))) T Q := rfl

end Hyperdrive.PrecompileProof.Miller
