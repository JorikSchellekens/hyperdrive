import Hyperdrive.Precompiles.MillerCore
import Hyperdrive.Precompiles.BlsTower

/-!
# The bls12-381 Miller loop driver, transcribed

`miller` of `runtime/rt/bls.cairo` (used by the EIP-2537 pairing check
and by KZG point evaluation), 1:1: the same loops in the same order over
`x_bits()` (the bits of |x| after the leading one), f squared once per
step by pair 0's `miller_dbl_sq`, the other pairs' `miller_dbl`, then, for
a bit 1, one `miller_add` per pair with q. There is no final conjugation
(x < 0): the Cairo comment says why ("product == 1" is unchanged); the
reference theorem (MillerBlsRef.lean) states what is computed. Pairs are
the Cairo tuples (q, `miller_prep(p)`) that `pairing` and `kzg` build
(`prepPair`). As in BnMiller.lean, `*ts.at(i)` is a walk over `pairs` and
`ts` together, and the text is generic over the monad and the steps:
`circOps` (the circuits; `cairoMiller`), `compOps` (computable, checked
inverses; `comp_sound`), `specOps` (the algebraic specs).
-/

namespace Hyperdrive.PrecompileProof.BlsMiller

set_option maxRecDepth 100000

open Hyperdrive.PrecompileProof
open Circuit Miller

/-- `x_bits()`: the bits of |x| after the leading one. -/
def xBits : List Nat :=
  [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The step functions the driver calls: `f12_one()`, `miller_dbl_sq`,
`miller_dbl`, `miller_add`. -/
structure Ops (m : Type → Type) (F G E : Type) where
  one : F
  dblSq : F → G → E → m (F × G)
  dbl : F → G → E → m (F × G)
  add : F → G → G → E → m (F × G)

/-- A Cairo pair `(q, miller_prep(p))`. -/
abbrev Pair (G E : Type) := G × E

section Driver

variable {m : Type → Type} [Monad m] {F G E : Type}

def dblPass (o : Ops m F G E) : Nat → F → List (Pair G E) → List G → m (F × List G)
  | i, f, (_, p) :: prs, t :: ts => do
    let (f2, t2) ← if i = 0 then o.dblSq f t p else o.dbl f t p
    let (f', next) ← dblPass o (i + 1) f2 prs ts
    pure (f', t2 :: next)
  | _, f, _, _ => pure (f, [])

def addPass (o : Ops m F G E) : F → List (Pair G E) → List G → m (F × List G)
  | f, (q, p) :: prs, t :: ts => do
    let (f3, t3) ← o.add f t q p
    let (f', next) ← addPass o f3 prs ts
    pure (f', t3 :: next)
  | f, _, _ => pure (f, [])

def step (o : Ops m F G E) (pairs : List (Pair G E)) (st : F × List G) (bit : Nat) : m (F × List G) := do
  let (f, ts) ← dblPass o 0 st.1 pairs st.2
  if bit = 1 then addPass o f pairs ts else pure (f, ts)

/-- `fn miller(pairs: Span<(G2, G1)>) -> F12`. -/
def miller (o : Ops m F G E) (pairs : List (Pair G E)) : m F := do
  let (f, _) ← xBits.foldlM (step o pairs) (o.one, pairs.map (fun pr => pr.1))
  pure f

/-- `(q, miller_prep(p))`. -/
def prepPair (prep : E → m E) (p : E) (q : G) : m (Pair G E) := do
  let pp ← prep p
  pure (q, pp)

end Driver

section Rel

variable {m n : Type → Type} [Monad m] [Monad n] {F G E : Type}

structure OpsRel (R : MRel m n) (o : Ops m F G E) (o' : Ops n F G E) : Prop where
  one : o.one = o'.one
  dblSq : ∀ f t p, R.R (o.dblSq f t p) (o'.dblSq f t p)
  dbl : ∀ f t p, R.R (o.dbl f t p) (o'.dbl f t p)
  add : ∀ f t q p, R.R (o.add f t q p) (o'.add f t q p)

variable (R : MRel m n) (o : Ops m F G E) (o' : Ops n F G E) (h : OpsRel R o o')
include h

theorem dblPass_rel : ∀ (prs : List (Pair G E)) (i : Nat) (f : F) (ts : List G),
    R.R (dblPass o i f prs ts) (dblPass o' i f prs ts)
  | [], i, f, ts => by simp only [dblPass]; exact R.pure_rel _
  | (_ :: _), i, f, [] => by simp only [dblPass]; exact R.pure_rel _
  | ((q, p) :: prs), i, f, (t :: ts) => by
    simp only [dblPass]
    split
    · exact R.bind_rel _ _ _ _ (h.dblSq _ _ _) (fun _ => R.bind_rel _ _ _ _ (dblPass_rel prs _ _ _)
        (fun _ => R.pure_rel _))
    · exact R.bind_rel _ _ _ _ (h.dbl _ _ _) (fun _ => R.bind_rel _ _ _ _ (dblPass_rel prs _ _ _)
        (fun _ => R.pure_rel _))

theorem addPass_rel : ∀ (prs : List (Pair G E)) (f : F) (ts : List G),
    R.R (addPass o f prs ts) (addPass o' f prs ts)
  | [], f, ts => by simp only [addPass]; exact R.pure_rel _
  | (_ :: _), f, [] => by simp only [addPass]; exact R.pure_rel _
  | ((q, p) :: prs), f, (t :: ts) => by
    simp only [addPass]
    exact R.bind_rel _ _ _ _ (h.add _ _ _ _) (fun _ => R.bind_rel _ _ _ _
      (addPass_rel prs _ _) (fun _ => R.pure_rel _))

theorem miller_rel (pairs : List (Pair G E)) : R.R (miller o pairs) (miller o' pairs) := by
  unfold miller
  rw [h.one]
  refine R.bind_rel _ _ _ _ ?_ (fun _ => R.pure_rel _)
  refine foldlM_rel R _ _ (fun st d => ?_) _ _
  unfold step
  refine R.bind_rel _ _ _ _ (dblPass_rel R o o' h _ _ _ _) (fun x => ?_)
  by_cases hd : d = 1
  · simp only [hd, ite_true]
    exact addPass_rel R o o' h _ _ _
  · simp only [hd, ite_false]
    exact R.pure_rel _

end Rel

/-! ## The circuits -/

open Circuits.Bls BlsRef

noncomputable section

def circOps : Ops Circ (F12 Fp) (G2 Fp) (G1 Fp) :=
  ⟨Tower.F12.one, miller_dbl_sq, miller_dbl, miller_add⟩

/-- The Cairo `miller` on pairs (q, miller_prep(p)). -/
def cairoMiller (pairs : List (Pair (G2 Fp) (G1 Fp))) : Circ (F12 Fp) := miller circOps pairs

/-- The pair `pairing` and `kzg` build from p and q, by the circuits. -/
def cairoPair (p : G1 Fp) (q : G2 Fp) : Circ (Pair (G2 Fp) (G1 Fp)) := prepPair miller_prep p q

end

/-! ## Computable steps (for the differential test) -/

def millerDblW (i : Fp) (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) : F12 Fp × G2 Fp :=
  let f := if sq then Ref.sq12 xi f else f
  let (l, t2) := tangentW i t
  (mulLine f l t p.x p.y, t2)

def millerAddW (i : Fp) (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) : F12 Fp × G2 Fp :=
  let (l, t2) := chordW i t q
  (mulLine f l t p.x p.y, t2)

def dblC (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) : Option (F12 Fp × G2 Fp) :=
  let d := Ref.norm2 (Ref.add t.y t.y)
  let i := invC d
  if d * i = 1 then some (millerDblW i sq f t p) else none

def addC (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) : Option (F12 Fp × G2 Fp) :=
  let d := Ref.norm2 (Ref.sub q.x t.x)
  let i := invC d
  if d * i = 1 then some (millerAddW i f t q p) else none

def compOps : Ops Option (F12 Fp) (G2 Fp) (G1 Fp) := ⟨Tower.F12.one, dblC true, dblC false, addC⟩

def prepC (p : G1 Fp) : Option (G1 Fp) :=
  let i := invC p.y
  if p.y * i = 1 then some ⟨i, Ref.fneg (p.x * i)⟩ else none

def compMiller (pairs : List (Pair (G2 Fp) (G1 Fp))) : Option (F12 Fp) := miller compOps pairs
def compPair (p : G1 Fp) (q : G2 Fp) : Option (Pair (G2 Fp) (G1 Fp)) := prepPair prepC p q

theorem one_ne_zero : (1 : Fp) ≠ 0 := by decide

theorem checked {d i : Fp} (hd : d * i = 1) : d ≠ 0 ∧ inv d = i :=
  ⟨ne_zero_of_mul _ _ one_ne_zero hd, inv_eq_of_mul _ _ hd⟩

theorem dblC_spec (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (y : F12 Fp × G2 Fp)
    (hy : dblC sq f t p = some y) :
    Ref.norm2 (Ref.add t.y t.y) ≠ 0 ∧ millerDbl sq f t p = y := by
  simp only [dblC] at hy
  split at hy
  · rename_i hd
    injection hy with hy
    subst hy
    obtain ⟨hne, hi⟩ := checked hd
    refine ⟨hne, ?_⟩
    unfold millerDbl millerDblW
    rw [tangent_eqW, hi]
  · cases hy

theorem dblSqC_rel (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    optCirc.R (dblC true f t p) (miller_dbl_sq f t p) :=
  optCirc_of (miller_dbl_sq_ok f t p) (miller_dbl_sq_ref f t p) (dblC_spec true f t p)

theorem dblC_rel (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) :
    optCirc.R (dblC false f t p) (miller_dbl f t p) :=
  optCirc_of (miller_dbl_ok f t p) (miller_dbl_ref f t p) (dblC_spec false f t p)

theorem addC_rel (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) :
    optCirc.R (addC f t q p) (miller_add f t q p) := by
  refine optCirc_of (miller_add_ok f t q p) (miller_add_ref f t q p) (fun y hy => ?_)
  simp only [addC] at hy
  split at hy
  · rename_i hd
    injection hy with hy
    subst hy
    obtain ⟨hne, hi⟩ := checked hd
    refine ⟨hne, ?_⟩
    unfold millerAdd millerAddW
    rw [chord_eqW, hi]
  · cases hy

theorem circOps_eq : circOps = ⟨Tower.F12.one, miller_dbl_sq, miller_dbl, miller_add⟩ := rfl
theorem compOps_eq : compOps = ⟨Tower.F12.one, dblC true, dblC false, addC⟩ := rfl

theorem comp_rel : OpsRel optCirc compOps circOps := by
  rw [circOps_eq, compOps_eq]
  refine ⟨rfl, fun f t p => ?_, fun f t p => ?_, fun f t q p => ?_⟩ <;> dsimp only
  · exact dblSqC_rel f t p
  · exact dblC_rel f t p
  · exact addC_rel f t q p

/-- A computable run that returns `some f` certifies the Cairo `miller`:
every step's inverse gate is nonzero and the result is f. -/
theorem comp_sound (pairs : List (Pair (G2 Fp) (G1 Fp))) (f : F12 Fp) (h : compMiller pairs = some f) :
    (cairoMiller pairs).ok ∧ (cairoMiller pairs).out = f :=
  miller_rel optCirc compOps circOps comp_rel pairs f h

theorem compPair_sound (p : G1 Fp) (q : G2 Fp) (pr : Pair (G2 Fp) (G1 Fp)) (h : compPair p q = some pr) :
    (cairoPair p q).ok ∧ (cairoPair p q).out = pr := by
  refine optCirc.bind_rel _ _ _ _ ?_ (fun _ => optCirc.pure_rel _) pr h
  refine optCirc_of (miller_prep_ok p) (miller_prep_ref p) (fun y hy => ?_)
  simp only [prepC] at hy
  split at hy
  · rename_i hd
    injection hy with hy
    subst hy
    obtain ⟨hne, hi⟩ := checked hd
    rw [hi]
    exact ⟨hne, rfl⟩
  · cases hy

end Hyperdrive.PrecompileProof.BlsMiller
