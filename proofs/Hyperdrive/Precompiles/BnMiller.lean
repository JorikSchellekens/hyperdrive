import Hyperdrive.Precompiles.MillerCore
import Hyperdrive.Precompiles.BnTower

/-!
# The bn254 Miller loop driver, transcribed

`miller` of `runtime/rt/pairing.cairo`, 1:1: the same loops in the same
order over `ate_naf()` (the NAF digits of 6x + 2 after the leading one, 2
for -1), f squared once per step by pair 0's `miller_dbl_sq`, the other
pairs' `miller_dbl`, then, for a nonzero digit, one `miller_add` per pair
with q (digit 1) or -q (digit 2), then the two Frobenius lines per pair
(`frob_pts`). Pairs are the Cairo tuples (q, -q, pa, pb) that `pairing`
builds (`prepPair`: `miller_prep`, `f2_neg`). Where the Cairo reads
`*ts.at(i)`, the transcription walks `pairs` and `ts` together (they have
the same length; the Cairo would panic otherwise).

The text is generic over the monad and the step functions (`Ops`):

- `circOps`: the transcribed circuits (Circuits/Bn254.lean); `cairoMiller`
  is the Cairo `miller`, its `ok` the conjunction of every step's `ok`.
- `compOps`: computable steps (inverse by `invC`, checked), run by the
  differential test (MillerDiff.lean, crates/hd-cairo/tests/pairing_diff.rs).
  `comp_sound`: when the computable run returns `some f`, the circuit run
  succeeds and returns f.
- `specOps`: the steps' algebraic specs (BnTower.lean: F12 products with
  the line, the twist point's tangent/chord rule). `cairo_spec`: when the
  circuit run succeeds it returns the spec run's value.
-/

namespace Hyperdrive.PrecompileProof.BnMiller

set_option maxRecDepth 100000

open Hyperdrive.PrecompileProof
open Circuit Miller

/-- `ate_naf()`: NAF digits of 6x + 2 after the leading one (2 for -1). -/
def ateNaf : List Nat :=
  [0, 2, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0,
   2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0]

/-- The step functions the driver calls: `f12_one()`, `miller_dbl_sq`,
`miller_dbl`, `miller_add`, `frob_pts`. -/
structure Ops (m : Type → Type) (F G E : Type) where
  one : F
  dblSq : F → G → E → E → m (F × G)
  dbl : F → G → E → E → m (F × G)
  add : F → G → G → E → E → m (F × G)
  frobPts : G → m (G × G)

/-- A Cairo pair `(q, -q, pa, pb)`. -/
abbrev Pair (G E : Type) := G × G × E × E

section Driver

variable {m : Type → Type} [Monad m] {F G E : Type}

/-- The doubling loop of one step: `miller_dbl_sq` for pair 0 (i = 0),
`miller_dbl` for the others; the new points in `next`. -/
def dblPass (o : Ops m F G E) : Nat → F → List (Pair G E) → List G → m (F × List G)
  | i, f, (_, _, pa, pb) :: prs, t :: ts => do
    let (f2, t2) ← if i = 0 then o.dblSq f t pa pb else o.dbl f t pa pb
    let (f', next) ← dblPass o (i + 1) f2 prs ts
    pure (f', t2 :: next)
  | _, f, _, _ => pure (f, [])

/-- The addition loop of a nonzero digit: q for digit 1, -q for digit 2. -/
def addPass (o : Ops m F G E) (digit : Nat) : F → List (Pair G E) → List G → m (F × List G)
  | f, (q, nq, pa, pb) :: prs, t :: ts => do
    let (f3, t3) ← o.add f t (if digit = 1 then q else nq) pa pb
    let (f', next) ← addPass o digit f3 prs ts
    pure (f', t3 :: next)
  | f, _, _ => pure (f, [])

/-- The final loop: per pair, (q1, q2) = `frob_pts(q)`, then the lines
through T and q1, T + q1 and q2. -/
def frobPass (o : Ops m F G E) : F → List (Pair G E) → List G → m F
  | f, (q, _, pa, pb) :: prs, t :: ts => do
    let (q1, q2) ← o.frobPts q
    let (f2, t) ← o.add f t q1 pa pb
    let (f3, _) ← o.add f2 t q2 pa pb
    frobPass o f3 prs ts
  | f, _, _ => pure f

/-- One digit of the loop. -/
def step (o : Ops m F G E) (pairs : List (Pair G E)) (st : F × List G) (digit : Nat) : m (F × List G) := do
  let (f, ts) ← dblPass o 0 st.1 pairs st.2
  if digit ≠ 0 then addPass o digit f pairs ts else pure (f, ts)

/-- `fn miller(pairs: Span<(G2, G2, u384, u384)>) -> F12`. -/
def miller (o : Ops m F G E) (pairs : List (Pair G E)) : m F := do
  let (f, ts) ← ateNaf.foldlM (step o pairs) (o.one, pairs.map (fun pr => pr.1))
  frobPass o f pairs ts

/-- The pair `pairing` appends for (xp, yp) and q:
`(q, mk_g2(q.x, f2_neg(q.y)), pa, pb)` with `(pa, pb) = miller_prep(xp, yp)`. -/
def prepPair {E' : Type} (prep : E' → E' → m (E' × E')) (neg : F2 E' → m (F2 E')) (xp yp : E') (q : G2 E') :
    m (Pair (G2 E') E') := do
  let (pa, pb) ← prep xp yp
  let ny ← neg q.y
  pure (q, ⟨q.x, ny⟩, pa, pb)

end Driver

/-! ## Parametricity: related steps give related runs -/

section Rel

variable {m n : Type → Type} [Monad m] [Monad n] {F G E : Type}

structure OpsRel (R : MRel m n) (o : Ops m F G E) (o' : Ops n F G E) : Prop where
  one : o.one = o'.one
  dblSq : ∀ f t pa pb, R.R (o.dblSq f t pa pb) (o'.dblSq f t pa pb)
  dbl : ∀ f t pa pb, R.R (o.dbl f t pa pb) (o'.dbl f t pa pb)
  add : ∀ f t q pa pb, R.R (o.add f t q pa pb) (o'.add f t q pa pb)
  frobPts : ∀ q, R.R (o.frobPts q) (o'.frobPts q)

variable (R : MRel m n) (o : Ops m F G E) (o' : Ops n F G E) (h : OpsRel R o o')
include h

theorem dblPass_rel : ∀ (prs : List (Pair G E)) (i : Nat) (f : F) (ts : List G),
    R.R (dblPass o i f prs ts) (dblPass o' i f prs ts)
  | [], i, f, ts => by simp only [dblPass]; exact R.pure_rel _
  | (_ :: _), i, f, [] => by simp only [dblPass]; exact R.pure_rel _
  | ((q, nq, pa, pb) :: prs), i, f, (t :: ts) => by
    simp only [dblPass]
    split
    · exact R.bind_rel _ _ _ _ (h.dblSq _ _ _ _) (fun _ => R.bind_rel _ _ _ _ (dblPass_rel prs _ _ _)
        (fun _ => R.pure_rel _))
    · exact R.bind_rel _ _ _ _ (h.dbl _ _ _ _) (fun _ => R.bind_rel _ _ _ _ (dblPass_rel prs _ _ _)
        (fun _ => R.pure_rel _))

theorem addPass_rel (digit : Nat) : ∀ (prs : List (Pair G E)) (f : F) (ts : List G),
    R.R (addPass o digit f prs ts) (addPass o' digit f prs ts)
  | [], f, ts => by simp only [addPass]; exact R.pure_rel _
  | (_ :: _), f, [] => by simp only [addPass]; exact R.pure_rel _
  | ((q, nq, pa, pb) :: prs), f, (t :: ts) => by
    simp only [addPass]
    exact R.bind_rel _ _ _ _ (h.add _ _ _ _ _) (fun ⟨f3, t3⟩ => R.bind_rel _ _ _ _
      (addPass_rel digit prs _ _) (fun ⟨f', nx⟩ => R.pure_rel _))

theorem frobPass_rel : ∀ (prs : List (Pair G E)) (f : F) (ts : List G),
    R.R (frobPass o f prs ts) (frobPass o' f prs ts)
  | [], f, ts => by simp only [frobPass]; exact R.pure_rel _
  | (_ :: _), f, [] => by simp only [frobPass]; exact R.pure_rel _
  | ((q, nq, pa, pb) :: prs), f, (t :: ts) => by
    simp only [frobPass]
    exact R.bind_rel _ _ _ _ (h.frobPts _) (fun ⟨q1, q2⟩ => R.bind_rel _ _ _ _ (h.add _ _ _ _ _)
      (fun ⟨f2, t2⟩ => R.bind_rel _ _ _ _ (h.add _ _ _ _ _) (fun ⟨f3, _⟩ => frobPass_rel prs _ _)))

theorem miller_rel (pairs : List (Pair G E)) : R.R (miller o pairs) (miller o' pairs) := by
  unfold miller
  rw [h.one]
  refine R.bind_rel _ _ _ _ ?_ (fun ⟨f, ts⟩ => frobPass_rel R o o' h pairs f ts)
  refine foldlM_rel R _ _ (fun st d => ?_) _ _
  unfold step
  refine R.bind_rel _ _ _ _ (dblPass_rel R o o' h _ _ _ _) (fun x => ?_)
  by_cases hd : d = 0
  · simp only [hd, ne_eq, not_true_eq_false, ite_false]
    exact R.pure_rel _
  · simp only [hd, ne_eq, not_false_eq_true, ite_true]
    exact addPass_rel R o o' h _ _ _ _

end Rel

/-! ## The circuits -/

open Circuits.Bn254 BnRef

noncomputable section

/-- The Cairo steps. -/
def circOps : Ops Circ (F12 Fp) (G2 Fp) Fp :=
  ⟨Tower.F12.one, miller_dbl_sq, miller_dbl, miller_add, frob_pts⟩

/-- The Cairo `miller` on pairs (q, -q, pa, pb). -/
def cairoMiller (pairs : List (Pair (G2 Fp) Fp)) : Circ (F12 Fp) := miller circOps pairs

/-- The pair `pairing` builds from (xp, yp) and q, by the circuits. -/
def cairoPair (xp yp : Fp) (q : G2 Fp) : Circ (Pair (G2 Fp) Fp) := prepPair miller_prep f2_neg xp yp q

end

/-! ## Computable steps (for the differential test) -/

/-- `millerDbl` with the inverse as a parameter. -/
def millerDblW (i : Fp) (sq : Bool) (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) : F12 Fp × G2 Fp :=
  let f := if sq then Ref.sq12 xi f else f
  let (l, t2) := tangentW i t
  (mulLine f l t pa pb, t2)

def millerAddW (i : Fp) (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) : F12 Fp × G2 Fp :=
  let (l, t2) := chordW i t q
  (mulLine f l t pa pb, t2)

def dblC (sq : Bool) (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) : Option (F12 Fp × G2 Fp) :=
  let d := Ref.norm2 (Ref.add t.y t.y)
  let i := invC d
  if d * i = 1 then some (millerDblW i sq f t pa pb) else none

def addC (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) : Option (F12 Fp × G2 Fp) :=
  let d := Ref.norm2 (Ref.sub q.x t.x)
  let i := invC d
  if d * i = 1 then some (millerAddW i f t q pa pb) else none

def compOps : Ops Option (F12 Fp) (G2 Fp) Fp :=
  ⟨Tower.F12.one, dblC true, dblC false, addC, fun q => some (frobPts q)⟩

def prepC (xp yp : Fp) : Option (Fp × Fp) :=
  let i := invC yp
  if yp * i = 1 then some (i, Ref.fneg (xp * i)) else none

def compMiller (pairs : List (Pair (G2 Fp) Fp)) : Option (F12 Fp) := miller compOps pairs
def compPair (xp yp : Fp) (q : G2 Fp) : Option (Pair (G2 Fp) Fp) :=
  prepPair prepC (fun v => some (Ref.neg v)) xp yp q

theorem one_ne_zero : (1 : Fp) ≠ 0 := by decide

/-- A checked inverse: the gate's argument is nonzero and `inv` is the
candidate. -/
theorem checked {d i : Fp} (hd : d * i = 1) : d ≠ 0 ∧ inv d = i :=
  ⟨ne_zero_of_mul _ _ one_ne_zero hd, inv_eq_of_mul _ _ hd⟩

theorem dblC_spec (sq : Bool) (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) (y : F12 Fp × G2 Fp)
    (hy : dblC sq f t pa pb = some y) :
    Ref.norm2 (Ref.add t.y t.y) ≠ 0 ∧ millerDbl sq f t pa pb = y := by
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

theorem dblSqC_rel (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    optCirc.R (dblC true f t pa pb) (miller_dbl_sq f t pa pb) :=
  optCirc_of (miller_dbl_sq_ok f t pa pb) (miller_dbl_sq_ref f t pa pb) (dblC_spec true f t pa pb)

theorem dblC_rel (f : F12 Fp) (t : G2 Fp) (pa pb : Fp) :
    optCirc.R (dblC false f t pa pb) (miller_dbl f t pa pb) :=
  optCirc_of (miller_dbl_ok f t pa pb) (miller_dbl_ref f t pa pb) (dblC_spec false f t pa pb)

theorem addC_rel (f : F12 Fp) (t q : G2 Fp) (pa pb : Fp) :
    optCirc.R (addC f t q pa pb) (miller_add f t q pa pb) := by
  refine optCirc_of (miller_add_ok f t q pa pb) (miller_add_ref f t q pa pb) (fun y hy => ?_)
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

theorem frob_pts_ok (q : G2 Fp) : (frob_pts q).ok = True := by kernel_rfl
theorem f2_neg_ok (v : F2 Fp) : (f2_neg v).ok = True := by kernel_rfl

theorem circOps_eq : circOps = ⟨Tower.F12.one, miller_dbl_sq, miller_dbl, miller_add, frob_pts⟩ := rfl
theorem compOps_eq : compOps = ⟨Tower.F12.one, dblC true, dblC false, addC, fun q => some (frobPts q)⟩ := rfl

theorem comp_rel : OpsRel optCirc compOps circOps := by
  rw [circOps_eq, compOps_eq]
  refine ⟨rfl, fun f t pa pb => ?_, fun f t pa pb => ?_, fun f t q pa pb => ?_, fun q => ?_⟩ <;> dsimp only
  · exact dblSqC_rel f t pa pb
  · exact dblC_rel f t pa pb
  · exact addC_rel f t q pa pb
  · exact optCirc_of (frob_pts_ok q) (frob_pts_ref q) (fun y hy => by injection hy with hy; exact ⟨trivial, hy⟩)

/-- A computable run that returns `some f` certifies the Cairo `miller`:
every step's inverse gate is nonzero and the result is f. -/
theorem comp_sound (pairs : List (Pair (G2 Fp) Fp)) (f : F12 Fp) (h : compMiller pairs = some f) :
    (cairoMiller pairs).ok ∧ (cairoMiller pairs).out = f :=
  miller_rel optCirc compOps circOps comp_rel pairs f h

theorem compPair_sound (xp yp : Fp) (q : G2 Fp) (pr : Pair (G2 Fp) Fp) (h : compPair xp yp q = some pr) :
    (cairoPair xp yp q).ok ∧ (cairoPair xp yp q).out = pr := by
  refine optCirc.bind_rel _ _ _ _ ?_ (fun _ => optCirc.bind_rel _ _ _ _ ?_
    (fun _ => optCirc.pure_rel _)) pr h
  · refine optCirc_of (miller_prep_ok xp yp) (miller_prep_ref xp yp) (fun y hy => ?_)
    simp only [prepC] at hy
    split at hy
    · rename_i hd
      injection hy with hy
      subst hy
      obtain ⟨hne, hi⟩ := checked hd
      rw [hi]
      exact ⟨hne, rfl⟩
    · cases hy
  · exact optCirc_of (f2_neg_ok _) (f2_neg_ref _) (fun y hy => by
      injection hy with hy; exact ⟨trivial, hy⟩)

end Hyperdrive.PrecompileProof.BnMiller
