import Lean

/-!
# A reflective commutative-ring normalizer, and `lin_comb`

`ring_eq` proves `l = r` in a commutative ring (`Lean.Grind.CommRing`)
when both sides normalize to the same polynomial; in `Fin n` coefficients
are reduced mod n (characteristic n). `lin_comb c₁ * h₁, ..., cₖ * hₖ`
proves `l = r` from hypotheses `hᵢ : aᵢ = bᵢ` when
`l - r - Σ cᵢ (aᵢ - bᵢ)` normalizes to 0 (an ideal-membership certificate,
as Mathlib's `linear_combination`).

The normalizer is Lean core's own (the one `grind` uses):
`Lean.Grind.CommRing.Expr.toPoly` / `toPolyC`, with the soundness theorems
`Expr.eq_of_toPoly_eq` / `Expr.eq_of_toPolyC_eq`. This file only adds the
reification (a term of the ring to an `Expr` over atoms) and the tactics;
the kernel checks the normalization (`Eq.refl true`) and the
denotation of the reified terms (definitional unfolding). Nothing here is
trusted beyond the kernel: a wrong reification fails to type-check.

Unlike `grind`, the check is one normalization with no search, so its cost
is predictable: the size of the polynomial.
-/

namespace Hyperdrive.Ring

open Lean Meta Elab Tactic
open Lean.Grind

/-! ## Lemmas -/

theorem sub_eq_zero_iff {α : Type} [CommRing α] {a b : α} : a - b = 0 → a = b := by
  intro h; grind

theorem lc_nil {α : Type} [CommRing α] : (0 : α) = 0 := rfl

theorem lc_cons {α : Type} [CommRing α] {a b s : α} (c : α) (h : a = b) (hs : s = 0) :
    c * (a - b) + s = 0 := by
  subst h hs; grind

theorem lc_close {α : Type} [CommRing α] {l r : α} (s : α) (hs : s = 0) (h : l - r - s = 0) : l = r := by
  subst hs; grind

/-! ## Reification -/

structure St where
  atoms : Array Expr := #[]

abbrev RM := StateRefT St MetaM

def atomIdx (e : Expr) : RM Nat := do
  let s ← get
  for h : i in [:s.atoms.size] do
    if ← withReducible (isDefEq s.atoms[i] e) then return i
  modify fun s => { s with atoms := s.atoms.push e }
  return s.atoms.size

/-- Reify `e : α` into a `CommRing.Expr`: `+ - * ^ (Nat literal)`, negation
and numerals are structure, anything else is an atom. -/
partial def reify (e : Expr) : RM CommRing.Expr := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify a) (← reify b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reify a) (← reify b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reify a) (← reify b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reify a)
  | (``HPow.hPow, #[_, nt, _, _, a, k]) =>
    if nt.isConstOf ``Nat then
      match (← whnfR k).rawNatLit? <|> k.nat? with
      | some n => return .pow (← reify a) n
      | none => return .var (← atomIdx e)
    else return .var (← atomIdx e)
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some k => return .num k
    | none => return .var (← atomIdx e)
  | _ => return .var (← atomIdx e)

def toExprInt (k : Int) : Expr :=
  if k ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit k.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-k - 1).toNat)

partial def exprToExpr : CommRing.Expr → Expr
  | .num k => mkApp (mkConst ``CommRing.Expr.num) (toExprInt k)
  | .natCast k => mkApp (mkConst ``CommRing.Expr.natCast) (mkRawNatLit k)
  | .intCast k => mkApp (mkConst ``CommRing.Expr.intCast) (toExprInt k)
  | .var i => mkApp (mkConst ``CommRing.Expr.var) (mkRawNatLit i)
  | .neg a => mkApp (mkConst ``CommRing.Expr.neg) (exprToExpr a)
  | .add a b => mkApp2 (mkConst ``CommRing.Expr.add) (exprToExpr a) (exprToExpr b)
  | .sub a b => mkApp2 (mkConst ``CommRing.Expr.sub) (exprToExpr a) (exprToExpr b)
  | .mul a b => mkApp2 (mkConst ``CommRing.Expr.mul) (exprToExpr a) (exprToExpr b)
  | .pow a k => mkApp2 (mkConst ``CommRing.Expr.pow) (exprToExpr a) (mkRawNatLit k)

/-- The characteristic to normalize in: n for `Fin n` with n a literal
(after unfolding reducible abbreviations), none otherwise. -/
def charOf (α : Expr) : MetaM (Option Nat) := do
  let α ← whnfR α
  match α.getAppFnArgs with
  | (``Fin, #[n]) =>
    let n ← whnf n
    match n.rawNatLit? with
    | some k => return some k
    | none =>
      match (← Meta.evalNat n) with
      | some k => return some k
      | none => return none
  | _ => return none

/-- Close `l = r` by normalization. -/
def ringEq (g : MVarId) : MetaM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (α, l, r) := t.eq? | throwError "ring_eq: the goal is not an equality"
  unless (← getLevel α) == Level.one do throwError "ring_eq: the ring must be in Type"
  let ((el, er), st) ← (do return (← reify l, ← reify r)).run {}
  let ctx ← if h : 0 < st.atoms.size then
      RArray.toExpr α id (RArray.ofArray st.atoms h)
    else
      RArray.toExpr α id (RArray.leaf l)
  let inst ← synthInstance (mkApp (mkConst ``CommRing [Level.zero]) α)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let ch ← charOf α
  let same := match ch with
    | some c => el.toPolyC c == er.toPolyC c
    | none => el.toPoly == er.toPoly
  unless same do
    let d := match ch with
      | some c => (CommRing.Expr.sub el er).toPolyC c
      | none => (CommRing.Expr.sub el er).toPoly
    throwError "ring_eq: the two sides differ by {repr d} over the atoms {st.atoms}"
  let pf ← match ch with
    | some c =>
      let cE := mkRawNatLit c
      let semi ← mkAppOptM ``Lean.Grind.CommRing.toCommSemiring #[α, inst]
      let _ := semi
      let chInst ← synthInstance (← mkAppOptM ``Lean.Grind.IsCharP #[α, none, cE])
      pure (mkAppN (mkConst ``CommRing.Expr.eq_of_toPolyC_eq [Level.zero])
        #[α, cE, inst, chInst, ctx, exprToExpr el, exprToExpr er, refl])
    | none =>
      pure (mkAppN (mkConst ``CommRing.Expr.eq_of_toPoly_eq [Level.zero])
        #[α, inst, ctx, exprToExpr el, exprToExpr er, refl])
  g.assign (← mkExpectedTypeHint pf t)

/-- `ring_eq` closes `l = r` in a commutative ring by normalization. -/
syntax (name := ringEqTac) "ring_eq" : tactic

@[tactic ringEqTac] def evalRingEq : Tactic := fun _ => do
  ringEq (← getMainGoal)
  replaceMainGoal []

/-- `lin_comb c₁ * h₁, ..., cₖ * hₖ` (or `hᵢ` for coefficient 1) closes
`l = r` when `l - r - Σ cᵢ (aᵢ - bᵢ)` normalizes to 0, for `hᵢ : aᵢ = bᵢ`. -/
syntax (name := linCombTac) "lin_comb" (ppSpace term),* : tactic

@[tactic linCombTac] def evalLinComb : Tactic := fun stx => do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let some (α, l, r) := t.eq? | throwError "lin_comb: the goal is not an equality"
    let zero ← mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 0, none]
    let mut s := zero
    let mut hs ← mkAppOptM ``lc_nil #[α, none]
    for item in stx[1].getSepArgs do
      let (c, h) ← match item with
        | `($c * $h) => pure (← Term.elabTerm c (some α), ← Term.elabTerm h none)
        | _ => pure (← mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 1, none], ← Term.elabTerm item none)
      Term.synthesizeSyntheticMVarsNoPostponing
      let hT ← instantiateMVars (← inferType h)
      let some (_, a, b) := hT.eq? | throwError "lin_comb: {h} is not an equality"
      let hs' ← mkAppOptM ``lc_cons #[α, none, a, b, s, c, h, hs]
      s ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[c, ← mkAppM ``HSub.hSub #[a, b]], s]
      hs := hs'
    let d ← mkAppM ``HSub.hSub #[← mkAppM ``HSub.hSub #[l, r], s]
    let m ← mkFreshExprMVar (← mkEq d zero)
    g.assign (← mkAppOptM ``lc_close #[α, none, l, r, s, hs, m])
    ringEq m.mvarId!
    replaceMainGoal []

end Hyperdrive.Ring
