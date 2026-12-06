import Hyperdrive.Pipeline.Fold

/-!
# Conditions in the lowering (`Lowerer::cond`)

Cairo-Core tests a condition `c` as "the word c is not 0" (`ifNZ`,
`ifZBrk`). The printer realises that test by `Lowerer::cond`: `lt(a, b)` as
`a < b` (likewise `gt`, `eq`), `iszero(x)` as `is_zero(x)` or, when x is
itself such a comparison or `iszero`, as the negated condition of x, and
any other word as `!is_zero(c)`. `condOf` transcribes it into a small
language of Cairo booleans (`CCond`) with its own evaluation (`EvB`):
arguments evaluated as for the call (right to left), comparisons and
`is_zero` native.

`cond_correct`: when the builtins are pure on `lt`, `gt`, `eq`, `iszero`
(`FoldPure`) and those names are not user functions (they are reserved in
Yul), every evaluation of the Yul condition to a value v gives the Cairo
boolean `v != 0` in the same state, and every halt the same halt. The felt
test `is_zero` itself is `WordProof.is_zero_eq`.
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive

variable {St H : Type}

inductive CmpOp
  | lt | gt | eq

def CmpOp.test : CmpOp → Word → Word → Bool
  | .lt, a, b => decide (a < b)
  | .gt, a, b => decide (a > b)
  | .eq, a, b => decide (a = b)

/-- The Cairo booleans `Lowerer::cond` prints. -/
inductive CCond
  /-- `!rt::word::is_zero(e)` -/
  | nz (e : Expr)
  /-- `rt::word::is_zero(e)` -/
  | isz (e : Expr)
  /-- `(a < b)`, `(a > b)`, `(a == b)` on the evaluated arguments -/
  | cmp (op : CmpOp) (a b : Expr)
  /-- `!c` -/
  | not (c : CCond)

def cmpOf : Name → Option CmpOp
  | "lt" => some .lt
  | "gt" => some .gt
  | "eq" => some .eq
  | _ => none

/-- `x` is a comparison or `iszero` builtin call, whose condition `cond`
negates under `iszero`. -/
def negatable (user : Name → Bool) : Expr → Bool
  | .call g [_, _] => !user g && (cmpOf g).isSome
  | .call g [_] => !user g && decide (g = "iszero")
  | _ => false

/-- `Lowerer::cond`: `user f` says whether `f` is a user function (the
lowerer's arity table). -/
def condOf (user : Name → Bool) : Expr → CCond
  | .call f [a, b] =>
    if user f then .nz (.call f [a, b]) else
    match cmpOf f with
    | some op => .cmp op a b
    | none => .nz (.call f [a, b])
  | .call f [x] =>
    if user f || decide (f ≠ "iszero") then .nz (.call f [x]) else
    if negatable user x then .not (condOf user x) else .isz x
  | e => .nz e

/-- The outcome of a Cairo boolean: a value in a state, or a halt. -/
inductive BRes (St H : Type) where
  | ok (st : St) (b : Bool)
  | halt (st : St) (h : H)

/-- Evaluation of the printed condition. -/
inductive EvB (O : Oracle St H) (y : Name → Word) : St → CCond → BRes St H → Prop where
  | nz {st st1 e v} : Ev O y st (.one e) (.val st1 [v]) → EvB O y st (.nz e) (.ok st1 (decide (v ≠ 0)))
  | nzHalt {st st1 e h} : Ev O y st (.one e) (.halt st1 h) → EvB O y st (.nz e) (.halt st1 h)
  | isz {st st1 e v} : Ev O y st (.one e) (.val st1 [v]) → EvB O y st (.isz e) (.ok st1 (decide (v = 0)))
  | iszHalt {st st1 e h} : Ev O y st (.one e) (.halt st1 h) → EvB O y st (.isz e) (.halt st1 h)
  | cmp {st st1 op a b x z} :
      Ev O y st (.args [a, b]) (.val st1 [x, z]) → EvB O y st (.cmp op a b) (.ok st1 (op.test x z))
  | cmpHalt {st st1 op a b h} :
      Ev O y st (.args [a, b]) (.halt st1 h) → EvB O y st (.cmp op a b) (.halt st1 h)
  | not {st c st1 b} : EvB O y st c (.ok st1 b) → EvB O y st (.not c) (.ok st1 (!b))
  | notHalt {st c st1 h} : EvB O y st c (.halt st1 h) → EvB O y st (.not c) (.halt st1 h)

/-- What a Yul condition's result means as a Cairo boolean. -/
def CondRel : Res St H → BRes St H → Prop
  | .val st [v], .ok st' b => st' = st ∧ b = decide (v ≠ 0)
  | .halt st h, .halt st' h' => st' = st ∧ h' = h
  | _, _ => False

theorem cmpOf_eval {f : Name} {op : CmpOp} (h : cmpOf f = some op) (x z : Word) :
    evalB f [x, z] = some (if op.test x z then 1 else 0) := by
  unfold cmpOf at h
  split at h <;> cases h <;> simp [evalB, Op.ofName, Op.eval, CmpOp.test] <;> rfl

theorem ev_two_args {O : Oracle St H} {y : Name → Word} {st : St} {a b : Expr} {r : Res St H}
    (h : Ev O y st (.args [a, b]) r) :
    (∃ st1 x z, r = .val st1 [x, z]) ∨ (∃ st1 hh, r = .halt st1 hh) := by
  cases h with
  | cons ht hh =>
    cases ht with
    | cons hn _ => cases hn; exact Or.inl ⟨_, _, _, rfl⟩
  | haltTail _ => exact Or.inr ⟨_, _, rfl⟩
  | haltHead _ _ => exact Or.inr ⟨_, _, rfl⟩

theorem sizeOf_arg (f : Name) (x : Expr) : sizeOf x < sizeOf (Expr.call f [x]) := by
  simp only [Expr.call.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

/-- **The printed condition is the Yul test.** -/
theorem cond_correct {O : Oracle St H} (hP : FoldPure O) (user : Name → Bool) {y : Name → Word} :
    ∀ (e : Expr) {st : St} {r : Res St H}, Ev O y st (.one e) r →
      ((∃ st1 v, r = .val st1 [v]) ∨ (∃ st1 hh, r = .halt st1 hh)) →
      ∃ b, EvB O y st (condOf user e) b ∧ CondRel r b
  | e, st, r, h, hr => by
    -- the generic case: `!is_zero(e)`
    have generic : ∃ b, EvB O y st (.nz e) b ∧ CondRel r b := by
      rcases hr with ⟨st1, v, rfl⟩ | ⟨st1, hh, rfl⟩
      · exact ⟨_, .nz h, rfl, rfl⟩
      · exact ⟨_, .nzHalt h, rfl, rfl⟩
    match e, h, generic with
    | .call f [a, b], h, generic =>
      simp only [condOf]
      by_cases huf : user f = true
      · rw [if_pos huf]; exact generic
      · rw [if_neg huf]
        cases hc : cmpOf f with
        | none => exact generic
        | some op =>
          simp only
          cases h with
          | call ha ho =>
            rcases ev_two_args ha with ⟨st1, x, z, he⟩ | ⟨st1, hh, he⟩
            · injection he with e1 e2; subst e1 e2
              rw [hP _ _ _ (cmpOf_eval hc x z) _ _ ho]
              refine ⟨_, .cmp ha, rfl, ?_⟩
              cases op.test x z <;> simp
            · cases he
          | callHalt ha => exact ⟨_, .cmpHalt ha, rfl, rfl⟩
    | .call f [x], h, generic =>
      simp only [condOf]
      by_cases hg : (user f || decide (f ≠ "iszero")) = true
      · rw [if_pos hg]; exact generic
      · rw [if_neg hg]
        have hf : f = "iszero" := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
          exact Classical.byContradiction hg.2
        subst hf
        have hx := ev_iszero hP h
        by_cases hneg : negatable user x = true
        · rw [if_pos hneg]
          have : sizeOf x < sizeOf (Expr.call "iszero" [x]) := sizeOf_arg _ x
          rcases hx with ⟨st1, u, rfl, hu⟩ | ⟨st1, hh, rfl, hu⟩
          · obtain ⟨b, eb, rb⟩ := cond_correct hP user x hu (Or.inl ⟨_, _, rfl⟩)
            cases b with
            | ok st2 bb =>
              simp only [CondRel] at rb
              obtain ⟨rfl, rfl⟩ := rb
              refine ⟨_, .not eb, rfl, ?_⟩
              by_cases h0 : u = 0 <;> simp [h0]
            | halt => simp [CondRel] at rb
          · obtain ⟨b, eb, rb⟩ := cond_correct hP user x hu (Or.inr ⟨_, _, rfl⟩)
            cases b with
            | ok => simp [CondRel] at rb
            | halt st2 h2 => exact ⟨_, .notHalt eb, rb⟩
        · rw [if_neg hneg]
          rcases hx with ⟨st1, u, rfl, hu⟩ | ⟨st1, hh, rfl, hu⟩
          · refine ⟨_, .isz hu, rfl, ?_⟩
            by_cases h0 : u = 0 <;> simp [h0]
          · exact ⟨_, .iszHalt hu, rfl, rfl⟩
    | .lit v, _, generic => exact generic
    | .var v, _, generic => exact generic
    | .call f [], _, generic => exact generic
    | .call f (a :: b :: c :: l), _, generic => exact generic
  termination_by e => sizeOf e

end Hyperdrive.PipelineProof
