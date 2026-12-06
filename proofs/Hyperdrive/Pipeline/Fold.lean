import Hyperdrive.Pipeline.Sim
import Hyperdrive.Word
import Hyperdrive.Passes

/-!
# Constant folding (`crates/hd-lower/src/fold.rs`), as a whole pass

`foldProg` transcribes `fold_object`: `foldE` is `Folder::expr` (F1, and
the F2 substitution of constant variables), `strip` / `condE` is
`Folder::cond` (F3), `foldS` / `foldL` are `Folder::stmt` / `block` (F2
dropping the declaration, F4 pruning `if` and `switch` on a literal), and
`asgL` is `collect_assigned`. `evalB` transcribes `fold::eval` (U256
operations as arithmetic on naturals below 2^256), and `eval_spec` proves
it equal to the Yellow Paper definitions (`specB`, reusing `WordProof.Spec`)
on every word, so the evaluator is proved rather than only tested.

`fold_correct`: on a well-scoped program (Yul's lexical scoping without
shadowing, `FoldWF`) whose builtins are pure on the folded names
(`FoldPure`: a call of a folded builtin can only return `evalB`'s value and
leaves the state alone), the folded program simulates the original
(`Simulates B Eq Eq`). The statement-level simulation (`fold_stmt`) keeps
the Yul and folded environments in `Inv`: constant variables hold their
constant in the original, every other variable in scope agrees.

Transcription notes: `Folder::stmt` on a literal `switch` folds the
selected case; here the cases are folded and then selected, which yields the
same statement (`select_fold`). Rust literals are all words; long string
literals (never values) do not occur in the Lean syntax.
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive
open Hyperdrive.WordProof (W)

variable {St H : Type}

/-! ## `fold::eval` and the Yellow Paper -/

/-- The builtins `fold::eval` folds. -/
inductive Op
  | add | sub | mul | div | mod | exp | not | iszero | lt | gt | eq | and | or | xor | shl | shr | byte

def Op.ofName : Name → Option Op
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "mod" => some .mod
  | "exp" => some .exp
  | "not" => some .not
  | "iszero" => some .iszero
  | "lt" => some .lt
  | "gt" => some .gt
  | "eq" => some .eq
  | "and" => some .and
  | "or" => some .or
  | "xor" => some .xor
  | "shl" => some .shl
  | "shr" => some .shr
  | "byte" => some .byte
  | _ => none

/-- `fold::eval`, transcribed: `wrapping_add/sub/mul/pow` are mod 2^256,
`checked_div/rem` with `unwrap_or_default` give 0 for a zero divisor, `!`
complements, `<<` truncates to 256 bits, `b(..)` is 1 or 0. -/
def Op.eval : Op → List Word → Option Word
  | .add, [a, b] => some ((a + b) % W)
  | .sub, [a, b] => some ((a + (W - b)) % W)
  | .mul, [a, b] => some (a * b % W)
  | .div, [a, b] => some (if b = 0 then 0 else a / b)
  | .mod, [a, b] => some (if b = 0 then 0 else a % b)
  | .exp, [a, b] => some (a ^ b % W)
  | .not, [a] => some (W - 1 - a)
  | .iszero, [a] => some (if a = 0 then 1 else 0)
  | .lt, [a, b] => some (if a < b then 1 else 0)
  | .gt, [a, b] => some (if a > b then 1 else 0)
  | .eq, [a, b] => some (if a = b then 1 else 0)
  | .and, [a, b] => some (a &&& b)
  | .or, [a, b] => some (a ||| b)
  | .xor, [a, b] => some (a ^^^ b)
  | .shl, [s, x] => some (if s ≥ 256 then 0 else (x <<< s) % W)
  | .shr, [s, x] => some (if s ≥ 256 then 0 else x >>> s)
  | .byte, [i, x] => some (if i ≥ 32 then 0 else (x >>> (8 * (31 - i))) &&& 255)
  | _, _ => none

/-- The Yellow Paper (appendix H) definition of each folded builtin. Where
`WordProof.Spec` defines the operation, it is used. -/
def Op.spec : Op → List Word → Option Word
  | .add, [a, b] => some ((a + b) % 2 ^ 256)
  | .sub, [a, b] => some (WordProof.Spec.sub a b)
  | .mul, [a, b] => some (a * b % 2 ^ 256)
  | .div, [a, b] => some (if b = 0 then 0 else a / b)
  | .mod, [a, b] => some (if b = 0 then 0 else a % b)
  | .exp, [a, b] => some (WordProof.Spec.exp a b)
  | .not, [a] => some (WordProof.Spec.not a)
  | .iszero, [a] => some (if a = 0 then 1 else 0)
  | .lt, [a, b] => some (if a < b then 1 else 0)
  | .gt, [a, b] => some (if b < a then 1 else 0)
  | .eq, [a, b] => some (if a = b then 1 else 0)
  | .and, [a, b] => some (Nat.land a b)
  | .or, [a, b] => some (Nat.lor a b)
  | .xor, [a, b] => some (Nat.xor a b)
  | .shl, [s, x] => some (WordProof.Spec.shl s x)
  | .shr, [s, x] => some (WordProof.Spec.shr s x)
  | .byte, [i, x] => some (WordProof.Spec.byte i x)
  | _, _ => none

def evalB (f : Name) (vs : List Word) : Option Word := (Op.ofName f).bind fun op => op.eval vs

def specB (f : Name) (vs : List Word) : Option Word := (Op.ofName f).bind fun op => op.spec vs

theorem shl_spec (a b : Nat) : (if a ≥ 256 then 0 else b <<< a % W) = WordProof.Spec.shl a b := by
  unfold WordProof.Spec.shl
  rw [Nat.shiftLeft_eq]
  by_cases h : a < 256
  · simp [h, show ¬ a ≥ 256 by omega]
  · simp [h, show a ≥ 256 by omega]

theorem shr_spec (a b : Nat) : (if a ≥ 256 then 0 else b >>> a) = WordProof.Spec.shr a b := by
  unfold WordProof.Spec.shr
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : a < 256
  · simp [h, show ¬ a ≥ 256 by omega]
  · simp [h, show a ≥ 256 by omega]

theorem byte_spec (a b : Nat) :
    (if a ≥ 32 then 0 else b >>> (8 * (31 - a)) &&& 255) = WordProof.Spec.byte a b := by
  unfold WordProof.Spec.byte
  rw [Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : a < 32
  · simp [h, show ¬ a ≥ 32 by omega]
  · simp [h, show a ≥ 32 by omega]

theorem op_eval_spec (op : Op) (vs : List Word) (hw : ∀ v ∈ vs, v < W) : op.eval vs = op.spec vs := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> cases op <;> simp only [Op.eval, Op.spec]
  all_goals first
    | rfl
    | (rw [← WordProof.sub_eq _ _ (hw _ (by simp)) (hw _ (by simp))]; rfl)
    | rw [shl_spec]
    | rw [shr_spec]
    | rw [byte_spec]

/-- **`fold::eval` is the EVM.** On words, the transcribed evaluator agrees
with the Yellow Paper definition of every builtin it folds. -/
theorem eval_spec (f : Name) (vs : List Word) (hw : ∀ v ∈ vs, v < W) : evalB f vs = specB f vs := by
  unfold evalB specB
  cases Op.ofName f with
  | none => rfl
  | some op => exact op_eval_spec op vs hw

/-! ## The pass, transcribed -/

/-- Constant variables in scope (`Folder::consts`). -/
abbrev Consts := Name → Option Word

def Consts.set (K : Consts) (x : Name) (v : Word) : Consts := fun z => if z = x then some v else K z

/-- `as_lit`. -/
def litVal : Expr → Option Word
  | .lit v => some v
  | _ => none

def litVals : List Expr → Option (List Word)
  | [] => some []
  | e :: es =>
    match litVal e, litVals es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

mutual
/-- `Folder::expr`: constants substituted (F2), pure builtins on literals
evaluated (F1). -/
def foldE (K : Consts) : Expr → Expr
  | .lit v => .lit v
  | .var x =>
    match K x with
    | some v => .lit v
    | none => .var x
  | .call f args =>
    match litVals (foldEs K args) with
    | some vs =>
      match evalB f vs with
      | some v => .lit v
      | none => .call f (foldEs K args)
    | none => .call f (foldEs K args)
def foldEs (K : Consts) : List Expr → List Expr
  | [] => []
  | e :: es => foldE K e :: foldEs K es
end

/-- The loop of `Folder::cond`: `iszero(iszero(e))` -> `e`, repeatedly (F3). -/
def strip : Expr → Expr
  | .call f [.call g [a]] => if f = "iszero" ∧ g = "iszero" then strip a else .call f [.call g [a]]
  | e => e

/-- `Folder::cond`. -/
def condE (K : Consts) (e : Expr) : Expr := strip (foldE K e)

mutual
/-- `collect_assigned`: every variable assigned in a block. -/
def asgS : Stmt → List Name
  | .block ss => asgL ss
  | .assign xs _ => xs
  | .if_ _ b => asgL b
  | .switch _ cs d => asgCases cs ++ asgOpt d
  | .for_ i _ p b => asgL i ++ asgL p ++ asgL b
  | .loop_ _ p b => asgL p ++ asgL b
  | _ => []
def asgL : List Stmt → List Name
  | [] => []
  | s :: ss => asgS s ++ asgL ss
def asgCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => asgL b ++ asgCases cs
def asgOpt : Option (List Stmt) → List Name
  | none => []
  | some b => asgL b
end

mutual
/-- `Folder::stmt` with assigned set `A` and constants `K`: the statements
it emits and the constants after it. -/
def foldS (A : List Name) (K : Consts) : Stmt → Consts × List Stmt
  | .block ss => (K, [.block (foldL A K ss).2])
  | .letv xs e =>
    match xs, e.map (foldE K) with
    | [x], some (.lit c) => if x ∈ A then (K, [.letv [x] (some (.lit c))]) else (K.set x c, [])
    | _, e' => (K, [.letv xs e'])
  | .assign xs e => (K, [.assign xs (foldE K e)])
  | .expr e => (K, [.expr (foldE K e)])
  | .if_ c b =>
    match condE K c with
    | .lit v => if v = 0 then (K, []) else (K, [.block (foldL A K b).2])
    | c' => (K, [.if_ c' (foldL A K b).2])
  | .switch e cs d =>
    match foldE K e with
    | .lit v =>
      match select v (foldCases A K cs) (foldOpt A K d) with
      | some b => (K, [.block b])
      | none => (K, [])
    | e' => (K, [.switch e' (foldCases A K cs) (foldOpt A K d)])
  | .for_ i c p b =>
    (K, [.for_ (foldL A K i).2 (condE (foldL A K i).1 c) (foldL A (foldL A K i).1 p).2
      (foldL A (foldL A K i).1 b).2])
  | .loop_ c p b => (K, [.loop_ (condE K c) (foldL A K p).2 (foldL A K b).2])
  | .brk => (K, [.brk])
  | .cont => (K, [.cont])
  | .leave => (K, [.leave])
/-- `Folder::block` without its scope: the constants flow to the end. -/
def foldL (A : List Name) (K : Consts) : List Stmt → Consts × List Stmt
  | [] => (K, [])
  | s :: ss => ((foldL A (foldS A K s).1 ss).1, (foldS A K s).2 ++ (foldL A (foldS A K s).1 ss).2)
def foldCases (A : List Name) (K : Consts) : List (Word × List Stmt) → List (Word × List Stmt)
  | [] => []
  | (u, b) :: cs => (u, (foldL A K b).2) :: foldCases A K cs
def foldOpt (A : List Name) (K : Consts) : Option (List Stmt) → Option (List Stmt)
  | none => none
  | some b => some (foldL A K b).2
end

/-- `fold_scope`: a function body or the top-level code, with its own
assigned set and no constants. -/
def foldBody (ss : List Stmt) : List Stmt := (foldL (asgL ss) (fun _ => none) ss).2

def foldFd (fd : FunDef) : FunDef := { fd with body := foldBody fd.body }

/-- `fold_object`. -/
def foldProg (p : Program) : Program :=
  { code := foldBody p.code, fns := p.fns.map fun nf => (nf.1, foldFd nf.2) }


/-! ## Scoping

Yul is lexically scoped and solc never shadows a variable. `ScS Γ s`: `s`
reads and assigns only variables in scope `Γ`, and declares only variables
not in scope; a declaration's scope is the rest of its block (for a `for`
init, the whole loop). The Lean semantics has one flat environment, so this
is what makes a dropped declaration invisible after its block. -/

mutual
def ScE (Γ : List Name) : Expr → Prop
  | .lit _ => True
  | .var x => x ∈ Γ
  | .call _ args => ScEs Γ args
def ScEs (Γ : List Name) : List Expr → Prop
  | [] => True
  | e :: es => ScE Γ e ∧ ScEs Γ es
end

def ScO (Γ : List Name) : Option Expr → Prop
  | none => True
  | some e => ScE Γ e

/-- Variables a statement declares in its enclosing block. -/
def declS : Stmt → List Name
  | .letv xs _ => xs
  | _ => []

def declL : List Stmt → List Name
  | [] => []
  | s :: ss => declS s ++ declL ss

mutual
def ScS (Γ : List Name) : Stmt → Prop
  | .block ss => ScL Γ ss
  | .letv xs e => (∀ x ∈ xs, x ∉ Γ) ∧ ScO Γ e
  | .assign xs e => (∀ x ∈ xs, x ∈ Γ) ∧ ScE Γ e
  | .expr e => ScE Γ e
  | .if_ c b => ScE Γ c ∧ ScL Γ b
  | .switch e cs d => ScE Γ e ∧ ScCases Γ cs ∧ ScOpt Γ d
  | .for_ i c p b => ScL Γ i ∧ ScE (Γ ++ declL i) c ∧ ScL (Γ ++ declL i) p ∧ ScL (Γ ++ declL i) b
  | .loop_ c p b => ScE Γ c ∧ ScL Γ p ∧ ScL Γ b
  | .brk => True
  | .cont => True
  | .leave => True
def ScL (Γ : List Name) : List Stmt → Prop
  | [] => True
  | s :: ss => ScS Γ s ∧ ScL (Γ ++ declS s) ss
def ScCases (Γ : List Name) : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => ScL Γ b ∧ ScCases Γ cs
def ScOpt (Γ : List Name) : Option (List Stmt) → Prop
  | none => True
  | some b => ScL Γ b
end

/-- A whole program is well scoped: the top-level code from no variables,
each function body from its parameters and return variables. -/
def Scoped (p : Program) : Prop :=
  ScL [] p.code ∧ ∀ f fd, p.fs f = some fd → ScL (fd.params ++ fd.rets) fd.body

/-! ## The simulation invariant -/

/-- Original environment `y`, folded environment `y'`: every constant
variable holds its constant in `y` (and is in scope and never assigned);
every other variable in scope agrees. -/
def Inv (A Γ : List Name) (K : Consts) (y y' : Name → Word) : Prop :=
  (∀ x v, K x = some v → x ∈ Γ ∧ x ∉ A ∧ y x = v) ∧ (∀ x, x ∈ Γ → K x = none → y' x = y x)

/-- How an original outcome and a folded one correspond: the same kind and
state; for a normal end the invariant after the statement (`Γ'`, `K'`), for
an abrupt one the invariant before it (`Γ`, `K`). -/
def Match (A Γ : List Name) (K : Consts) (Γ' : List Name) (K' : Consts) :
    OutY St H → OutY St H → Prop
  | .normal y st, .normal y' st' => st' = st ∧ Inv A Γ' K' y y'
  | .brk y st, .brk y' st' => st' = st ∧ Inv A Γ K y y'
  | .cont y st, .cont y' st' => st' = st ∧ Inv A Γ K y y'
  | .leave y st, .leave y' st' => st' = st ∧ Inv A Γ K y y'
  | .halt st h, .halt st' h' => st' = st ∧ h' = h
  | _, _ => False

/-- The original oracle can only give a folded builtin's value, in the same
state. -/
def FoldPure (O : Oracle St H) : Prop :=
  ∀ f vs v, evalB f vs = some v → ∀ st r, O f vs st r → r = .val st [v]


/-! ## Expressions -/

theorem litVals_some : ∀ {es : List Expr} {vs : List Word}, litVals es = some vs → es = vs.map .lit
  | [], vs, h => by simp [litVals] at h; subst h; rfl
  | e :: es, vs, h => by
    simp only [litVals] at h
    cases he : litVal e <;> cases hes : litVals es <;> simp [he, hes] at h
    subst h
    cases e <;> simp [litVal] at he
    subst he
    simp [litVals_some hes]

def ScC (Γ : List Name) : Code → Prop
  | .one e => ScE Γ e
  | .args es => ScEs Γ es

def foldC (K : Consts) : Code → Code
  | .one e => .one (foldE K e)
  | .args es => .args (foldEs K es)

section
variable {O1 O2 : Oracle St H} {A Γ : List Name} {K : Consts} {y y' : Name → Word}

/-- Folding an expression (F1, F2 substitution) keeps its result. -/
theorem ev_fold (hP : FoldPure O1) (hS : Sub O1 O2) (hI : Inv A Γ K y y') {st : St} {k : Code}
    {r : Res St H} (h : Ev O1 y st k r) (hs : ScC Γ k) : Ev O2 y' st (foldC K k) r := by
  induction h with
  | lit => exact .lit
  | @var st x =>
    simp only [foldC, foldE]
    cases hk : K x with
    | some v =>
      obtain ⟨_, _, hv⟩ := hI.1 x v hk
      rw [hv]; exact .lit
    | none =>
      have := hI.2 x hs hk
      rw [← this]; exact .var
  | @call st st1 f args vs r ha ho ih =>
    have ih := ih hs
    simp only [foldC] at ih ⊢
    simp only [foldE]
    cases hl : litVals (foldEs K args) with
    | none => exact .call ih (hS _ _ _ _ ho)
    | some ls =>
      simp only
      have he := litVals_some hl
      rw [he] at ih
      have := PassesProof.lits_eval_det O2 y' st ls _ ih
      injection this with h1 h2
      subst h1 h2
      cases hv : evalB f vs with
      | none => rw [he]; exact .call ih (hS _ _ _ _ ho)
      | some v =>
        rw [hP f vs v hv st1 r ho]
        exact .lit
  | @callHalt st st1 f args h0 ha ih =>
    have ih := ih hs
    simp only [foldC] at ih ⊢
    simp only [foldE]
    cases hl : litVals (foldEs K args) with
    | none => exact .callHalt ih
    | some ls =>
      have he := litVals_some hl
      rw [he] at ih
      exact absurd (PassesProof.lits_eval_det O2 y' st ls _ ih) (by simp)
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons (ih1 hs.2) (ih2 hs.1)
  | haltTail _ ih => exact .haltTail (ih hs.2)
  | haltHead _ _ ih1 ih2 => exact .haltHead (ih1 hs.2) (ih2 hs.1)

theorem ev_foldE (hP : FoldPure O1) (hS : Sub O1 O2) (hI : Inv A Γ K y y') {st : St} {e : Expr}
    {r : Res St H} (h : Ev O1 y st (.one e) r) (hs : ScE Γ e) : Ev O2 y' st (.one (foldE K e)) r :=
  ev_fold hP hS hI h hs

end


/-! ## Conditions (F3) -/

/-- Equal results, except that a single value may differ as long as it is
zero exactly when the other is: what a condition observes. -/
def ZEq (r r' : Res St H) : Prop :=
  r' = r ∨ ∃ st v v', r = .val st [v] ∧ r' = .val st [v'] ∧ (v' = 0 ↔ v = 0)

theorem strip_cases (e : Expr) :
    (∃ a, e = .call "iszero" [.call "iszero" [a]] ∧ strip e = strip a) ∨ strip e = e := by
  match e with
  | .lit v => right; simp [strip]
  | .var x => right; simp [strip]
  | .call f [] => right; simp [strip]
  | .call f [.lit v] => right; simp [strip]
  | .call f [.var x] => right; simp [strip]
  | .call f [.call g []] => right; simp [strip]
  | .call f [.call g (a :: b :: l)] => right; simp [strip]
  | .call f (x :: y :: l) => right; simp [strip]
  | .call f [.call g [a]] =>
    by_cases h : f = "iszero" ∧ g = "iszero"
    · left
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, rfl, by simp [strip]⟩
    · right
      rw [strip]; simp only [h]; rfl

theorem foldE_call_inv {K : Consts} {c : Expr} {f : Name} {args' : List Expr}
    (h : foldE K c = .call f args') : ∃ args, c = .call f args ∧ foldEs K args = args' := by
  cases c with
  | lit v => simp [foldE] at h
  | var x =>
    simp only [foldE] at h
    cases hk : K x <;> simp [hk] at h
  | call g args =>
    simp only [foldE] at h
    cases hl : litVals (foldEs K args) with
    | none => simp only [hl] at h; injection h with h1 h2; subst h1 h2; exact ⟨args, rfl, rfl⟩
    | some ls =>
      simp only [hl] at h
      cases hv : evalB g ls with
      | none => simp only [hv] at h; injection h with h1 h2; subst h1 h2; exact ⟨args, rfl, rfl⟩
      | some v => simp [hv] at h

theorem foldEs_single {K : Consts} {args : List Expr} {x : Expr} (h : foldEs K args = [x]) :
    ∃ a, args = [a] ∧ foldE K a = x := by
  match args, h with
  | [a], h => simp only [foldEs] at h; injection h with h1; exact ⟨a, rfl, h1⟩

theorem ev_one_arg {O : Oracle St H} {y : Name → Word} {st : St} {e : Expr} {r : Res St H}
    (h : Ev O y st (.args [e]) r) :
    (∃ st1 v, r = .val st1 [v] ∧ Ev O y st (.one e) (.val st1 [v])) ∨
    (∃ st1 hh, r = .halt st1 hh ∧ Ev O y st (.one e) (.halt st1 hh)) := by
  cases h with
  | cons hn he => cases hn; exact Or.inl ⟨_, _, rfl, he⟩
  | haltTail hn => cases hn
  | haltHead hn he => cases hn; exact Or.inr ⟨_, _, rfl, he⟩

theorem evalB_iszero (u : Word) : evalB "iszero" [u] = some (if u = 0 then 1 else 0) := rfl

/-- `iszero(e)` under a pure oracle: e's value tested, or e's halt. -/
theorem ev_iszero {O : Oracle St H} (hP : FoldPure O) {y : Name → Word} {st : St} {e : Expr}
    {r : Res St H} (h : Ev O y st (.one (.call "iszero" [e])) r) :
    (∃ st1 u, r = .val st1 [if u = 0 then 1 else 0] ∧ Ev O y st (.one e) (.val st1 [u])) ∨
    (∃ st1 hh, r = .halt st1 hh ∧ Ev O y st (.one e) (.halt st1 hh)) := by
  cases h with
  | call ha ho =>
    rcases ev_one_arg ha with ⟨st1, u, he, hu⟩ | ⟨st1, hh, he, _⟩
    · cases he
      exact Or.inl ⟨_, _, hP _ _ _ (evalB_iszero _) _ _ ho, hu⟩
    · cases he
  | callHalt ha =>
    rcases ev_one_arg ha with ⟨st1, u, he, _⟩ | ⟨st1, hh, he, hu⟩
    · cases he
    · cases he; exact Or.inr ⟨_, _, rfl, hu⟩

section
variable {O1 O2 : Oracle St H} {A Γ : List Name} {K : Consts} {y y' : Name → Word}

theorem sizeOf_isz2 (a : Expr) : sizeOf a < sizeOf (Expr.call "iszero" [Expr.call "iszero" [a]]) := by
  simp only [Expr.call.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

theorem isz2 (u v' : Nat) (hv : v' = 0 ↔ u = 0) :
    (v' = 0 ↔ (if (if u = 0 then 1 else 0) = 0 then 1 else 0) = 0) := by
  by_cases hz : u = 0 <;> simp [hz] at hv ⊢ <;> omega

/-- A folded condition (`Folder::cond`) tests the same thing. -/
theorem ev_cond (hP : FoldPure O1) (hS : Sub O1 O2) (hI : Inv A Γ K y y') (c : Expr) {st : St}
    {r : Res St H} (h : Ev O1 y st (.one c) r) (hs : ScE Γ c) :
    ∃ r', Ev O2 y' st (.one (condE K c)) r' ∧ ZEq r r' := by
  unfold condE
  rcases strip_cases (foldE K c) with ⟨a, he, hst⟩ | hst
  · obtain ⟨args, rfl, hargs⟩ := foldE_call_inv he
    obtain ⟨c1, rfl, h1⟩ := foldEs_single hargs
    obtain ⟨args1, rfl, hargs1⟩ := foldE_call_inv h1
    obtain ⟨c2, rfl, h2⟩ := foldEs_single hargs1
    have hs2 : ScE Γ c2 := by simp only [ScE, ScEs] at hs; exact hs.1.1
    rw [hst, ← h2]
    rcases ev_iszero hP h with ⟨st1, u, rfl, hu⟩ | ⟨st1, hh, rfl, hu⟩
    · rcases ev_iszero hP hu with ⟨st2, u2, he2, hu2⟩ | ⟨st2, hh, he2, _⟩
      · injection he2 with e1 e2
        subst e1
        injection e2 with e3
        subst e3
        have : sizeOf c2 < sizeOf (Expr.call "iszero" [Expr.call "iszero" [c2]]) := sizeOf_isz2 c2
        obtain ⟨r', ev', hz⟩ := ev_cond hP hS hI c2 hu2 hs2
        refine ⟨r', ev', ?_⟩
        rcases hz with rfl | ⟨st3, v, v', h3, rfl, hv⟩
        · right; refine ⟨_, _, _, rfl, rfl, ?_⟩
          by_cases hz : u2 = 0 <;> simp [hz]
        · injection h3 with e4 e5; injection e5 with e6; subst e4 e6
          right; refine ⟨_, _, _, rfl, rfl, isz2 _ _ hv⟩
      · cases he2
    · rcases ev_iszero hP hu with ⟨st2, u2, he2, _⟩ | ⟨st2, hh2, he2, hu2⟩
      · cases he2
      · injection he2 with e1 e2
        subst e1 e2
        have : sizeOf c2 < sizeOf (Expr.call "iszero" [Expr.call "iszero" [c2]]) := sizeOf_isz2 c2
        obtain ⟨r', ev', hz⟩ := ev_cond hP hS hI c2 hu2 hs2
        refine ⟨r', ev', ?_⟩
        rcases hz with rfl | ⟨st3, v, v', h3, _, _⟩
        · left; rfl
        · cases h3
  · rw [hst]
    exact ⟨r, ev_foldE hP hS hI h hs, Or.inl rfl⟩
termination_by sizeOf c

end

/-! ## Statements: helpers -/

theorem blkY_app {O : Oracle St H} {y : Name → Word} {st : St} {l1 l2 : List Stmt} {y1 st1}
    {o : OutY St H} (h1 : ExecY O y st (.block l1) (.normal y1 st1)) (h2 : ExecY O y1 st1 (.block l2) o) :
    ExecY O y st (.block (l1 ++ l2)) o := by
  induction l1 generalizing y st with
  | nil => cases h1; exact h2
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt _ hab => simp [OutY.abrupt] at hab

theorem blkY_app_abrupt {O : Oracle St H} {y : Name → Word} {st : St} {l1 l2 : List Stmt}
    {o : OutY St H} (h1 : ExecY O y st (.block l1) o) (ho : o.abrupt) :
    ExecY O y st (.block (l1 ++ l2)) o := by
  induction l1 generalizing y st with
  | nil => cases h1; simp [OutY.abrupt] at ho
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt hs hab => exact .blockAbrupt hs hab

theorem blkY_single {O : Oracle St H} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY O y st s o) : ExecY O y st (.block [s]) o := by
  cases o with
  | normal y1 st1 => exact .blockCons h .blockNil
  | _ => exact .blockAbrupt h (by simp [OutY.abrupt])

theorem unblk1 {O : Oracle St H} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY O y st (.block [s]) o) : ExecY O y st s o := by
  cases h with
  | blockCons hs hn => cases hn; exact hs
  | blockAbrupt hs _ => exact hs

theorem ev_lit_inv {O : Oracle St H} {y : Name → Word} {st : St} {u : Word} {r : Res St H}
    (h : Ev O y st (.one (.lit u)) r) : r = .val st [u] := by
  cases h; rfl

theorem zeq_val {st1 : St} {v : Word} {r' : Res St H} (h : ZEq (.val st1 [v]) r') :
    ∃ v', r' = .val st1 [v'] ∧ (v' = 0 ↔ v = 0) := by
  rcases h with rfl | ⟨st, a, b, h1, rfl, hab⟩
  · exact ⟨v, rfl, Iff.rfl⟩
  · injection h1 with e1 e2; injection e2 with e3; subst e1 e3; exact ⟨b, rfl, hab⟩

theorem zeq_halt {st1 : St} {hh : H} {r' : Res St H} (h : ZEq (.halt st1 hh) r') : r' = .halt st1 hh := by
  rcases h with rfl | ⟨st, a, b, h1, _, _⟩
  · rfl
  · cases h1

theorem upd_not_mem {α : Type} [DecidableEq α] (y : α → Word) :
    ∀ (xs : List α) (vs : List Word) (x : α), x ∉ xs → upd y xs vs x = y x
  | [], _, _, _ => by simp [upd]
  | _ :: _, [], _, _ => by simp [upd]
  | z :: xs, v :: vs, x, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [upd, if_neg h.1]
    exact upd_not_mem y xs vs x h.2

theorem upd_mem_eq {α : Type} [DecidableEq α] (y y' : α → Word) :
    ∀ (xs : List α) (vs : List Word) (x : α), xs.length = vs.length → x ∈ xs →
      upd y xs vs x = upd y' xs vs x
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | z :: xs, v :: vs, x, hl, h => by
    simp only [upd]
    by_cases hx : x = z
    · simp [hx]
    · simp only [if_neg hx]
      simp only [List.mem_cons, hx, false_or] at h
      exact upd_mem_eq y y' xs vs x (by simpa using hl) h

/-- Leaving a scope: declarations `D` (disjoint from `Γ`) are forgotten. -/
theorem inv_weaken {A Γ D : List Name} {K K' : Consts} {y y' : Name → Word}
    (hdom : ∀ x v, K x = some v → x ∈ Γ) (hfr : ∀ x, x ∉ D → K' x = K x) (hdis : ∀ x ∈ D, x ∉ Γ)
    (h : Inv A (Γ ++ D) K' y y') : Inv A Γ K y y' := by
  constructor
  · intro x v hk
    have hx := hdom x v hk
    have hk' : K' x = some v := by rw [hfr x (fun hd => hdis x hd hx)]; exact hk
    obtain ⟨_, hA, hy⟩ := h.1 x v hk'
    exact ⟨hx, hA, hy⟩
  · intro x hx hk
    exact h.2 x (List.mem_append_left _ hx) (by rw [hfr x (fun hd => hdis x hd hx)]; exact hk)

/-- `let xs := ..` kept: both environments bind the same values. -/
theorem inv_let {A Γ xs : List Name} {K : Consts} {y y' : Name → Word} {vs : List Word}
    (h : Inv A Γ K y y') (hx : ∀ x ∈ xs, x ∉ Γ) (hl : xs.length = vs.length) :
    Inv A (Γ ++ xs) K (upd y xs vs) (upd y' xs vs) := by
  constructor
  · intro x v hk
    obtain ⟨hg, hA, hy⟩ := h.1 x v hk
    refine ⟨List.mem_append_left _ hg, hA, ?_⟩
    rw [upd_not_mem y xs vs x (fun hm => hx x hm hg)]; exact hy
  · intro x hx' hk
    by_cases hm : x ∈ xs
    · exact upd_mem_eq y' y xs vs x hl hm
    · rw [upd_not_mem y xs vs x hm, upd_not_mem y' xs vs x hm]
      rcases List.mem_append.1 hx' with hg | hg
      · exact h.2 x hg hk
      · exact absurd hg hm

/-- Assignment to never-constant variables in scope. -/
theorem inv_assign {A Γ xs : List Name} {K : Consts} {y y' : Name → Word} {vs : List Word}
    (h : Inv A Γ K y y') (hA : ∀ x ∈ xs, x ∈ A) (hl : xs.length = vs.length) :
    Inv A Γ K (upd y xs vs) (upd y' xs vs) := by
  constructor
  · intro x v hk
    obtain ⟨hg, hnA, hy⟩ := h.1 x v hk
    refine ⟨hg, hnA, ?_⟩
    rw [upd_not_mem y xs vs x (fun hm => hnA (hA x hm))]; exact hy
  · intro x hx' hk
    by_cases hm : x ∈ xs
    · exact upd_mem_eq y' y xs vs x hl hm
    · rw [upd_not_mem y xs vs x hm, upd_not_mem y' xs vs x hm]
      exact h.2 x hx' hk

/-- F2: `let x := c` dropped, x recorded as constant. -/
theorem inv_set {A Γ : List Name} {K : Consts} {y y' : Name → Word} {x : Name} {c : Word}
    (h : Inv A Γ K y y') (hx : x ∉ Γ) (hA : x ∉ A) :
    Inv A (Γ ++ [x]) (K.set x c) (upd y [x] [c]) y' := by
  constructor
  · intro z v hk
    simp only [Consts.set] at hk
    by_cases hz : z = x
    · subst hz; simp at hk; subst hk
      exact ⟨by simp, hA, by simp [upd]⟩
    · rw [if_neg hz] at hk
      obtain ⟨hg, hnA, hy⟩ := h.1 z v hk
      exact ⟨List.mem_append_left _ hg, hnA, by simp [upd, hz, hy]⟩
  · intro z hz hk
    simp only [Consts.set] at hk
    by_cases hzx : z = x
    · subst hzx; simp at hk
    · rw [if_neg hzx] at hk
      have hg : z ∈ Γ := by
        rcases List.mem_append.1 hz with hg | hg
        · exact hg
        · simp at hg; exact absurd hg hzx
      rw [h.2 z hg hk]; simp [upd, hzx]

theorem match_mono {A Γ1 Γ Γ1' Γ' : List Name} {K1 K K1' K' : Consts} {o o' : OutY St H}
    (hab : ∀ y y', Inv A Γ1 K1 y y' → Inv A Γ K y y')
    (hn : ∀ y y', Inv A Γ1' K1' y y' → Inv A Γ' K' y y')
    (m : Match A Γ1 K1 Γ1' K1' o o') : Match A Γ K Γ' K' o o' := by
  cases o <;> cases o' <;> simp only [Match] at m ⊢
  all_goals first
    | exact ⟨m.1, hn _ _ m.2⟩
    | exact ⟨m.1, hab _ _ m.2⟩
    | exact m

/-! ### Scope bookkeeping -/

theorem foldS_frame (A : List Name) (K : Consts) (s : Stmt) (x : Name) (hx : x ∉ declS s) :
    (foldS A K s).1 x = K x := by
  cases s with
  | letv xs e =>
    simp only [foldS]
    split
    · rename_i z c _ _
      split
      · rfl
      · simp only [declS, List.mem_singleton] at hx
        simp [Consts.set, hx]
    · rfl
  | if_ c b => simp only [foldS]; split <;> (try split) <;> rfl
  | switch e cs d => simp only [foldS]; split <;> (try split) <;> rfl
  | _ => rfl

theorem foldL_frame (A : List Name) : ∀ (K : Consts) (ss : List Stmt) (x : Name), x ∉ declL ss →
    (foldL A K ss).1 x = K x
  | K, [], x, _ => rfl
  | K, s :: ss, x, hx => by
    simp only [declL, List.mem_append, not_or] at hx
    simp only [foldL]
    rw [foldL_frame A _ ss x hx.2, foldS_frame A K s x hx.1]

theorem scS_decl {Γ : List Name} {s : Stmt} (h : ScS Γ s) : ∀ x ∈ declS s, x ∉ Γ := by
  cases s with
  | letv xs e => exact h.1
  | _ => intro x hx; simp [declS] at hx

theorem scL_decl : ∀ {Γ : List Name} {ss : List Stmt}, ScL Γ ss → ∀ x ∈ declL ss, x ∉ Γ
  | _, [], _, x, hx => by simp [declL] at hx
  | Γ, s :: ss, h, x, hx => by
    simp only [ScL] at h
    simp only [declL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact scS_decl h.1 x hx
    · exact fun hg => scL_decl h.2 x hx (List.mem_append_left _ hg)

def AsgOK (A : List Name) (s : Stmt) : Prop := ∀ x ∈ asgS s, x ∈ A

/-- `Folder::block` with its scope: the folded statements of a block. -/
def foldT (A : List Name) (K : Consts) : Stmt → Consts × List Stmt
  | .block ss => foldL A K ss
  | .letv xs e => foldS A K (.letv xs e)
  | .assign xs e => foldS A K (.assign xs e)
  | .expr e => foldS A K (.expr e)
  | .if_ c b => foldS A K (.if_ c b)
  | .switch e cs d => foldS A K (.switch e cs d)
  | .for_ i c p b => foldS A K (.for_ i c p b)
  | .loop_ c p b => foldS A K (.loop_ c p b)
  | .brk => foldS A K .brk
  | .cont => foldS A K .cont
  | .leave => foldS A K .leave

def declT : Stmt → List Name
  | .block ss => declL ss
  | .letv xs _ => xs
  | .assign .. | .expr _ | .if_ .. | .switch .. | .for_ .. | .loop_ .. | .brk | .cont | .leave => []

theorem foldS_let (A : List Name) (K : Consts) (xs : List Name) (e : Option Expr) :
    foldS A K (.letv xs e) = (K, [.letv xs (e.map (foldE K))]) ∨
    ∃ x c, xs = [x] ∧ e.map (foldE K) = some (.lit c) ∧ x ∉ A ∧ foldS A K (.letv xs e) = (K.set x c, []) := by
  simp only [foldS]
  split
  · rename_i x c he
    split
    · left; rw [he]
    · right; exact ⟨x, c, rfl, he, by assumption, rfl⟩
  · left; rfl

theorem foldS_if (A : List Name) (K : Consts) (c : Expr) (b : List Stmt) :
    (∃ v, condE K c = .lit v ∧
      foldS A K (.if_ c b) = if v = 0 then (K, []) else (K, [.block (foldL A K b).2])) ∨
    ((∀ v, condE K c ≠ .lit v) ∧ foldS A K (.if_ c b) = (K, [.if_ (condE K c) (foldL A K b).2])) := by
  cases h : condE K c with
  | lit v => left; exact ⟨v, rfl, by simp only [foldS, h]⟩
  | var x => right; exact ⟨fun v => by simp, by simp only [foldS, h]⟩
  | call f a => right; exact ⟨fun v => by simp, by simp only [foldS, h]⟩

theorem foldS_switch (A : List Name) (K : Consts) (e : Expr) (cs : List (Word × List Stmt))
    (d : Option (List Stmt)) :
    (∃ v, foldE K e = .lit v ∧
      foldS A K (.switch e cs d) =
        match select v (foldCases A K cs) (foldOpt A K d) with
        | some b => (K, [.block b])
        | none => (K, [])) ∨
    ((∀ v, foldE K e ≠ .lit v) ∧
      foldS A K (.switch e cs d) = (K, [.switch (foldE K e) (foldCases A K cs) (foldOpt A K d)])) := by
  cases h : foldE K e with
  | lit v => left; exact ⟨v, rfl, by simp only [foldS, h]⟩
  | var x => right; exact ⟨fun v => by simp, by simp only [foldS, h]⟩
  | call f a => right; exact ⟨fun v => by simp, by simp only [foldS, h]⟩

theorem select_fold (A : List Name) (K : Consts) (v : Word) (d : Option (List Stmt)) :
    ∀ cs : List (Word × List Stmt),
      select v (foldCases A K cs) (foldOpt A K d) = (select v cs d).map fun b => (foldL A K b).2
  | [] => by cases d <;> rfl
  | (u, b) :: cs => by
    simp only [foldCases, select]
    split
    · rfl
    · exact select_fold A K v d cs

theorem asg_select {v : Word} {d : Option (List Stmt)} {b : List Stmt} :
    ∀ {cs : List (Word × List Stmt)}, select v cs d = some b → ∀ x ∈ asgL b, x ∈ asgCases cs ++ asgOpt d
  | [], h, x, hx => by
    simp only [select] at h; subst h; simp [asgCases, asgOpt, hx]
  | (u, b') :: cs, h, x, hx => by
    simp only [select] at h
    split at h
    · cases h; simp [asgCases, hx]
    · have := asg_select h x hx
      simp only [asgCases, List.mem_append] at this ⊢
      rcases this with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1

/-- Weakening an invariant at the end of a block back to its start. -/
theorem wk_block {A Γ : List Name} {K : Consts} {ss : List Stmt}
    (hdom : ∀ x v, K x = some v → x ∈ Γ) (hsc : ScL Γ ss) :
    ∀ y y', Inv A (Γ ++ declL ss) (foldL A K ss).1 y y' → Inv A Γ K y y' :=
  fun _ _ h => inv_weaken hdom (foldL_frame A K ss) (scL_decl hsc) h

/-- From the folded block of `s` to the statements `Folder::stmt` emits. -/
theorem toS {O : Oracle St H} {A Γ : List Name} {K : Consts} {s : Stmt} {y' : Name → Word} {st : St}
    {o : OutY St H} (hsc : ScS Γ s) (hdom : ∀ x v, K x = some v → x ∈ Γ)
    (h : ∃ o', ExecY O y' st (.block (foldT A K s).2) o' ∧ Match A Γ K (Γ ++ declT s) (foldT A K s).1 o o') :
    ∃ o', ExecY O y' st (.block (foldS A K s).2) o' ∧ Match A Γ K (Γ ++ declS s) (foldS A K s).1 o o' := by
  cases s with
  | block ss =>
    obtain ⟨o', e, m⟩ := h
    refine ⟨o', ?_, ?_⟩
    · simp only [foldS]; simp only [foldT] at e; exact blkY_single e
    · simp only [foldS, declS, List.append_nil]
      simp only [foldT, declT] at m
      exact match_mono (fun _ _ h => h) (wk_block hdom hsc) m
  | letv xs e => simpa only [foldT, declT, declS] using h
  | _ => simpa only [foldT, declT, declS] using h

theorem next_match {A Γ Γ' : List Name} {K K' : Consts} {ob ob' : OutY St H} {y2 : Name → Word} {st2 : St}
    (hw : ∀ y y', Inv A Γ' K' y y' → Inv A Γ K y y') (m : Match A Γ K Γ' K' ob ob') (hn : ob.next y2 st2) :
    ∃ y2', ob'.next y2' st2 ∧ Inv A Γ K y2 y2' := by
  cases ob <;> cases ob' <;> simp only [Match, OutY.next] at m hn ⊢
  · obtain ⟨rfl, rfl⟩ := hn; obtain ⟨rfl, hI⟩ := m; exact ⟨_, ⟨rfl, rfl⟩, hw _ _ hI⟩
  · obtain ⟨rfl, rfl⟩ := hn; obtain ⟨rfl, hI⟩ := m; exact ⟨_, ⟨rfl, rfl⟩, hI⟩
  all_goals first | exact hn.elim | exact m.elim

/-! ## Statements: the simulation -/

theorem scl_select {Γ : List Name} {v : Word} {d : Option (List Stmt)} {b : List Stmt} :
    ∀ {cs : List (Word × List Stmt)}, ScCases Γ cs → ScOpt Γ d → select v cs d = some b → ScL Γ b
  | [], _, hd, h => by
    simp only [select] at h; subst h; exact hd
  | (u, b') :: cs, hc, hd, h => by
    simp only [ScCases] at hc
    simp only [select] at h
    split at h
    · cases h; exact hc.1
    · exact scl_select hc.2 hd h

section
variable {O1 O2 : Oracle St H} {A : List Name}

theorem asg_sub {A : List Name} {s : Stmt} (ha : AsgOK A s) {l : List Name} (hl : ∀ x ∈ l, x ∈ asgS s) :
    ∀ x ∈ l, x ∈ A := fun x hx => ha x (hl x hx)

/-- **Folding a statement.** Every execution of `s` under `O1` is matched by
an execution of the statements `Folder` emits for it under `O2`, from an
environment in the invariant, with a corresponding outcome. -/
theorem fold_stmt (hP : FoldPure O1) (hS : Sub O1 O2) {y : Name → Word} {st : St} {s : Stmt}
    {o : OutY St H} (h : ExecY O1 y st s o) :
    ∀ Γ K y', ScS Γ s → AsgOK A s → Inv A Γ K y y' →
      ∃ o', ExecY O2 y' st (.block (foldT A K s).2) o' ∧
        Match A Γ K (Γ ++ declT s) (foldT A K s).1 o o' := by
  induction h with
  | blockNil =>
    intro Γ K y' _ _ hI
    refine ⟨_, .blockNil, ?_⟩
    simp only [foldT, foldL, declT, declL, List.append_nil, Match]
    exact ⟨by trivial, hI⟩
  | @blockCons y st y1 st1 s ss o _ _ ih1 ih2 =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS, ScL] at hsc
    have ha1 : AsgOK A s := asg_sub ha (by intro x hx; simp [asgS, asgL, hx])
    have ha2 : AsgOK A (.block ss) := asg_sub ha (by intro x hx; simp only [asgS] at hx; simp [asgS, asgL, hx])
    obtain ⟨o1', e1, m1⟩ := toS hsc.1 hdom (ih1 Γ K y' hsc.1 ha1 hI)
    cases o1' with
    | normal y1' st1' =>
      simp only [Match] at m1
      obtain ⟨rfl, hI1⟩ := m1
      obtain ⟨o', e2, m2⟩ := ih2 (Γ ++ declS s) (foldS A K s).1 y1' hsc.2 ha2 hI1
      refine ⟨o', ?_, ?_⟩
      · simp only [foldT, foldL] at e2 ⊢
        exact blkY_app e1 e2
      · simp only [foldT, declT, declL, List.append_assoc] at m2 ⊢
        exact match_mono (fun _ _ h => inv_weaken hdom (foldS_frame A K s) (scS_decl hsc.1) h)
          (fun _ _ h => h) m2
    | _ => simp only [Match] at m1
  | @blockAbrupt y st s ss o _ hab ih =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS, ScL] at hsc
    have ha1 : AsgOK A s := asg_sub ha (by intro x hx; simp [asgS, asgL, hx])
    obtain ⟨o', e1, m1⟩ := toS hsc.1 hdom (ih Γ K y' hsc.1 ha1 hI)
    have hab' : o'.abrupt := by
      cases o <;> cases o' <;> simp only [Match, OutY.abrupt] at m1 hab ⊢
    refine ⟨o', ?_, ?_⟩
    · simp only [foldT, foldL]
      exact blkY_app_abrupt e1 hab'
    · cases o <;> cases o' <;> simp only [Match, OutY.abrupt] at m1 hab ⊢ <;> exact m1
  | @letSome y st st1 xs e vs he hl =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.2
    rcases foldS_let A K xs (some e) with hf | ⟨x, c, rfl, hc, hA, hf⟩
    · constructor; constructor
      · simp only [foldT]; rw [hf]; dsimp only [Option.map]
        exact blkY_single (.letSome he' hl)
      · simp only [foldT, declT]; rw [hf]; dsimp only [Match]
        exact ⟨by trivial, inv_let hI hsc.1 hl⟩
    · simp only [Option.map] at hc
      injection hc with hc
      rw [hc] at he'
      have := ev_lit_inv he'
      injection this with e1 e2; subst e1 e2
      constructor; constructor
      · simp only [foldT]; rw [hf]; exact .blockNil
      · simp only [foldT, declT]; rw [hf]; dsimp only [Match]
        exact ⟨by trivial, inv_set hI (hsc.1 x (by simp)) hA⟩
  | @letNone y st xs =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    rcases foldS_let A K xs none with hf | ⟨x, c, rfl, hc, hA, hf⟩
    · constructor; constructor
      · simp only [foldT]; rw [hf]; dsimp only [Option.map]
        exact blkY_single .letNone
      · simp only [foldT, declT]; rw [hf]; dsimp only [Match]
        exact ⟨by trivial, inv_let hI hsc.1 (by simp)⟩
    · simp at hc
  | @letHalt y st st1 xs e hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.2
    rcases foldS_let A K xs (some e) with hf | ⟨x, c, rfl, hc, hA, hf⟩
    · constructor; constructor
      · simp only [foldT]; rw [hf]; dsimp only [Option.map]
        exact blkY_single (.letHalt he')
      · simp only [foldT, declT]; rw [hf]
        dsimp only [Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
    · simp only [Option.map] at hc
      injection hc with hc
      rw [hc] at he'
      have := ev_lit_inv he'
      cases this
  | @assign y st st1 xs e vs he hl =>
    intro Γ K y' hsc ha hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.2
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.assign he' hl)
    · simp only [foldT, foldS, declT, List.append_nil, Match]
      exact ⟨by trivial, inv_assign hI (fun x hx => ha x (by simpa [asgS] using hx)) hl⟩
  | @assignHalt y st st1 xs e hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.2
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.assignHalt he')
    · simp only [foldT, foldS, Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
  | @expr y st st1 e he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.expr he')
    · simp only [foldT, foldS, declT, List.append_nil, Match]; exact ⟨by trivial, hI⟩
  | @exprHalt y st st1 e hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.exprHalt he')
    · simp only [foldT, foldS, Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
  | @ifFalse y st st1 c b he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' = 0 := hv'.2 rfl
    subst hv0
    rcases foldS_if A K c b with ⟨v, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at ec
      have := ev_lit_inv ec
      injection this with e1 e2; injection e2 with e3; subst e1 e3
      constructor; constructor
      · simp only [foldT]; rw [hf]; simp only [if_pos]; exact .blockNil
      · simp only [foldT, declT, List.append_nil]; rw [hf]; simp only [if_pos, Match]; exact ⟨by trivial, hI⟩
    · constructor; constructor
      · simp only [foldT]; rw [hf]; exact blkY_single (.ifFalse ec)
      · simp only [foldT, declT, List.append_nil]; rw [hf]; simp only [Match]; exact ⟨by trivial, hI⟩
  | @ifTrue y st st1 c b v o he hv _ ih =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' ≠ 0 := fun h0 => hv (hv'.1 h0)
    obtain ⟨o', eb, mb⟩ := ih Γ K y' hsc.2 (fun x hx => ha x (by simpa [asgS] using hx)) hI
    simp only [foldT, declT] at eb mb
    have mb' := match_mono (fun _ _ h => h) (wk_block hdom hsc.2) mb
    rcases foldS_if A K c b with ⟨u, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at ec
      have := ev_lit_inv ec
      injection this with e1 e2; injection e2 with e3; subst e1 e3
      refine ⟨o', ?_, ?_⟩
      · simp only [foldT]; rw [hf]; simp only [if_neg hv0]; exact blkY_single eb
      · simp only [foldT, declT, List.append_nil]; rw [hf]; simp only [if_neg hv0]
        simpa using mb'
    · refine ⟨o', ?_, ?_⟩
      · simp only [foldT]; rw [hf]; exact blkY_single (.ifTrue ec hv0 eb)
      · simp only [foldT, declT, List.append_nil]; rw [hf]
        simpa using mb'
  | @ifHalt y st st1 c b hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    have := zeq_halt hz
    subst this
    rcases foldS_if A K c b with ⟨u, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at ec
      have := ev_lit_inv ec
      cases this
    · constructor; constructor
      · simp only [foldT]; rw [hf]; exact blkY_single (.ifHalt ec)
      · simp only [foldT]; rw [hf]; simp only [Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
  | @switchHit y st st1 e cs d v b o he hs _ ih =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.1
    have hsb : ScL Γ b := scl_select hsc.2.1 hsc.2.2 hs
    obtain ⟨o', eb, mb⟩ := ih Γ K y' hsb
      (fun x hx => ha x (by simp only [asgS] at hx ⊢; exact asg_select hs x hx)) hI
    simp only [foldT, declT] at eb mb
    have mb' := match_mono (fun _ _ h => h) (wk_block hdom hsb) mb
    have hsel : select v (foldCases A K cs) (foldOpt A K d) = some (foldL A K b).2 := by
      rw [select_fold, hs]; rfl
    rcases foldS_switch A K e cs d with ⟨u, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at he'
      have := ev_lit_inv he'
      injection this with e1 e2; injection e2 with e3; subst e1 e3
      refine ⟨o', ?_, ?_⟩
      · simp only [foldT]; rw [hf, hsel]; exact blkY_single eb
      · simp only [foldT, declT, List.append_nil]; rw [hf, hsel]
        simpa using mb'
    · refine ⟨o', ?_, ?_⟩
      · simp only [foldT]; rw [hf]; exact blkY_single (.switchHit he' hsel eb)
      · simp only [foldT, declT, List.append_nil]; rw [hf]
        simpa using mb'
  | @switchMiss y st st1 e cs d v he hs =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.1
    have hsel : select v (foldCases A K cs) (foldOpt A K d) = none := by
      rw [select_fold, hs]; rfl
    rcases foldS_switch A K e cs d with ⟨u, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at he'
      have := ev_lit_inv he'
      injection this with e1 e2; injection e2 with e3; subst e1 e3
      constructor; constructor
      · simp only [foldT]; rw [hf, hsel]; exact .blockNil
      · simp only [foldT, declT, List.append_nil]; rw [hf, hsel]; simp only [Match]; exact ⟨by trivial, hI⟩
    · constructor; constructor
      · simp only [foldT]; rw [hf]; exact blkY_single (.switchMiss he' hsel)
      · simp only [foldT, declT, List.append_nil]; rw [hf]; simp only [Match]; exact ⟨by trivial, hI⟩
  | @switchHalt y st st1 e cs d hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    have he' := ev_foldE (O2 := O2) hP hS hI he hsc.1
    rcases foldS_switch A K e cs d with ⟨u, hc, hf⟩ | ⟨hc, hf⟩
    · rw [hc] at he'
      have := ev_lit_inv he'
      cases this
    · constructor; constructor
      · simp only [foldT]; rw [hf]; exact blkY_single (.switchHalt he')
      · simp only [foldT]; rw [hf]; simp only [Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
  | brk =>
    intro Γ K y' _ _ hI
    exact ⟨_, by simp only [foldT, foldS]; exact blkY_single .brk, by simp only [foldT, foldS, Match]; exact ⟨by trivial, hI⟩⟩
  | cont =>
    intro Γ K y' _ _ hI
    exact ⟨_, by simp only [foldT, foldS]; exact blkY_single .cont, by simp only [foldT, foldS, Match]; exact ⟨by trivial, hI⟩⟩
  | leave =>
    intro Γ K y' _ _ hI
    exact ⟨_, by simp only [foldT, foldS]; exact blkY_single .leave, by simp only [foldT, foldS, Match]; exact ⟨by trivial, hI⟩⟩
  | @for_ y st y1 st1 i c p b o _ _ ihi ihl =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS] at hsc
    obtain ⟨oi', ei, mi⟩ := ihi Γ K y' hsc.1 (fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])) hI
    simp only [foldT, declT] at ei mi
    cases oi' with
    | normal y1' st1' =>
      simp only [Match] at mi
      obtain ⟨rfl, hI1⟩ := mi
      obtain ⟨o', el, ml⟩ := ihl (Γ ++ declL i) (foldL A K i).1 y1' ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2⟩
        (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI1
      refine ⟨o', ?_, ?_⟩
      · simp only [foldT, foldS] at el ⊢
        exact blkY_single (.for_ ei (unblk1 el))
      · simp only [foldT, foldS, declT, List.append_nil] at ml ⊢
        exact match_mono (wk_block hdom hsc.1) (wk_block hdom hsc.1) ml
    | _ => simp only [Match] at mi
  | @forExit y st i c p b o _ hx ih =>
    intro Γ K y' hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨oi', ei, mi⟩ := ih Γ K y' hsc.1 (fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])) hI
    simp only [foldT, declT] at ei mi
    have hx' : oi'.exit := by
      cases o <;> cases oi' <;> simp only [Match, OutY.exit] at mi hx ⊢
    refine ⟨oi', ?_, ?_⟩
    · simp only [foldT, foldS]; exact blkY_single (.forExit ei hx')
    · simp only [foldT, foldS, declT, List.append_nil]
      cases o <;> cases oi' <;> simp only [Match, OutY.exit] at mi hx ⊢ <;> exact mi
  | @loopDone y st st1 c p b he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' = 0 := hv'.2 rfl
    subst hv0
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.loopDone ec)
    · simp only [foldT, foldS, declT, List.append_nil, Match]; exact ⟨by trivial, hI⟩
  | @loopHalt y st st1 c p b hh he =>
    intro Γ K y' hsc _ hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    have := zeq_halt hz
    subst this
    constructor; constructor
    · simp only [foldT, foldS]; exact blkY_single (.loopHalt ec)
    · simp only [foldT, foldS, Match]; first | exact ⟨by trivial, by trivial⟩ | trivial
  | @loopNext y st st1 y2 st2 y3 st3 c p b v ob o he hv _ hn _ _ ihb ihp ihl =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    have hsc0 := hsc
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' ≠ 0 := fun h0 => hv (hv'.1 h0)
    obtain ⟨ob', eb, mb⟩ := ihb Γ K y' hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [foldT, declT] at eb mb
    obtain ⟨y2', hn', hI2⟩ := next_match (wk_block hdom hsc.2.2) mb hn
    obtain ⟨op', ep, mp⟩ := ihp Γ K y2' hsc.2.1
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI2
    simp only [foldT, declT] at ep mp
    cases op' with
    | normal y3' st3' =>
      simp only [Match] at mp
      obtain ⟨rfl, hI3⟩ := mp
      obtain ⟨o', el, ml⟩ := ihl Γ K y3' hsc0 ha (wk_block hdom hsc.2.1 _ _ hI3)
      refine ⟨o', ?_, ml⟩
      simp only [foldT, foldS] at el ⊢
      exact blkY_single (.loopNext ec hv0 eb hn' ep (unblk1 el))
    | _ => simp only [Match] at mp
  | @loopBreak y st st1 y2 st2 c p b v he hv _ ihb =>
    intro Γ K y' hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' ≠ 0 := fun h0 => hv (hv'.1 h0)
    obtain ⟨ob', eb, mb⟩ := ihb Γ K y' hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [foldT, declT] at eb mb
    cases ob' with
    | brk y2' st2' =>
      simp only [Match] at mb
      obtain ⟨rfl, hI2⟩ := mb
      constructor; constructor
      · simp only [foldT, foldS]; exact blkY_single (.loopBreak ec hv0 eb)
      · simp only [foldT, foldS, declT, List.append_nil, Match]; exact ⟨by trivial, hI2⟩
    | _ => simp only [Match] at mb
  | @loopBodyExit y st st1 c p b v o he hv _ hx ihb =>
    intro Γ K y' hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' ≠ 0 := fun h0 => hv (hv'.1 h0)
    obtain ⟨ob', eb, mb⟩ := ihb Γ K y' hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [foldT, declT] at eb mb
    have hx' : ob'.exit := by
      cases o <;> cases ob' <;> simp only [Match, OutY.exit] at mb hx ⊢
    refine ⟨ob', ?_, ?_⟩
    · simp only [foldT, foldS]; exact blkY_single (.loopBodyExit ec hv0 eb hx')
    · simp only [foldT, foldS, declT, List.append_nil]
      cases o <;> cases ob' <;> simp only [Match, OutY.exit] at mb hx ⊢ <;> exact mb
  | @loopPostExit y st st1 y2 st2 c p b v ob o he hv _ hn _ hx ihb ihp =>
    intro Γ K y' hsc ha hI
    have hdom : ∀ x v, K x = some v → x ∈ Γ := fun x v hk => (hI.1 x v hk).1
    simp only [ScS] at hsc
    obtain ⟨r', ec, hz⟩ := ev_cond (O2 := O2) hP hS hI c he hsc.1
    obtain ⟨v', rfl, hv'⟩ := zeq_val hz
    have hv0 : v' ≠ 0 := fun h0 => hv (hv'.1 h0)
    obtain ⟨ob', eb, mb⟩ := ihb Γ K y' hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [foldT, declT] at eb mb
    obtain ⟨y2', hn', hI2⟩ := next_match (wk_block hdom hsc.2.2) mb hn
    obtain ⟨op', ep, mp⟩ := ihp Γ K y2' hsc.2.1
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI2
    simp only [foldT, declT] at ep mp
    have hx' : op'.exit := by
      cases o <;> cases op' <;> simp only [Match, OutY.exit] at mp hx ⊢
    refine ⟨op', ?_, ?_⟩
    · simp only [foldT, foldS]; exact blkY_single (.loopPostExit ec hv0 eb hn' ep hx')
    · simp only [foldT, foldS, declT, List.append_nil]
      cases o <;> cases op' <;> simp only [Match, OutY.exit] at mp hx ⊢ <;> exact mp

end

/-! ## Functions and programs -/

theorem inv_init (A Γ : List Name) (y : Name → Word) : Inv A Γ (fun _ => none) y y :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ => rfl⟩

theorem match_obs {A Γ Γ' : List Name} {K K' : Consts} {o o' : OutY St H}
    (m : Match A Γ K Γ' K' o o') : OutObs Eq o o' := by
  cases o <;> cases o' <;> simp only [Match, OutObs] at m ⊢
  all_goals first
    | exact m.1.symm
    | exact ⟨m.1.symm, m.2⟩
    | exact m

/-- Return variables are never constants, so they agree. -/
theorem rets_agree {A Γ D : List Name} {K : Consts} {y y' : Name → Word} {rets : List Name}
    (hr : ∀ x ∈ rets, x ∈ Γ) (hK : ∀ x ∈ rets, K x = none) (h : Inv A (Γ ++ D) K y y') :
    rets.map y' = rets.map y :=
  List.map_congr_left fun x hx => h.2 x (List.mem_append_left _ (hr x hx)) (hK x hx)

/-- **Folding a function.** A call of the folded function returns what the
original returns, or halts the same way. -/
theorem fold_call {O1 O2 : Oracle St H} (hP : FoldPure O1) (hS : Sub O1 O2) {fd : FunDef}
    (hsc : ScL (fd.params ++ fd.rets) fd.body) {vs : List Word} {st : St} {r : Res St H}
    (h : CallY O1 fd vs st r) : CallY O2 (foldFd fd) vs st r := by
  have hA : AsgOK (asgL fd.body) (.block fd.body) := fun x hx => by simpa [asgS] using hx
  have hr : ∀ x ∈ fd.rets, x ∈ fd.params ++ fd.rets := fun x hx => List.mem_append_right _ hx
  have hK : ∀ x ∈ fd.rets, (foldL (asgL fd.body) (fun _ => none) fd.body).1 x = none := fun x hx => by
    rw [foldL_frame _ _ _ x (fun hd => scL_decl hsc x hd (hr x hx))]
  cases h with
  | done he =>
    obtain ⟨o', e, m⟩ := fold_stmt (O2 := O2) hP hS he (fd.params ++ fd.rets) (fun _ => none) _ hsc hA
      (inv_init _ _ _)
    cases o' with
    | normal y' st' =>
      simp only [Match, foldT, declT] at m e
      obtain ⟨rfl, hI⟩ := m
      rw [← rets_agree hr hK hI]
      exact .done e
    | _ => simp only [Match] at m
  | leave he =>
    obtain ⟨o', e, m⟩ := fold_stmt (O2 := O2) hP hS he (fd.params ++ fd.rets) (fun _ => none) _ hsc hA
      (inv_init _ _ _)
    cases o' with
    | leave y' st' =>
      simp only [Match, foldT] at m e
      obtain ⟨rfl, hI⟩ := m
      rw [← rets_agree (D := []) hr (fun _ _ => rfl) (by simpa using hI)]
      exact .leave e
    | _ => simp only [Match] at m
  | halt he =>
    obtain ⟨o', e, m⟩ := fold_stmt (O2 := O2) hP hS he (fd.params ++ fd.rets) (fun _ => none) _ hsc hA
      (inv_init _ _ _)
    cases o' with
    | halt st' h' =>
      simp only [Match, foldT] at m e
      obtain ⟨rfl, rfl⟩ := m
      exact .halt e
    | _ => simp only [Match] at m

theorem lookup_map_snd {β γ : Type} (g : β → γ) (f : Name) :
    ∀ l : List (Name × β), (l.map fun nf => (nf.1, g nf.2)).lookup f = (l.lookup f).map g
  | [] => rfl
  | (k, b) :: l => by
    simp only [List.map, List.lookup]
    split <;> simp [lookup_map_snd g f l]

theorem fs_foldProg (p : Program) (f : Name) : (foldProg p).fs f = (p.fs f).map foldFd :=
  lookup_map_snd foldFd f p.fns

/-- The program semantics inherits purity from the builtins when no user
function has a folded builtin's name (Yul reserves builtin names). -/
theorem foldPure_prog {B : Oracle St H} {fs : Name → Option FunDef} (hB : FoldPure B)
    (hn : ∀ f vs v, evalB f vs = some v → fs f = none) : ∀ n, FoldPure (ProgY B fs n)
  | 0 => fun f vs v hv st r h => hB f vs v hv st r h.2
  | n + 1 => fun f vs v hv st r h => by
    rcases h with ⟨_, hb⟩ | ⟨fd, hf, _⟩
    · exact hB f vs v hv st r hb
    · rw [hn f vs v hv] at hf; cases hf

/-- **Constant folding is correct.** For a well-scoped program none of whose
functions is named like a folded builtin, over builtins that are the pure
functions `evalB` on the folded names (`FoldPure`; on words these are the
Yellow Paper's, `eval_spec`), the folded program simulates the original:
same outcomes, same final states, at every call depth. -/
theorem fold_correct {B : Oracle St H} (hB : FoldPure B) {p : Program} (hsc : Scoped p)
    (hn : ∀ f vs v, evalB f vs = some v → p.fs f = none) : Simulates B Eq Eq p (foldProg p) := by
  have hsub : ∀ n, Sub (ProgY B p.fs n) (ProgY B (foldProg p).fs n) :=
    prog_sub_of (fun f h => by rw [fs_foldProg, h]; rfl)
      (fun n hs f fd vs st r hf hc =>
        ⟨foldFd fd, by rw [fs_foldProg, hf]; rfl, fold_call (foldPure_prog hB hn n) hs (hsc.2 f fd hf) hc⟩)
  intro n y st st' o hin he
  subst hin
  obtain ⟨o', e, m⟩ := fold_stmt (A := asgL p.code) (O2 := ProgY B (foldProg p).fs n)
    (foldPure_prog hB hn n) (hsub n) he [] (fun _ => none) y hsc.1
    (fun x hx => by simpa [asgS] using hx) (inv_init _ _ _)
  exact ⟨o', e, match_obs m⟩

end Hyperdrive.PipelineProof
