import Hyperdrive.Functions
import Hyperdrive.Pipeline.Fold

/-!
# Selector recognition (crates/hd-lower/src/split.rs `Defs`)

split.rs recognises solc's dispatcher switch by value: `Defs::is_selector`
accepts an expression that resolves, through variables of the top-level
code declared once and never assigned, constants folded by `fold::eval`,
and one-line functions `function f(p) -> r { r := e }`, to
`shr(224, calldataload(0))`, `div(calldataload(0), 2^224)` or either under
an `and` with a mask keeping the low 32 bits.

Transcribed here line by line: `collectS` / `collectL` (`collect_defs`),
`Defs.of`, `Defs.resolve`, `Defs.konst`, `Defs.word0`, `Defs.selectorAt`
(`selector_at`, depth bound 16 as in Rust), `subst`. split.rs keeps the
functions in the code; the Lean syntax hoists them, so `Defs.of` takes the
code (without functions) and the function definitions in the order
`collect_defs` meets them (a later one-line definition of a name replaces
an earlier one, as `HashMap::insert` does). Long string literals (never
values) do not occur in the Lean syntax.

Proved (`sel_correct`): whenever `isSelector` accepts a switch expression
that the execution of the top-level code reaches, it evaluates to
`shr(224, calldataload(0))`'s value. The proof goes through depth-free
inductive judgments the Rust functions imply (`RS` resolution, `KC` constant,
`WC` first calldata word, `SC` selector), a semantic lemma by induction on
the call depth and the evaluation (`ev_chk`: a value a check assigns to the
static form of an expression is the value it evaluates to), and an execution
invariant (`pres`): every substitutable variable in scope holds the value
its definition checks to. Hypotheses: the builtins `fold::eval` folds are
pure (`FoldPure`, as `fold_correct` assumes), `calldataload(0)` returns the
frame's first calldata word, no user function has a builtin's name, and the
top-level code is well scoped (`ScL`, as `fold_correct` assumes).
-/

namespace Hyperdrive.SplitProof

open Hyperdrive Hyperdrive.PipelineProof

/-! ## The transcription -/

/-- split.rs `Defs` (HashMaps as functions; `none` is no entry). -/
structure Defs where
  vars : Name → Option (Option Expr)
  fns : Name → Option (Name × Expr)

/-- split.rs `Decls`: per name (count, value, single). A name without an
entry reads as the entry `or_insert` creates, (0, None, true). -/
abbrev Decls := Name → Nat × Option Expr × Bool

/-- One `let`: for each declared v, `count += 1`, `value = value.clone()`,
`single &= vars.len() == 1`. -/
def letStep (single : Bool) (value : Option Expr) (d : Decls) (v : Name) : Decls :=
  fun z => if z = v then ((d v).1 + 1, value, (d v).2.2 && single) else d z

def declLet (xs : List Name) (value : Option Expr) (d : Decls) : Decls :=
  xs.foldl (letStep (xs.length == 1) value) d

/-- `x := x` (a single variable assigned its own value), which `collect_defs` ignores. -/
def selfAssign : List Name → Expr → Bool
  | [x], .var i => x == i
  | _, _ => false

/-- The state of `collect_defs`: `decl` and `assigned`. -/
abbrev CState := Decls × List Name

mutual
/-- `collect_defs`, one statement (function definitions are hoisted: `collectFns`). -/
def collectS : Stmt → CState → CState
  | .letv xs value, (d, a) => (declLet xs value d, a)
  | .assign xs e, (d, a) => if selfAssign xs e then (d, a) else (d, a ++ xs)
  | .block b, s => collectL b s
  | .if_ _ b, s => collectL b s
  | .switch _ cs dflt, s => collectO dflt (collectC cs s)
  | .for_ i _ p b, s => collectL b (collectL p (collectL i s))
  | .loop_ _ p b, s => collectL b (collectL p s)
  | .expr _, s => s
  | .brk, s => s
  | .cont, s => s
  | .leave, s => s
def collectL : List Stmt → CState → CState
  | [], s => s
  | x :: xs, s => collectL xs (collectS x s)
def collectC : List (Word × List Stmt) → CState → CState
  | [], s => s
  | (_, b) :: cs, s => collectC cs (collectL b s)
def collectO : Option (List Stmt) → CState → CState
  | none, s => s
  | some b, s => collectL b s
end

mutual
/-- `e` mentions no identifier but `p` (function names are not identifiers). -/
def onlyVar (p : Name) : Expr → Bool
  | .lit _ => true
  | .var x => x == p
  | .call _ args => onlyVars p args
def onlyVars (p : Name) : List Expr → Bool
  | [] => true
  | e :: es => onlyVar p e && onlyVars p es
end

/-- `collect_defs` on `function f(p) -> r { r := e }`: a single parameter,
a single return variable, a body that is one assignment of the return
variable, by an expression mentioning no identifier but the parameter. -/
def oneLine (fd : FunDef) : Option (Name × Expr) :=
  match fd.params, fd.rets, fd.body with
  | [p], [r], [.assign [x] e] => if x = r ∧ onlyVar p e = true then some (p, e) else none
  | _, _, _ => none

/-- `fns.insert(name, (p, e))` for each one-line function, in order. -/
def fnsStep (m : Name → Option (Name × Expr)) (nf : Name × FunDef) : Name → Option (Name × Expr) :=
  match oneLine nf.2 with
  | some pe => fun z => if z = nf.1 then some pe else m z
  | none => m

def collectFns (fdefs : List (Name × FunDef)) : Name → Option (Name × Expr) :=
  fdefs.foldl fnsStep (fun _ => none)

/-- `Defs::of`: variables declared once by a single-variable `let` and never
assigned, and the one-line functions. -/
def varsOf (s : CState) (x : Name) : Option (Option Expr) :=
  if (s.1 x).1 = 1 ∧ (s.1 x).2.2 = true ∧ x ∉ s.2 then some (s.1 x).2.1 else none

def Defs.of (code : List Stmt) (fdefs : List (Name × FunDef)) : Defs :=
  { vars := varsOf (collectL code (fun _ => (0, none, true), [])), fns := collectFns fdefs }

mutual
/-- `subst(e, p, v)`: `e` with the identifier `p` replaced by `v`. -/
def subst (p : Name) (v : Expr) : Expr → Expr
  | .lit u => .lit u
  | .var x => if x = p then v else .var x
  | .call f args => .call f (substs p v args)
def substs (p : Name) (v : Expr) : List Expr → List Expr
  | [] => []
  | e :: es => subst p v e :: substs p v es
end

/-- `Defs::resolve`. -/
def Defs.resolve (D : Defs) (e : Expr) (depth : Nat) : Option Expr :=
  if _h : depth > 16 then none
  else
    match e with
    | .var x =>
      match D.vars x with
      | none => none
      | some (some v) => D.resolve v (depth + 1)
      | some none => some (.lit 0)
    | .call f [a] =>
      match D.fns f with
      | some (p, body) =>
        match D.resolve a (depth + 1) with
        | none => none
        | some arg => D.resolve (subst p arg body) (depth + 1)
      | none => some e
    | _ => some e
termination_by 17 - depth

/-- `Defs::konst`. -/
def Defs.konst (D : Defs) (e : Expr) (depth : Nat) : Option Word :=
  if _h : depth > 16 then none
  else
    match D.resolve e depth with
    | some (.lit l) => some l
    | some (.call name args) =>
      match args.mapM (fun a => D.konst a (depth + 1)) with
      | some a => evalB name a
      | none => none
    | _ => none
termination_by 17 - depth

/-- `Defs::word0`. -/
def Defs.word0 (D : Defs) (e : Expr) (depth : Nat) : Bool :=
  match D.resolve e depth with
  | some (.call "calldataload" [a]) => D.konst a (depth + 1) == some 0
  | _ => false

def low32 : Word := 0xffffffff

/-- `Defs::selector_at`. -/
def Defs.selectorAt (D : Defs) (e : Expr) (depth : Nat) : Bool :=
  if _h : depth > 16 then false
  else
    match D.resolve e depth with
    | some (.call name [a0, a1]) =>
      let mask := fun a => match D.konst a (depth + 1) with
        | some m => m &&& low32 == low32
        | none => false
      match name with
      | "shr" => D.konst a0 (depth + 1) == some 224 && D.word0 a1 (depth + 1)
      | "div" => D.konst a1 (depth + 1) == some (2 ^ 224) && D.word0 a0 (depth + 1)
      | "and" => (mask a1 && D.selectorAt a0 (depth + 1)) || (mask a0 && D.selectorAt a1 (depth + 1))
      | _ => false
    | _ => false
termination_by 17 - depth

/-- `Defs::is_selector`. -/
def Defs.isSelector (D : Defs) (e : Expr) : Bool := D.selectorAt e 0

/-! ## Depth-free judgments

What the Rust functions establish, without the depth bound: `RS e e'`, `e`
resolves to `e'`; `KC e v`, `konst` gives `v`; `WC e`, `word0` holds; `SC e`,
`selector_at` holds. -/

/-- An expression `resolve` returns unchanged: a literal, or a call that is
not a one-argument call of a one-line function. -/
def Stop (D : Defs) : Expr → Prop
  | .lit _ => True
  | .var _ => False
  | .call f args => ¬ (args.length = 1 ∧ D.fns f ≠ none)

inductive RS (D : Defs) : Expr → Expr → Prop
  | var {x v e'} : D.vars x = some (some v) → RS D v e' → RS D (.var x) e'
  | varz {x} : D.vars x = some none → RS D (.var x) (.lit 0)
  | fn {f a p body a' e'} : D.fns f = some (p, body) → RS D a a' → RS D (subst p a' body) e' →
      RS D (.call f [a]) e'
  | stop {e} : Stop D e → RS D e e

mutual
inductive KC (D : Defs) : Expr → Word → Prop
  | lit {e v} : RS D e (.lit v) → KC D e v
  | call {e f args vs v} : RS D e (.call f args) → KCs D args vs → evalB f vs = some v → KC D e v
inductive KCs (D : Defs) : List Expr → List Word → Prop
  | nil : KCs D [] []
  | cons {a as v vs} : KC D a v → KCs D as vs → KCs D (a :: as) (v :: vs)
end

inductive WC (D : Defs) : Expr → Prop
  | mk {e a} : RS D e (.call "calldataload" [a]) → KC D a 0 → WC D e

inductive SC (D : Defs) : Expr → Prop
  | shr {e a b} : RS D e (.call "shr" [a, b]) → KC D a 224 → WC D b → SC D e
  | div {e a b} : RS D e (.call "div" [a, b]) → KC D b (2 ^ 224) → WC D a → SC D e
  | andR {e a b m} : RS D e (.call "and" [a, b]) → KC D b m → m &&& low32 = low32 → SC D a → SC D e
  | andL {e a b m} : RS D e (.call "and" [a, b]) → KC D a m → m &&& low32 = low32 → SC D b → SC D e

/-- A check, and the value it assigns (`w0`: the first calldata word). -/
inductive Q
  | k (v : Word)
  | w
  | s

def Chk (D : Defs) : Q → Expr → Prop
  | .k v, e => KC D e v
  | .w, e => WC D e
  | .s, e => SC D e

def Q.val (w0 : Word) : Q → Word
  | .k v => v
  | .w => w0
  | .s => w0 / 2 ^ 224

/-- A check on an expression `resolve` returns unchanged, unfolded once. -/
def ChkR (D : Defs) : Q → Expr → Prop
  | .k v, e => e = .lit v ∨ ∃ f args vs, e = .call f args ∧ KCs D args vs ∧ evalB f vs = some v
  | .w, e => ∃ a, e = .call "calldataload" [a] ∧ KC D a 0
  | .s, e =>
    (∃ a b, e = .call "shr" [a, b] ∧ KC D a 224 ∧ WC D b) ∨
    (∃ a b, e = .call "div" [a, b] ∧ KC D b (2 ^ 224) ∧ WC D a) ∨
    (∃ a b m, e = .call "and" [a, b] ∧ KC D b m ∧ m &&& low32 = low32 ∧ SC D a) ∨
    (∃ a b m, e = .call "and" [a, b] ∧ KC D a m ∧ m &&& low32 = low32 ∧ SC D b)

section judg
variable {D : Defs}

theorem rs_stop {e e' : Expr} (h : RS D e e') : Stop D e' := by
  induction h with
  | var _ _ ih => exact ih
  | varz _ => trivial
  | fn _ _ _ _ ih => exact ih
  | stop hs => exact hs

theorem stop_rs {e e' : Expr} (hs : Stop D e) (h : RS D e e') : e' = e := by
  cases h with
  | var _ _ => exact hs.elim
  | varz _ => exact hs.elim
  | fn hf _ _ => exact absurd ⟨rfl, by simp [hf]⟩ hs
  | stop _ => rfl

/-- A check depends only on what the expression resolves to. -/
theorem chk_res {q : Q} {e : Expr} (h : Chk D q e) : ∃ e', RS D e e' ∧ ∀ x, RS D x e' → Chk D q x := by
  cases q <;> simp only [Chk] at h ⊢
  · cases h with
    | lit hr => exact ⟨_, hr, fun x hx => KC.lit hx⟩
    | call hr hs hv => exact ⟨_, hr, fun x hx => KC.call hx hs hv⟩
  · cases h with
    | mk hr hk => exact ⟨_, hr, fun x hx => WC.mk hx hk⟩
  · cases h with
    | shr hr h1 h2 => exact ⟨_, hr, fun x hx => SC.shr hx h1 h2⟩
    | div hr h1 h2 => exact ⟨_, hr, fun x hx => SC.div hx h1 h2⟩
    | andR hr h1 h2 h3 => exact ⟨_, hr, fun x hx => SC.andR hx h1 h2 h3⟩
    | andL hr h1 h2 h3 => exact ⟨_, hr, fun x hx => SC.andL hx h1 h2 h3⟩

/-- A check on what `x` resolves to is a check on `x`. -/
theorem chk_rs {q : Q} {x y : Expr} (hxy : RS D x y) (h : Chk D q y) : Chk D q x := by
  obtain ⟨e', hy, hall⟩ := chk_res h
  have := stop_rs (rs_stop hxy) hy
  subst this
  exact hall x hxy

theorem chk_var {q : Q} {x : Name} {v : Expr} (hv : D.vars x = some (some v)) (h : Chk D q (.var x)) :
    Chk D q v := by
  obtain ⟨e', hr, hall⟩ := chk_res h
  cases hr with
  | var hv' hr' => rw [hv] at hv'; cases hv'; exact hall _ hr'
  | varz hz => rw [hv] at hz; cases hz
  | stop hs => exact hs.elim

theorem chk_none {q : Q} {x : Name} (hv : D.vars x = none) (h : Chk D q (.var x)) : False := by
  obtain ⟨e', hr, _⟩ := chk_res h
  cases hr with
  | var hv' _ => rw [hv] at hv'; cases hv'
  | varz hz => rw [hv] at hz; cases hz
  | stop hs => exact hs.elim

theorem chk_lit {q : Q} {u w0 : Word} (h : Chk D q (.lit u)) : q.val w0 = u := by
  cases q <;> simp only [Chk] at h
  · cases h with
    | lit hr => cases stop_rs (show Stop D (.lit u) from trivial) hr; rfl
    | call hr => cases stop_rs (show Stop D (.lit u) from trivial) hr
  · cases h with
    | mk hr => cases stop_rs (show Stop D (.lit u) from trivial) hr
  · cases h with
    | shr hr => cases stop_rs (show Stop D (.lit u) from trivial) hr
    | div hr => cases stop_rs (show Stop D (.lit u) from trivial) hr
    | andR hr => cases stop_rs (show Stop D (.lit u) from trivial) hr
    | andL hr => cases stop_rs (show Stop D (.lit u) from trivial) hr

theorem chk_varz {q : Q} {x : Name} {w0 : Word} (hv : D.vars x = some none) (h : Chk D q (.var x)) :
    q.val w0 = 0 := by
  obtain ⟨e', hr, hall⟩ := chk_res h
  cases hr with
  | var hv' _ => rw [hv] at hv'; cases hv'
  | varz _ => exact chk_lit (hall _ (RS.stop trivial))
  | stop hs => exact hs.elim

theorem chk_fn {q : Q} {f p : Name} {body a : Expr} (hf : D.fns f = some (p, body)) (h : Chk D q (.call f [a])) :
    ∃ a', RS D a a' ∧ Chk D q (subst p a' body) := by
  obtain ⟨e', hr, hall⟩ := chk_res h
  cases hr with
  | fn hf' ha hb => rw [hf] at hf'; cases hf'; exact ⟨_, ha, hall _ hb⟩
  | stop hs => exact absurd ⟨rfl, by simp [hf]⟩ hs

theorem chk_stop {q : Q} {x : Expr} (hs : Stop D x) (h : Chk D q x) : ChkR D q x := by
  cases q <;> simp only [Chk, ChkR] at h ⊢
  · cases h with
    | lit hr => exact Or.inl (stop_rs hs hr).symm
    | call hr h1 h2 => exact Or.inr ⟨_, _, _, (stop_rs hs hr).symm, h1, h2⟩
  · cases h with
    | mk hr hk => exact ⟨_, (stop_rs hs hr).symm, hk⟩
  · cases h with
    | shr hr h1 h2 => exact Or.inl ⟨_, _, (stop_rs hs hr).symm, h1, h2⟩
    | div hr h1 h2 => exact Or.inr (Or.inl ⟨_, _, (stop_rs hs hr).symm, h1, h2⟩)
    | andR hr h1 h2 h3 => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, (stop_rs hs hr).symm, h1, h2, h3⟩))
    | andL hr h1 h2 h3 => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, (stop_rs hs hr).symm, h1, h2, h3⟩))

end judg

/-! ## Values

`substF σ b`: `b` with every identifier `z` replaced by `σ z`. A frame's
expression `b` stands for `substF σ b` in the static world: at the top
level σ is the identity, in a one-line function's frame it maps the
parameter to the resolved argument (Rust `subst`). -/

mutual
def substF (σ : Name → Expr) : Expr → Expr
  | .lit u => .lit u
  | .var x => σ x
  | .call f args => .call f (substFs σ args)
def substFs (σ : Name → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => substF σ e :: substFs σ es
end

mutual
theorem substF_id : ∀ e : Expr, substF Expr.var e = e
  | .lit _ => rfl
  | .var _ => rfl
  | .call f args => by simp only [substF, substFs_id args]
theorem substFs_id : ∀ es : List Expr, substFs Expr.var es = es
  | [] => rfl
  | e :: es => by simp only [substFs, substF_id e, substFs_id es]
end

mutual
theorem substF_single (p : Name) (a : Expr) :
    ∀ e : Expr, substF (fun z => if z = p then a else .var z) e = subst p a e
  | .lit _ => rfl
  | .var _ => rfl
  | .call f args => by simp only [substF, subst, substFs_single p a args]
theorem substFs_single (p : Name) (a : Expr) :
    ∀ es : List Expr, substFs (fun z => if z = p then a else .var z) es = substs p a es
  | [] => rfl
  | e :: es => by simp only [substFs, substs, substF_single p a e, substFs_single p a es]
end

theorem substFs_length (σ : Name → Expr) : ∀ es : List Expr, (substFs σ es).length = es.length
  | [] => rfl
  | _ :: es => by simp only [substFs, List.length_cons, substFs_length σ es]

/-- Each value is the one every check of the matching expression assigns. -/
def AllV (D : Defs) (w0 : Word) : List Expr → List Word → Prop
  | [], [] => True
  | e :: es, v :: vs => (∀ q, Chk D q e → v = q.val w0) ∧ AllV D w0 es vs
  | _, _ => False

section values
variable {D : Defs} {w0 : Word}

theorem allV_kcs : ∀ (es : List Expr) (vs ks : List Word), AllV D w0 es vs → KCs D es ks → vs = ks
  | [], [], _, _, h => by cases h; rfl
  | [], _ :: _, _, h, _ => by simp [AllV] at h
  | _ :: _, [], _, h, _ => by simp [AllV] at h
  | e :: es, v :: vs, _, h, hk => by
    obtain ⟨h1, h2⟩ := h
    cases hk with
    | cons hk1 hks =>
      have e1 : v = _ := h1 (.k _) hk1
      rw [e1, allV_kcs es vs _ h2 hks]; rfl

theorem allV_one {a : Expr} {vs : List Word} (h : AllV D w0 [a] vs) :
    ∃ v, vs = [v] ∧ ∀ q, Chk D q a → v = q.val w0 := by
  match vs, h with
  | [v], ⟨h1, _⟩ => exact ⟨v, rfl, h1⟩
  | [], h => simp [AllV] at h
  | _ :: _ :: _, ⟨_, h⟩ => simp [AllV] at h

theorem allV_two {a b : Expr} {vs : List Word} (h : AllV D w0 [a, b] vs) :
    ∃ v1 v2, vs = [v1, v2] ∧ (∀ q, Chk D q a → v1 = q.val w0) ∧ (∀ q, Chk D q b → v2 = q.val w0) := by
  match vs, h with
  | [v1, v2], ⟨h1, h2, _⟩ => exact ⟨v1, v2, rfl, h1, h2⟩
  | [], h => simp [AllV] at h
  | [_], ⟨_, h⟩ => simp [AllV] at h
  | _ :: _ :: _ :: _, ⟨_, _, h⟩ => simp [AllV] at h

end values

theorem land_low32 (x m : Nat) (hx : x < 2 ^ 32) (hm : m &&& low32 = low32) : x &&& m = x := by
  have hm' : m % 2 ^ 32 = 2 ^ 32 - 1 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]; exact hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 32
  · have : m.testBit i = true := by
      have e := Nat.testBit_mod_two_pow m 32 i
      rw [hm', Nat.testBit_two_pow_sub_one] at e
      simp [hi] at e; exact e
    simp [this]
  · have : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

variable {St H : Type}

/-- A builtin call in a program is the builtin's. -/
theorem progY_bi {B : Oracle St H} {fs : Name → Option FunDef} {f : Name} (hf : fs f = none) :
    ∀ {n vs st r}, ProgY B fs n f vs st r → B f vs st r
  | 0, _, _, _, h => h.2
  | _ + 1, _, _, _, h => by
    rcases h with h | ⟨fd, hfd, _⟩
    · exact h.2
    · rw [hf] at hfd; cases hfd

/-- The body `r := e` of a one-line function ends normally with `e`'s value, or halts. -/
theorem exec_assign1 {O : Oracle St H} {y : Name → Word} {st : St} {r : Name} {e : Expr} {o : OutY St H}
    (h : ExecY O y st (.block [.assign [r] e]) o) :
    (∃ st1 v, Ev O y st (.one e) (.val st1 [v]) ∧ o = .normal (upd y [r] [v]) st1) ∨
      (∃ st1 hh, o = .halt st1 hh) := by
  cases h with
  | blockCons h1 h2 =>
    cases h1 with
    | @assign _ _ _ _ _ vs he hl =>
      cases h2
      rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩
      · simp at hl
      · exact Or.inl ⟨_, v, he, rfl⟩
      · simp at hl
  | blockAbrupt h1 ha =>
    cases h1 with
    | assign => exact ha.elim
    | assignHalt => exact Or.inr ⟨_, _, rfl⟩

/-- `Ev` facts the checks need: a builtin `fold::eval` folds returns its
value (`FoldPure`), `calldataload(0)` returns `w0`, no user function is
named like these builtins, and every one-line function `Defs` holds is the
program's, with a body mentioning only its parameter. -/
structure Hyps (D : Defs) (B : Oracle St H) (fs : Name → Option FunDef) (w0 : Word) : Prop where
  word : w0 < 2 ^ 256
  pure : FoldPure B
  names : ∀ f vs v, evalB f vs = some v → fs f = none
  cdName : fs "calldataload" = none
  cd : ∀ st r, B "calldataload" [0] st r → r = .val st [w0]
  fns : ∀ f p body, D.fns f = some (p, body) →
    ∃ r, fs f = some ⟨[p], [r], [.assign [r] body]⟩ ∧ ScE [p] body

/-- In the frame's environment `y`, variable `z` holds the value every check
of its static form `ê` assigns. -/
def Stand (D : Defs) (w0 : Word) (y : Name → Word) (z : Name) (ê : Expr) : Prop :=
  ∀ q, Chk D q ê → y z = q.val w0

def Mot (D : Defs) (w0 : Word) (y : Name → Word) : Code → Res St H → Prop
  | .one b, .val _ vs => ∀ (Γ : List Name) (σ : Name → Expr), ScE Γ b → (∀ z ∈ Γ, Stand D w0 y z (σ z)) →
      ∀ q, Chk D q (substF σ b) → vs = [q.val w0]
  | .args es, .val _ vs => ∀ (Γ : List Name) (σ : Name → Expr), ScEs Γ es → (∀ z ∈ Γ, Stand D w0 y z (σ z)) →
      AllV D w0 (substFs σ es) vs
  | _, .halt _ _ => True

/-- Calls of one-line functions at depth `n` return what the checks of
the substituted body assign. -/
def CallOK (D : Defs) (B : Oracle St H) (fs : Name → Option FunDef) (w0 : Word) (n : Nat) : Prop :=
  ∀ f p body vb st st' vs, D.fns f = some (p, body) → ProgY B fs n f [vb] st (.val st' vs) →
    ∀ a', (∀ q, Chk D q a' → vb = q.val w0) → ∀ q, Chk D q (subst p a' body) → vs = [q.val w0]

section sem
variable {D : Defs} {B : Oracle St H} {fs : Name → Option FunDef} {w0 : Word}

theorem ev_chk (hy : Hyps D B fs w0) (n : Nat) (hc : CallOK D B fs w0 n) {y : Name → Word} :
    ∀ {st : St} {k : Code} {r : Res St H}, Ev (ProgY B fs n) y st k r → Mot D w0 y k r := by
  intro st k r h
  induction h with
  | lit =>
    simp only [Mot]
    intro Γ σ _ _ q hq
    simp only [substF] at hq
    rw [chk_lit hq]
  | var =>
    simp only [Mot]
    intro Γ σ hs hσ q hq
    simp only [substF] at hq
    rw [hσ _ hs q hq]
  | @call st st1 f args vs r _ ho ih =>
    cases r with
    | halt => simp only [Mot]
    | val st' vs' =>
      simp only [Mot] at ih ⊢
      intro Γ σ hs hσ q hq
      have hA := ih Γ σ hs hσ
      simp only [substF] at hq
      have hP := foldPure_prog hy.pure hy.names n
      by_cases hstop : Stop D (.call f (substFs σ args))
      · have hR := chk_stop hstop hq
        cases q with
        | k v =>
          simp only [ChkR] at hR
          rcases hR with hR | ⟨f', args', ks, hR, hks, hv⟩
          · cases hR
          · simp only [Expr.call.injEq] at hR
            obtain ⟨rfl, hR⟩ := hR
            rw [← hR] at hks
            rw [allV_kcs _ _ _ hA hks] at ho
            cases hP f ks v hv st1 _ ho
            rfl
        | w =>
          simp only [ChkR] at hR
          obtain ⟨a, hR, hk⟩ := hR
          simp only [Expr.call.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          rw [hR] at hA
          obtain ⟨v, rfl, hv⟩ := allV_one hA
          have e0 : v = 0 := hv (.k 0) hk
          subst e0
          cases hy.cd _ _ (progY_bi hy.cdName ho)
          rfl
        | s =>
          simp only [ChkR] at hR
          have small : w0 / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hy.word)
          rcases hR with ⟨a, b, hR, h1, h2⟩ | ⟨a, b, hR, h1, h2⟩ | ⟨a, b, m, hR, h1, h2, h3⟩ |
              ⟨a, b, m, hR, h1, h2, h3⟩ <;>
            simp only [Expr.call.injEq] at hR <;> obtain ⟨rfl, hR⟩ := hR <;> rw [hR] at hA <;>
            obtain ⟨v1, v2, rfl, hv1, hv2⟩ := allV_two hA
          · have e1 : v1 = 224 := hv1 (.k _) h1
            have e2 : v2 = w0 := hv2 .w h2
            rw [e1, e2] at ho
            cases hP "shr" [224, w0] (w0 >>> 224) (by simp [evalB, Op.ofName, Op.eval]) st1 _ ho
            simp [Q.val, Nat.shiftRight_eq_div_pow]
          · have e1 : v1 = w0 := hv1 .w h2
            have e2 : v2 = 2 ^ 224 := hv2 (.k _) h1
            rw [e1, e2] at ho
            cases hP "div" [w0, 2 ^ 224] (w0 / 2 ^ 224) (by simp [evalB, Op.ofName, Op.eval]) st1 _ ho
            simp [Q.val]
          · have e1 : v1 = w0 / 2 ^ 224 := hv1 .s h3
            have e2 : v2 = m := hv2 (.k _) h1
            rw [e1, e2] at ho
            cases hP "and" [w0 / 2 ^ 224, m] (w0 / 2 ^ 224 &&& m) (by simp [evalB, Op.ofName, Op.eval]) st1 _ ho
            simp only [Q.val, land_low32 _ _ small h2]
          · have e1 : v1 = m := hv1 (.k _) h1
            have e2 : v2 = w0 / 2 ^ 224 := hv2 .s h3
            rw [e1, e2] at ho
            cases hP "and" [m, w0 / 2 ^ 224] (m &&& w0 / 2 ^ 224) (by simp [evalB, Op.ofName, Op.eval]) st1 _ ho
            rw [Nat.and_comm, land_low32 _ _ small h2]; rfl
      · have hl : (substFs σ args).length = 1 ∧ D.fns f ≠ none := by simpa [Stop] using hstop
        obtain ⟨hl, hfn⟩ := hl
        rw [substFs_length] at hl
        match args, hl, hA, hq with
        | [b1], _, hA, hq =>
          simp only [substFs] at hA hq
          cases hfo : D.fns f with
          | none => exact absurd hfo hfn
          | some pb =>
            obtain ⟨p, body⟩ := pb
            obtain ⟨a', hra, hq'⟩ := chk_fn hfo hq
            obtain ⟨vb, rfl, hvb⟩ := allV_one hA
            exact hc f p body vb st1 st' vs' hfo ho a' (fun q' h' => hvb q' (chk_rs hra h')) q hq'
  | callHalt => simp only [Mot]
  | nil =>
    simp only [Mot]
    intro Γ σ _ _
    simp [substFs, AllV]
  | cons _ _ ih1 ih2 =>
    simp only [Mot] at ih1 ih2 ⊢
    intro Γ σ hs hσ
    simp only [ScEs] at hs
    simp only [substFs, AllV]
    exact ⟨fun q hq => by simpa using ih2 Γ σ hs.1 hσ q hq, ih1 Γ σ hs.2 hσ⟩
  | haltTail => simp only [Mot]
  | haltHead => simp only [Mot]

theorem callOK (hy : Hyps D B fs w0) : ∀ n, CallOK D B fs w0 n
  | 0 => by
    intro f p body vb st st' vs hf ho
    obtain ⟨r, hfs, _⟩ := hy.fns f p body hf
    have := ho.1
    rw [hfs] at this; cases this
  | n + 1 => by
    intro f p body vb st st' vs hf ho a' ha q hq
    obtain ⟨r, hfs, hsc⟩ := hy.fns f p body hf
    rcases ho with ⟨hn, _⟩ | ⟨fd, hfd, hcall⟩
    · rw [hfs] at hn; cases hn
    · rw [hfs] at hfd; cases hfd
      cases hcall with
      | done he =>
        rcases exec_assign1 he with ⟨st1, v, hev, heq⟩ | ⟨_, _, heq⟩
        · cases heq
          have hm := ev_chk hy n (callOK hy n) hev
          simp only [Mot] at hm
          have := hm [p] (fun z => if z = p then a' else .var z) hsc
            (by
              intro z hz
              simp only [List.mem_singleton] at hz
              subst hz
              intro q' hq'
              simp only at hq'
              simpa [frameY, upd] using ha q' hq')
            q (by rw [substF_single]; exact hq)
          simpa [upd] using this
        · cases heq
      | leave he => rcases exec_assign1 he with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq

/-- **The value of a checked expression.** In a frame where every variable
in scope holds what its definition checks to, an expression that a check
accepts evaluates to the check's value. -/
theorem chk_eval (hy : Hyps D B fs w0) {n : Nat} {y : Name → Word} {Γ : List Name} {e : Expr}
    (hsc : ScE Γ e) (hI : ∀ z ∈ Γ, Stand D w0 y z (.var z)) {q : Q} (hq : Chk D q e)
    {st st' : St} {vs : List Word} (h : Ev (ProgY B fs n) y st (.one e) (.val st' vs)) : vs = [q.val w0] := by
  have hm := ev_chk hy n (callOK hy n) h
  simp only [Mot] at hm
  exact hm Γ Expr.var hsc hI q (by rw [substF_id]; exact hq)

end sem

/-! ## The execution invariant

`OKS D s`: every `let` in `s` of a substitutable variable is its one
declaration (single variable, `D`'s value), every assignment of one is
`x := x`. `Inv Γ y`: every variable in scope holds what its definition
checks to. `pres`: executing a statement keeps `Inv` for the variables in
scope after it (Yul's blocks do not restore the environment, but a name
leaves scope only when its block ends, and no other statement writes it). -/

mutual
def OKS (D : Defs) : Stmt → Prop
  | .letv xs e => ∀ x ∈ xs, ∀ ov, D.vars x = some ov → xs = [x] ∧ e = ov
  | .assign xs e => ∀ x ∈ xs, D.vars x ≠ none → xs = [x] ∧ e = .var x
  | .block b => OKL D b
  | .if_ _ b => OKL D b
  | .switch _ cs d => OKC D cs ∧ OKO D d
  | .for_ i _ p b => OKL D i ∧ OKL D p ∧ OKL D b
  | .loop_ _ p b => OKL D p ∧ OKL D b
  | .expr _ => True
  | .brk => True
  | .cont => True
  | .leave => True
def OKL (D : Defs) : List Stmt → Prop
  | [] => True
  | s :: ss => OKS D s ∧ OKL D ss
def OKC (D : Defs) : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => OKL D b ∧ OKC D cs
def OKO (D : Defs) : Option (List Stmt) → Prop
  | none => True
  | some b => OKL D b
end

theorem okl_select {D : Defs} {v : Word} {d : Option (List Stmt)} {b : List Stmt} :
    ∀ {cs : List (Word × List Stmt)}, OKC D cs → OKO D d → select v cs d = some b → OKL D b
  | [], _, hd, h => by simp only [select] at h; subst h; exact hd
  | (u, b') :: cs, hc, hd, h => by
    simp only [OKC] at hc
    simp only [select] at h
    split at h
    · cases h; exact hc.1
    · exact okl_select hc.2 hd h

def Inv (D : Defs) (w0 : Word) (Γ : List Name) (y : Name → Word) : Prop :=
  ∀ z ∈ Γ, Stand D w0 y z (.var z)

/-- What a statement adds to the scope of what follows it (a block: for the
invariant, which outlives the block's scope). -/
def outD : Stmt → List Name
  | .block ss => declL ss
  | .letv xs _ => xs
  | _ => []

def Post (D : Defs) (w0 : Word) (Γ : List Name) (s : Stmt) : OutY St H → Prop
  | .normal y _ => Inv D w0 (Γ ++ outD s) y
  | .brk y _ => Inv D w0 Γ y
  | .cont y _ => Inv D w0 Γ y
  | .leave y _ => Inv D w0 Γ y
  | .halt _ _ => True

section pres
variable {D : Defs} {B : Oracle St H} {fs : Name → Option FunDef} {w0 : Word}

theorem inv_sub {Γ Γ' : List Name} {y : Name → Word} (h : Inv D w0 Γ y) (hs : ∀ z ∈ Γ', z ∈ Γ) :
    Inv D w0 Γ' y := fun z hz => h z (hs z hz)

theorem post_mono {Γ1 Γ2 : List Name} {s1 s2 : Stmt} {o : OutY St H} (h : Post D w0 Γ1 s1 o)
    (h1 : ∀ z ∈ Γ2, z ∈ Γ1) (h2 : ∀ z ∈ Γ2 ++ outD s2, z ∈ Γ1 ++ outD s1) : Post D w0 Γ2 s2 o := by
  cases o <;> simp only [Post] at h ⊢
  · exact inv_sub h h2
  all_goals first | exact inv_sub h h1 | trivial

theorem post_nil {Γ : List Name} {s1 s2 : Stmt} {o : OutY St H} (h : Post D w0 Γ s1 o) (h2 : outD s2 = []) :
    Post D w0 Γ s2 o :=
  post_mono h (fun _ hz => hz) (fun z hz => by
    rw [h2, List.append_nil] at hz; exact List.mem_append_left _ hz)

theorem declS_outD (s : Stmt) : ∀ z ∈ declS s, z ∈ outD s := by
  cases s <;> simp [declS, outD]

theorem next_inv {Γ : List Name} {b : List Stmt} {ob : OutY St H} {y2 : Name → Word} {st2 : St}
    (h : Post D w0 Γ (.block b) ob) (hn : ob.next y2 st2) : Inv D w0 Γ y2 := by
  cases ob with
  | normal y st =>
    obtain ⟨rfl, rfl⟩ := hn
    exact inv_sub h (fun z hz => List.mem_append_left _ hz)
  | cont y st =>
    obtain ⟨rfl, rfl⟩ := hn
    exact h
  | _ => exact hn.elim

theorem pres (hy : Hyps D B fs w0) {n : Nat} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY (ProgY B fs n) y st s o) : ∀ Γ, ScS Γ s → OKS D s → Inv D w0 Γ y → Post D w0 Γ s o := by
  induction h with
  | blockNil =>
    intro Γ _ _ hI
    simpa [Post, outD, declL] using hI
  | @blockCons y st y1 st1 s ss o _ _ ih1 ih2 =>
    intro Γ hsc hok hI
    simp only [ScS, ScL] at hsc
    simp only [OKS, OKL] at hok
    have i1 : Inv D w0 (Γ ++ declS s) y1 := inv_sub (ih1 Γ hsc.1 hok.1 hI) (fun z hz => by
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (declS_outD s z h))
    have p2 := ih2 (Γ ++ declS s) hsc.2 hok.2 i1
    exact post_mono p2 (fun z hz => List.mem_append_left _ hz)
      (fun z hz => by simpa [outD, declL, List.append_assoc] using hz)
  | blockAbrupt _ ha ih =>
    intro Γ hsc hok hI
    simp only [ScS, ScL] at hsc
    simp only [OKS, OKL] at hok
    have p := ih Γ hsc.1 hok.1 hI
    rename_i o _
    cases o <;> simp only [Post, OutY.abrupt] at p ha ⊢
    all_goals first | exact p | trivial
  | @letSome y st st1 xs e vs he _ =>
    intro Γ hsc hok hI
    simp only [ScS, ScO] at hsc
    simp only [OKS] at hok
    simp only [Post, outD]
    intro z hz q hq
    by_cases hx : z ∈ xs
    · cases hv : D.vars z with
      | none => exact (chk_none hv hq).elim
      | some ov =>
        obtain ⟨rfl, rfl⟩ := hok z hx ov hv
        have hq' := chk_var hv hq
        have := chk_eval hy hsc.2 hI hq' he
        subst this
        simp [upd]
    · rw [upd_not_mem _ _ _ _ hx]
      exact hI z ((List.mem_append.1 hz).resolve_right hx) q hq
  | @letNone y st xs =>
    intro Γ _ hok hI
    simp only [OKS] at hok
    simp only [Post, outD]
    intro z hz q hq
    by_cases hx : z ∈ xs
    · cases hv : D.vars z with
      | none => exact (chk_none hv hq).elim
      | some ov =>
        obtain ⟨rfl, rfl⟩ := hok z hx ov hv
        rw [chk_varz hv hq]
        simp [upd]
    · rw [upd_not_mem _ _ _ _ hx]
      exact hI z ((List.mem_append.1 hz).resolve_right hx) q hq
  | letHalt => intros; trivial
  | @assign y st st1 xs e vs he _ =>
    intro Γ _ hok hI
    simp only [OKS] at hok
    simp only [Post, outD, List.append_nil]
    intro z hz q hq
    by_cases hx : z ∈ xs
    · have hv : D.vars z ≠ none := fun hv => chk_none hv hq
      obtain ⟨rfl, rfl⟩ := hok z hx hv
      cases he
      simp only [upd, ↓reduceIte]
      exact hI z hz q hq
    · rw [upd_not_mem _ _ _ _ hx]
      exact hI z hz q hq
  | assignHalt => intros; trivial
  | expr => intro Γ _ _ hI; simpa [Post, outD] using hI
  | exprHalt => intros; trivial
  | ifFalse => intro Γ _ _ hI; simpa [Post, outD] using hI
  | ifTrue _ _ _ ih =>
    intro Γ hsc hok hI
    exact post_nil (ih Γ hsc.2 hok hI) rfl
  | ifHalt => intros; trivial
  | switchHit _ hs _ ih =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    exact post_nil (ih Γ (scl_select hsc.2.1 hsc.2.2 hs) (okl_select hok.1 hok.2 hs) hI) rfl
  | switchMiss => intro Γ _ _ hI; simpa [Post, outD] using hI
  | switchHalt => intros; trivial
  | brk => intro Γ _ _ hI; exact hI
  | cont => intro Γ _ _ hI; exact hI
  | leave => intro Γ _ _ hI; exact hI
  | @for_ y st y1 st1 i c p b o _ _ ih1 ih2 =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    have i1 := ih1 Γ hsc.1 hok.1 hI
    simp only [Post, outD] at i1
    exact post_mono (ih2 (Γ ++ declL i) ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2⟩ ⟨hok.2.1, hok.2.2⟩ i1)
      (fun z hz => List.mem_append_left _ hz) (fun z hz => by simp [outD] at hz ⊢; exact Or.inl hz)
  | forExit _ _ ih =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    exact post_nil (ih Γ hsc.1 hok.1 hI) rfl
  | loopDone => intro Γ _ _ hI; simpa [Post, outD] using hI
  | loopHalt => intros; trivial
  | loopNext _ _ _ hn _ _ ihb ihp ihl =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    have i2 := next_inv (ihb Γ hsc.2.2 hok.2 hI) hn
    have i3 := ihp Γ hsc.2.1 hok.1 i2
    simp only [Post, outD] at i3
    exact ihl Γ ⟨hsc.1, hsc.2.1, hsc.2.2⟩ ⟨hok.1, hok.2⟩ (inv_sub i3 (fun z hz => List.mem_append_left _ hz))
  | loopBreak _ _ _ ihb =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    have := ihb Γ hsc.2.2 hok.2 hI
    simp only [Post] at this
    simpa [Post, outD] using this
  | loopBodyExit _ _ _ _ ihb =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    exact post_nil (ihb Γ hsc.2.2 hok.2 hI) rfl
  | loopPostExit _ _ _ hn _ _ ihb ihp =>
    intro Γ hsc hok hI
    simp only [ScS] at hsc
    simp only [OKS] at hok
    have i2 := next_inv (ihb Γ hsc.2.2 hok.2 hI) hn
    exact post_nil (ihp Γ hsc.2.1 hok.1 i2) rfl

end pres

/-! ## What `Defs.of` collects -/

theorem fold_cnt (b : Bool) (value : Option Expr) (x : Name) :
    ∀ (l : List Name) (d : Decls), ((l.foldl (letStep b value) d) x).1 = (d x).1 + l.count x
  | [], d => by simp
  | v :: l, d => by
    rw [List.foldl_cons, fold_cnt b value x l, List.count_cons]
    by_cases h : x = v
    · subst h; simp [letStep]; omega
    · have h' : ¬ v = x := fun e => h e.symm
      simp [letStep, h, h']

theorem fold_none (b : Bool) (value : Option Expr) (x : Name) :
    ∀ (l : List Name) (d : Decls), x ∉ l → (l.foldl (letStep b value) d) x = d x
  | [], _, _ => rfl
  | v :: l, d, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, fold_none b value x l _ h.2]
    simp [letStep, h.1]

theorem fold_mem (b : Bool) (value : Option Expr) (x : Name) :
    ∀ (l : List Name) (d : Decls), x ∈ l →
      ((l.foldl (letStep b value) d) x).2.1 = value ∧ (((l.foldl (letStep b value) d) x).2.2 = true → b = true)
  | [], _, h => by simp at h
  | v :: l, d, h => by
    rw [List.foldl_cons]
    by_cases hl : x ∈ l
    · exact fold_mem b value x l _ hl
    · rw [fold_none b value x l _ hl]
      have hv : x = v := by simpa [hl] using h
      subst hv
      refine ⟨by simp [letStep], fun hs => ?_⟩
      simp [letStep] at hs
      exact hs.2

/-- `S2` extends `S1`: counts only grow, an entry whose count is unchanged
is unchanged, assigned names stay assigned. -/
def Grows (S1 S2 : CState) : Prop :=
  (∀ x, (S1.1 x).1 ≤ (S2.1 x).1 ∧ ((S2.1 x).1 = (S1.1 x).1 → S2.1 x = S1.1 x)) ∧ ∀ z ∈ S1.2, z ∈ S2.2

theorem grows_refl (S : CState) : Grows S S := ⟨fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩, fun _ h => h⟩

theorem grows_trans {S1 S2 S3 : CState} (h1 : Grows S1 S2) (h2 : Grows S2 S3) : Grows S1 S3 := by
  refine ⟨fun x => ?_, fun z hz => h2.2 z (h1.2 z hz)⟩
  obtain ⟨a1, b1⟩ := h1.1 x
  obtain ⟨a2, b2⟩ := h2.1 x
  refine ⟨Nat.le_trans a1 a2, fun he => ?_⟩
  have e1 : (S2.1 x).1 = (S1.1 x).1 := by omega
  have e2 : (S3.1 x).1 = (S2.1 x).1 := by omega
  rw [b2 e2, b1 e1]

theorem grows_let (xs : List Name) (value : Option Expr) (d : Decls) (a : List Name) :
    Grows (d, a) (declLet xs value d, a) := by
  refine ⟨fun x => ?_, fun _ h => h⟩
  simp only [declLet]
  rw [fold_cnt]
  refine ⟨Nat.le_add_right _ _, fun he => ?_⟩
  have : xs.count x = 0 := by omega
  exact fold_none _ _ x xs d (List.count_eq_zero.1 this)

mutual
theorem grows_S : ∀ (s : Stmt) (S : CState), Grows S (collectS s S)
  | .letv xs value, (d, a) => by simp only [collectS]; exact grows_let xs value d a
  | .assign xs e, (d, a) => by
    simp only [collectS]
    split
    · exact grows_refl _
    · exact ⟨fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩, fun _ h => List.mem_append_left _ h⟩
  | .block b, S => by simp only [collectS]; exact grows_L b S
  | .if_ _ b, S => by simp only [collectS]; exact grows_L b S
  | .switch _ cs d, S => by simp only [collectS]; exact grows_trans (grows_C cs S) (grows_O d _)
  | .for_ i _ p b, S => by
    simp only [collectS]; exact grows_trans (grows_trans (grows_L i S) (grows_L p _)) (grows_L b _)
  | .loop_ _ p b, S => by simp only [collectS]; exact grows_trans (grows_L p S) (grows_L b _)
  | .expr _, S => by simp only [collectS]; exact grows_refl S
  | .brk, S => by simp only [collectS]; exact grows_refl S
  | .cont, S => by simp only [collectS]; exact grows_refl S
  | .leave, S => by simp only [collectS]; exact grows_refl S
theorem grows_L : ∀ (ss : List Stmt) (S : CState), Grows S (collectL ss S)
  | [], S => by simp only [collectL]; exact grows_refl S
  | s :: ss, S => by simp only [collectL]; exact grows_trans (grows_S s S) (grows_L ss _)
theorem grows_C : ∀ (cs : List (Word × List Stmt)) (S : CState), Grows S (collectC cs S)
  | [], S => by simp only [collectC]; exact grows_refl S
  | (_, b) :: cs, S => by simp only [collectC]; exact grows_trans (grows_L b S) (grows_C cs _)
theorem grows_O : ∀ (d : Option (List Stmt)) (S : CState), Grows S (collectO d S)
  | none, S => by simp only [collectO]; exact grows_refl S
  | some b, S => by simp only [collectO]; exact grows_L b S
end

theorem selfAssign_eq {xs : List Name} {e : Expr} (h : selfAssign xs e = true) : ∃ x, xs = [x] ∧ e = .var x := by
  unfold selfAssign at h
  split at h
  · rename_i x i
    simp at h
    subst h
    exact ⟨x, rfl, rfl⟩
  · cases h

section ok
variable {D : Defs} {F : Decls} {A : List Name}

mutual
theorem ok_S (hD : D.vars = varsOf (F, A)) : ∀ (s : Stmt) (S : CState), Grows (collectS s S) (F, A) → OKS D s
  | .letv xs value, (d, a), hg => by
    simp only [OKS]
    intro x hx ov hv
    rw [hD] at hv
    simp only [varsOf] at hv
    split at hv
    · rename_i hc
      cases hv
      simp only [collectS] at hg
      obtain ⟨hg1, _⟩ := hg
      have hcnt := fold_cnt (xs.length == 1) value x xs d
      have hpos : 0 < xs.count x := List.count_pos_iff.2 hx
      obtain ⟨hle, heq⟩ := hg1 x
      simp only [declLet] at hle heq
      have hFx := heq (by omega)
      obtain ⟨hval, hsing⟩ := fold_mem (xs.length == 1) value x xs d hx
      rw [hFx] at hc
      refine ⟨?_, by rw [hFx, hval]⟩
      have h1 : xs.length = 1 := by simpa using hsing hc.2.1
      match xs, hx, h1 with
      | [y], hx, _ => simp at hx; subst hx; rfl
      | [], hx, _ => simp at hx
      | _ :: _ :: _, _, h1 => simp at h1
    · cases hv
  | .assign xs e, (d, a), hg => by
    simp only [OKS]
    intro x hx hv
    rw [hD] at hv
    simp only [varsOf] at hv
    split at hv
    · rename_i hc
      simp only [collectS] at hg
      split at hg
      · rename_i hs
        obtain ⟨y, rfl, rfl⟩ := selfAssign_eq hs
        simp at hx
        subst hx
        exact ⟨rfl, rfl⟩
      · exact absurd (hg.2 x (List.mem_append_right _ hx)) hc.2.2
    · exact absurd rfl hv
  | .block b, S, hg => by
    simp only [OKS]; simp only [collectS] at hg; exact ok_L hD b S hg
  | .if_ _ b, S, hg => by
    simp only [OKS]; simp only [collectS] at hg; exact ok_L hD b S hg
  | .switch _ cs d, S, hg => by
    simp only [OKS]; simp only [collectS] at hg
    exact ⟨ok_C hD cs S (grows_trans (grows_O d _) hg), ok_O hD d _ hg⟩
  | .for_ i _ p b, S, hg => by
    simp only [OKS]; simp only [collectS] at hg
    exact ⟨ok_L hD i S (grows_trans (grows_trans (grows_L p _) (grows_L b _)) hg),
      ok_L hD p _ (grows_trans (grows_L b _) hg), ok_L hD b _ hg⟩
  | .loop_ _ p b, S, hg => by
    simp only [OKS]; simp only [collectS] at hg
    exact ⟨ok_L hD p S (grows_trans (grows_L b _) hg), ok_L hD b _ hg⟩
  | .expr _, _, _ => by simp only [OKS]
  | .brk, _, _ => by simp only [OKS]
  | .cont, _, _ => by simp only [OKS]
  | .leave, _, _ => by simp only [OKS]
theorem ok_L (hD : D.vars = varsOf (F, A)) : ∀ (ss : List Stmt) (S : CState), Grows (collectL ss S) (F, A) → OKL D ss
  | [], _, _ => by simp only [OKL]
  | s :: ss, S, hg => by
    simp only [collectL] at hg
    simp only [OKL]
    exact ⟨ok_S hD s S (grows_trans (grows_L ss _) hg), ok_L hD ss _ hg⟩
theorem ok_C (hD : D.vars = varsOf (F, A)) :
    ∀ (cs : List (Word × List Stmt)) (S : CState), Grows (collectC cs S) (F, A) → OKC D cs
  | [], _, _ => by simp only [OKC]
  | (_, b) :: cs, S, hg => by
    simp only [collectC] at hg
    simp only [OKC]
    exact ⟨ok_L hD b S (grows_trans (grows_C cs _) hg), ok_C hD cs _ hg⟩
theorem ok_O (hD : D.vars = varsOf (F, A)) :
    ∀ (d : Option (List Stmt)) (S : CState), Grows (collectO d S) (F, A) → OKO D d
  | none, _, _ => by simp only [OKO]
  | some b, S, hg => by
    simp only [collectO] at hg
    simp only [OKO]
    exact ok_L hD b S hg
end

end ok

/-- Every `let` and assignment of the code is compatible with what
`Defs.of` collected from it. -/
theorem defs_ok (code : List Stmt) (fdefs : List (Name × FunDef)) : OKL (Defs.of code fdefs) code :=
  ok_L (F := (collectL code (fun _ => (0, none, true), [])).1) (A := (collectL code (fun _ => (0, none, true), [])).2)
    rfl code _ (grows_refl _)

theorem fnsStep_some : ∀ (l : List (Name × FunDef)) (m : Name → Option (Name × Expr)) (f : Name)
    (pe : Name × Expr), (l.foldl fnsStep m) f = some pe → m f = some pe ∨ ∃ fd, (f, fd) ∈ l ∧ oneLine fd = some pe
  | [], _, _, _, h => Or.inl h
  | nf :: l, m, f, pe, h => by
    rw [List.foldl_cons] at h
    rcases fnsStep_some l _ f pe h with h1 | ⟨fd, hm, ho⟩
    · unfold fnsStep at h1
      cases ho' : oneLine nf.2 with
      | none => simp only [ho'] at h1; exact Or.inl h1
      | some pe' =>
        simp only [ho'] at h1
        by_cases hf : f = nf.1
        · simp only [hf, ite_true] at h1
          cases h1
          refine Or.inr ⟨nf.2, ?_, ho'⟩
          subst hf
          exact List.mem_cons_self
        · simp only [hf, ite_false] at h1
          exact Or.inl h1
    · exact Or.inr ⟨fd, List.mem_cons_of_mem _ hm, ho⟩

theorem oneLine_some {fd : FunDef} {p : Name} {e : Expr} (h : oneLine fd = some (p, e)) :
    ∃ r, fd = ⟨[p], [r], [.assign [r] e]⟩ ∧ onlyVar p e = true := by
  obtain ⟨ps, rs, body⟩ := fd
  unfold oneLine at h
  split at h
  · rename_i p' r x e' hps hrs hb
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, ho⟩ := hc
      simp only at hps hrs hb
      subst hps hrs hb
      exact ⟨x, rfl, ho⟩
    · cases h
  · cases h

mutual
theorem onlyVar_sc (p : Name) : ∀ e : Expr, onlyVar p e = true → ScE [p] e
  | .lit _, _ => by simp [ScE]
  | .var x, h => by simp [onlyVar] at h; simp [ScE, h]
  | .call _ args, h => by
    simp only [onlyVar] at h
    simp only [ScE]
    exact onlyVars_sc p args h
theorem onlyVars_sc (p : Name) : ∀ es : List Expr, onlyVars p es = true → ScEs [p] es
  | [], _ => by simp [ScEs]
  | e :: es, h => by
    simp only [onlyVars, Bool.and_eq_true] at h
    simp only [ScEs]
    exact ⟨onlyVar_sc p e h.1, onlyVars_sc p es h.2⟩
end

/-- The one-line functions `Defs.of` holds are the program's, and their
bodies mention only their parameter. -/
theorem defs_fns {code : List Stmt} {fdefs : List (Name × FunDef)} {fs : Name → Option FunDef}
    (hF : ∀ nm fd, (nm, fd) ∈ fdefs → fs nm = some fd) :
    ∀ f p body, (Defs.of code fdefs).fns f = some (p, body) →
      ∃ r, fs f = some ⟨[p], [r], [.assign [r] body]⟩ ∧ ScE [p] body := by
  intro f p body h
  rcases fnsStep_some fdefs _ f _ h with h0 | ⟨fd, hm, ho⟩
  · cases h0
  · obtain ⟨r, rfl, hv⟩ := oneLine_some ho
    exact ⟨r, hF _ _ hm, onlyVar_sc p body hv⟩

theorem hyps_of {B : Oracle St H} {fs : Name → Option FunDef} {w0 : Word} {code : List Stmt}
    {fdefs : List (Name × FunDef)} (hw : w0 < 2 ^ 256) (hP : FoldPure B)
    (hn : ∀ f vs v, evalB f vs = some v → fs f = none) (hcn : fs "calldataload" = none)
    (hcd : ∀ st r, B "calldataload" [0] st r → r = .val st [w0])
    (hF : ∀ nm fd, (nm, fd) ∈ fdefs → fs nm = some fd) : Hyps (Defs.of code fdefs) B fs w0 :=
  ⟨hw, hP, hn, hcn, hcd, defs_fns hF⟩

/-! ## The Rust functions establish the judgments -/

theorem resolve_rs (D : Defs) : ∀ (m d : Nat) (e e' : Expr), 17 - d ≤ m → D.resolve e d = some e' → RS D e e'
  | 0, d, e, e', hm, h => by
    simp [Defs.resolve.eq_def, show d > 16 by omega] at h
  | m + 1, d, e, e', hm, h => by
    rw [Defs.resolve.eq_def] at h
    by_cases hd : d > 16
    · simp [hd] at h
    · simp only [hd, ↓reduceDIte] at h
      match e, h with
      | .var x, h =>
        simp only at h
        split at h
        · cases h
        · rename_i v hv
          exact RS.var hv (resolve_rs D m (d + 1) v e' (by omega) h)
        · rename_i hv
          cases h
          exact RS.varz hv
      | .call f [a], h =>
        simp only at h
        split at h
        · rename_i p body hf
          split at h
          · cases h
          · rename_i a' ha
            exact RS.fn hf (resolve_rs D m (d + 1) a a' (by omega) ha) (resolve_rs D m (d + 1) _ e' (by omega) h)
        · rename_i hf
          cases h
          exact RS.stop (by simp [Stop, hf])
      | .lit u, h =>
        simp only at h
        cases h
        exact RS.stop trivial
      | .call f [], h =>
        simp only at h
        cases h
        exact RS.stop (by simp [Stop])
      | .call f (a :: b :: rest), h =>
        simp only at h
        cases h
        exact RS.stop (by simp [Stop])

theorem mapM_kcs (D : Defs) {g : Expr → Option Word} (hg : ∀ a w, g a = some w → KC D a w) :
    ∀ (args : List Expr) (vs : List Word), args.mapM g = some vs → KCs D args vs
  | [], vs, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact .nil
  | a :: as, vs, h => by
    simp only [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some w =>
      cases has : as.mapM g with
      | none => simp [ha, has] at h
      | some ws =>
        simp only [ha, has] at h
        cases h
        exact .cons (hg a w ha) (mapM_kcs D hg as ws has)

theorem konst_kc (D : Defs) : ∀ (m d : Nat) (e : Expr) (v : Word), 17 - d ≤ m → D.konst e d = some v → KC D e v
  | 0, d, e, v, hm, h => by
    simp [Defs.konst.eq_def, show d > 16 by omega] at h
  | m + 1, d, e, v, hm, h => by
    rw [Defs.konst.eq_def] at h
    by_cases hd : d > 16
    · simp [hd] at h
    · simp only [hd, ↓reduceDIte] at h
      split at h
      · rename_i l hr
        cases h
        exact KC.lit (resolve_rs D (m + 1) d e _ hm hr)
      · rename_i name args hr
        split at h
        · rename_i vs hvs
          exact KC.call (resolve_rs D (m + 1) d e _ hm hr)
            (mapM_kcs D (fun a w hw => konst_kc D m (d + 1) a w (by omega) hw) args vs hvs) h
        · cases h
      · cases h

theorem word0_wc (D : Defs) (d : Nat) (e : Expr) (h : D.word0 e d = true) : WC D e := by
  unfold Defs.word0 at h
  split at h
  · rename_i a hr
    have hk : D.konst a (d + 1) = some 0 := by simpa using h
    exact WC.mk (resolve_rs D (17 - d) d e _ (Nat.le_refl _) hr)
      (konst_kc D (17 - (d + 1)) (d + 1) a 0 (Nat.le_refl _) hk)
  · cases h

theorem sel_sc (D : Defs) : ∀ (m d : Nat) (e : Expr), 17 - d ≤ m → D.selectorAt e d = true → SC D e
  | 0, d, e, hm, h => by
    simp [Defs.selectorAt.eq_def, show d > 16 by omega] at h
  | m + 1, d, e, hm, h => by
    rw [Defs.selectorAt.eq_def] at h
    by_cases hd : d > 16
    · simp [hd] at h
    · simp only [hd, ↓reduceDIte] at h
      split at h
      · rename_i name a0 a1 hr
        have hrs := resolve_rs D (m + 1) d e _ hm hr
        have kc := fun a v (hk : D.konst a (d + 1) = some v) => konst_kc D (17 - (d + 1)) (d + 1) a v (Nat.le_refl _) hk
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact SC.shr hrs (kc a0 224 h.1) (word0_wc D (d + 1) a1 h.2)
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact SC.div hrs (kc a1 _ h.1) (word0_wc D (d + 1) a0 h.2)
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · split at h1
            · rename_i mk hk
              simp only [beq_iff_eq] at h1
              exact SC.andR hrs (kc a1 mk hk) h1 (sel_sc D m (d + 1) a0 (by omega) h2)
            · cases h1
          · split at h1
            · rename_i mk hk
              simp only [beq_iff_eq] at h1
              exact SC.andL hrs (kc a0 mk hk) h1 (sel_sc D m (d + 1) a1 (by omega) h2)
            · cases h1
        · cases h
      · cases h

/-- `is_selector` accepts only selector forms. -/
theorem isSelector_sc (D : Defs) (e : Expr) (h : D.isSelector e = true) : SC D e :=
  sel_sc D 17 0 e (Nat.le_refl _) h

/-! ## Reached switches -/

/-- A predicate `R y s` on the configurations of one execution (environment,
statement), closed under the sub-executions of `ExecY`. -/
structure Closed (O : Oracle St H) (R : (Name → Word) → Stmt → Prop) : Prop where
  head : ∀ {y s ss}, R y (.block (s :: ss)) → R y s
  tail : ∀ {y st s ss y1 st1}, R y (.block (s :: ss)) → ExecY O y st s (.normal y1 st1) → R y1 (.block ss)
  ifb : ∀ {y c b}, R y (.if_ c b) → R y (.block b)
  sw : ∀ {y e cs d v b}, R y (.switch e cs d) → select v cs d = some b → R y (.block b)
  init : ∀ {y i c p b}, R y (.for_ i c p b) → R y (.block i)
  loop : ∀ {y st i c p b y1 st1}, R y (.for_ i c p b) → ExecY O y st (.block i) (.normal y1 st1) →
    R y1 (.loop_ c p b)
  body : ∀ {y c p b}, R y (.loop_ c p b) → R y (.block b)
  post : ∀ {y st c p b ob y2 st2}, R y (.loop_ c p b) → ExecY O y st (.block b) ob → ob.next y2 st2 →
    R y2 (.block p)
  again : ∀ {y st c p b ob y2 st2 y3 st3}, R y (.loop_ c p b) → ExecY O y st (.block b) ob → ob.next y2 st2 →
    ExecY O y2 st2 (.block p) (.normal y3 st3) → R y3 (.loop_ c p b)

/-- The configurations the execution of the top-level code reaches: a
statement well scoped in Γ and compatible with `D`, in an environment where
`Inv Γ` holds. -/
def Reach (D : Defs) (w0 : Word) (y : Name → Word) (s : Stmt) : Prop :=
  ∃ Γ, ScS Γ s ∧ OKS D s ∧ Inv D w0 Γ y

section reach
variable {D : Defs} {B : Oracle St H} {fs : Name → Option FunDef} {w0 : Word}

theorem reach_closed (hy : Hyps D B fs w0) (n : Nat) : Closed (ProgY B fs n) (Reach D w0) where
  head := fun ⟨Γ, hsc, hok, hI⟩ => ⟨Γ, hsc.1, hok.1, hI⟩
  tail := fun ⟨Γ, hsc, hok, hI⟩ he =>
    ⟨Γ ++ declS _, hsc.2, hok.2, inv_sub (pres hy he Γ hsc.1 hok.1 hI) (fun z hz => by
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (declS_outD _ z h))⟩
  ifb := fun ⟨Γ, hsc, hok, hI⟩ => ⟨Γ, hsc.2, hok, hI⟩
  sw := fun ⟨Γ, hsc, hok, hI⟩ hs => ⟨Γ, scl_select hsc.2.1 hsc.2.2 hs, okl_select hok.1 hok.2 hs, hI⟩
  init := fun ⟨Γ, hsc, hok, hI⟩ => ⟨Γ, hsc.1, hok.1, hI⟩
  loop := fun ⟨Γ, hsc, hok, hI⟩ he =>
    ⟨Γ ++ declL _, ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2⟩, ⟨hok.2.1, hok.2.2⟩, pres hy he Γ hsc.1 hok.1 hI⟩
  body := fun ⟨Γ, hsc, hok, hI⟩ => ⟨Γ, hsc.2.2, hok.2, hI⟩
  post := fun ⟨Γ, hsc, hok, hI⟩ hb hn => ⟨Γ, hsc.2.1, hok.1, next_inv (pres hy hb Γ hsc.2.2 hok.2 hI) hn⟩
  again := fun ⟨Γ, hsc, hok, hI⟩ hb hn hp =>
    ⟨Γ, hsc, hok, inv_sub (pres hy hp Γ hsc.2.1 hok.1 (next_inv (pres hy hb Γ hsc.2.2 hok.2 hI) hn))
      (fun z hz => List.mem_append_left _ hz)⟩

theorem reach_sel (hy : Hyps D B fs w0) {n : Nat} {y : Name → Word} {e : Expr} {cs : List (Word × List Stmt)}
    {d : Option (List Stmt)} (hr : Reach D w0 y (.switch e cs d)) (hs : SC D e) {st st' : St} {vs : List Word}
    (h : Ev (ProgY B fs n) y st (.one e) (.val st' vs)) : vs = [w0 / 2 ^ 224] := by
  obtain ⟨Γ, hsc, _, hI⟩ := hr
  exact chk_eval hy hsc.1 hI (q := .s) hs h

/-- **Selector recognition is sound (A-SPLIT-SEL, proved).** For top-level
code that is well scoped, in a program whose folded builtins are pure,
whose `calldataload(0)` returns `w0` and whose one-line functions are those
`Defs.of` collects: the configurations the code's execution reaches are
closed under execution, the start is one, and every switch expression
`Defs::is_selector` accepts at a reached switch evaluates to `w0 / 2^224`
(`shr(224, calldataload(0))`), at every call depth. -/
theorem sel_correct {code : List Stmt} {fdefs : List (Name × FunDef)} (hy : Hyps (Defs.of code fdefs) B fs w0)
    (hsc : ScL [] code) (n : Nat) :
    Closed (ProgY B fs n) (Reach (Defs.of code fdefs) w0) ∧
      Reach (Defs.of code fdefs) w0 (fun _ => 0) (.block code) ∧
      ∀ y e cs d st st' vs, Reach (Defs.of code fdefs) w0 y (.switch e cs d) →
        (Defs.of code fdefs).isSelector e = true →
        Ev (ProgY B fs n) y st (.one e) (.val st' vs) → vs = [w0 / 2 ^ 224] :=
  ⟨reach_closed hy n, ⟨[], hsc, defs_ok code fdefs, fun _ h => by cases h⟩,
    fun _ _ _ _ _ _ _ hr hs h => reach_sel hy hr (isSelector_sc _ _ hs) h⟩

end reach

end Hyperdrive.SplitProof

