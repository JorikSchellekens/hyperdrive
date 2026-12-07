import Hyperdrive.Functions

/-!
# The Cairo surface fragment the printer emits

`crates/hd-lower/src/lower.rs` writes Cairo text. Between Cairo-Core
(`Syntax.lean`) and that text it adds three things: name mangling,
temporaries that fix the evaluation order of nested calls, and `?` after
calls that can end the frame successfully. This file models the Cairo the
printer emits as a small language with its own big-step semantics, written
to follow Cairo's rules:

- Variables are identifiers (`Ident`): Yul variables `v_<escaped name>`,
  temporaries `t<n>`, switch scrutinees `sw<n>` and continue-wrapper flags
  `stop<n>`, with one counter for all fresh names, as `Lowerer::fresh`.
  The text of an identifier is `Ident.text` (`Render.lean` proves it
  injective and disjoint from Cairo keywords and the runtime's names).
- A call's arguments are atoms (literals and variables). Nested calls are
  bound to temporaries first, so the order in which Cairo evaluates the
  arguments of one call (left to right) never matters: atoms do not
  depend on the state.
- A callee returns `Ok` values, an `Err(h)` (a successful halt of the frame,
  `return`/`stop`/`selfdestruct`, which only `?` propagates) or panics (a
  failing halt, `revert`/`invalid`, which unwinds the whole Starknet call).
  A call without `?` whose callee returns `Err` has no meaning: Cairo's
  type checker rejects it, since such a callee returns `Result`.
- `if`, `loop`, `break`, `break v`, `continue`, `return` as in Cairo.
  `let stop: bool = loop { .. };` is a loop whose value is its `break v`.

Environments are total maps from identifiers to words, updated by `let`
and assignment. Cairo scopes `let` to its block; the printer never shadows
(fresh names are unique and Yul forbids shadowing), so on the printed code
the flat reading and Cairo's scoped one agree. That and the rest of the
semantics of this fragment is what the Cairo compiler is trusted to
implement (see `Printer.lean`).
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-- Cairo identifiers the printer introduces. -/
inductive Ident where
  /-- a Yul variable, `v_<escaped>` -/
  | v (x : Name)
  /-- a temporary for a nested call, `t<n>` -/
  | t (n : Nat)
  /-- a switch scrutinee, `sw<n>` -/
  | sw (n : Nat)
  /-- a continue-wrapper's value, `stop<n>` -/
  | stop (n : Nat)
  deriving DecidableEq, Repr

inductive Atom where
  | lit (v : Word)
  | var (x : Ident)
  deriving Repr

/-- Right-hand sides: an atom, or `f(ref ctx, atoms)`, with `?` when `q`. -/
inductive Rhs where
  | atom (a : Atom)
  | call (f : Name) (args : List Atom) (q : Bool)
  deriving Repr

/-- Conditions (`bool`): `!rt::word::is_zero(r)`, `rt::word::is_zero(a)`,
`(a < b)`, `(a > b)`, `(a == b)` and `!c`. -/
inductive Cond where
  | nz (r : Rhs)
  | isz (a : Atom)
  | cmp (op : Name) (a b : Atom)
  | neg (c : Cond)
  deriving Repr

inductive SStmt where
  /-- `{ ss }` -/
  | block (ss : List SStmt)
  /-- `ss` spliced into the enclosing block (a `switch`: `let sw = e; if ..`) -/
  | seq (ss : List SStmt)
  /-- `let x = r;` / `let (x, y) = r;` -/
  | let_ (xs : List Ident) (r : Rhs)
  /-- `let x: u256 = 0;` -/
  | zero (x : Ident)
  /-- `x = r;` -/
  | set (x : Ident) (r : Rhs)
  /-- a call statement `r;` (statement builtins print as their runtime code) -/
  | exec (r : Rhs)
  /-- `if c { t }` -/
  | ifc (c : Cond) (t : List SStmt)
  /-- `if !(c) { break; }` -/
  | brkUnless (c : Cond)
  /-- `if sw == v { t } else { e }` -/
  | ifEq (sw : Ident) (v : Word) (t e : List SStmt)
  /-- `loop { b };` -/
  | loop (b : List SStmt)
  /-- `let stop: bool = loop { b };` -/
  | vloop (stop : Ident) (b : List SStmt)
  /-- `if stop { break; }` -/
  | ifStop (stop : Ident)
  | brk
  | cont
  /-- `break b;` -/
  | brkv (b : Bool)
  /-- `return Ok(return variables);` -/
  | ret
  deriving Repr

/-! ## Semantics -/

/-- What a Cairo callee does: return values, return `Err(h)`, or panic. -/
inductive SRes (St H : Type) where
  | ok (st : St) (vs : List Word)
  | err (st : St) (h : H)
  | panic (st : St) (h : H)

/-- The meaning of the Cairo functions called: runtime builtins and the
printed user functions. -/
abbrev SOracle (St H : Type) := Name → List Word → St → SRes St H → Prop

/-- How a halt leaves a Cairo function: `Err` through `?`, or a panic. -/
inductive Kind where
  | err
  | panic
  deriving DecidableEq

inductive RRes (St H : Type) where
  | val (st : St) (vs : List Word)
  | halt (st : St) (h : H) (k : Kind)

def evalA (σ : Ident → Word) : Atom → Word
  | .lit v => v
  | .var x => σ x

/-- Evaluating a right-hand side. A call without `?` to a callee returning
`Err` has no rule (Cairo rejects it). -/
inductive EvR (SO : SOracle St H) (σ : Ident → Word) : St → Rhs → RRes St H → Prop where
  | atom {st a} : EvR SO σ st (.atom a) (.val st [evalA σ a])
  | ok {st f as q st' ws} : SO f (as.map (evalA σ)) st (.ok st' ws) → EvR SO σ st (.call f as q) (.val st' ws)
  | err {st f as st' h} : SO f (as.map (evalA σ)) st (.err st' h) → EvR SO σ st (.call f as true) (.halt st' h .err)
  | panic {st f as q st' h} :
      SO f (as.map (evalA σ)) st (.panic st' h) → EvR SO σ st (.call f as q) (.halt st' h .panic)

def cmpOp (op : Name) (x y : Word) : Bool :=
  if op = "lt" then decide (x < y) else if op = "gt" then decide (x > y) else decide (x = y)

inductive CRes (St H : Type) where
  | val (st : St) (b : Bool)
  | halt (st : St) (h : H) (k : Kind)

inductive EvC (SO : SOracle St H) (σ : Ident → Word) : St → Cond → CRes St H → Prop where
  | nz {st r st' v} : EvR SO σ st r (.val st' [v]) → EvC SO σ st (.nz r) (.val st' (decide (v ≠ 0)))
  | nzHalt {st r st' h k} : EvR SO σ st r (.halt st' h k) → EvC SO σ st (.nz r) (.halt st' h k)
  | isz {st a} : EvC SO σ st (.isz a) (.val st (decide (evalA σ a = 0)))
  | cmp {st op a b} : EvC SO σ st (.cmp op a b) (.val st (cmpOp op (evalA σ a) (evalA σ b)))
  | neg {st c st' b} : EvC SO σ st c (.val st' b) → EvC SO σ st (.neg c) (.val st' !b)
  | negHalt {st c st' h k} : EvC SO σ st c (.halt st' h k) → EvC SO σ st (.neg c) (.halt st' h k)

inductive OutS (St H : Type) where
  | normal (σ : Ident → Word) (st : St)
  | brk (σ : Ident → Word) (st : St)
  | cont (σ : Ident → Word) (st : St)
  | brkv (b : Bool) (σ : Ident → Word) (st : St)
  | ret (σ : Ident → Word) (st : St)
  | halt (st : St) (h : H) (k : Kind)

def OutS.abrupt : OutS St H → Prop
  | .normal .. => False
  | _ => True

/-- Leaves the function: `return` or a halt. -/
def OutS.exit : OutS St H → Prop
  | .ret .. | .halt .. => True
  | _ => False

inductive ExecS (SO : SOracle St H) : (Ident → Word) → St → SStmt → OutS St H → Prop where
  | blockNil {σ st} : ExecS SO σ st (.block []) (.normal σ st)
  | blockCons {σ st σ1 st1 s ss o} :
      ExecS SO σ st s (.normal σ1 st1) → ExecS SO σ1 st1 (.block ss) o → ExecS SO σ st (.block (s :: ss)) o
  | blockAbrupt {σ st s ss o} : ExecS SO σ st s o → o.abrupt → ExecS SO σ st (.block (s :: ss)) o
  | seq {σ st ss o} : ExecS SO σ st (.block ss) o → ExecS SO σ st (.seq ss) o
  | let_ {σ st xs r st' vs} :
      EvR SO σ st r (.val st' vs) → xs.length = vs.length → ExecS SO σ st (.let_ xs r) (.normal (upd σ xs vs) st')
  | letHalt {σ st xs r st' h k} : EvR SO σ st r (.halt st' h k) → ExecS SO σ st (.let_ xs r) (.halt st' h k)
  | zero {σ st x} : ExecS SO σ st (.zero x) (.normal (upd σ [x] [0]) st)
  | set {σ st x r st' v} : EvR SO σ st r (.val st' [v]) → ExecS SO σ st (.set x r) (.normal (upd σ [x] [v]) st')
  | setHalt {σ st x r st' h k} : EvR SO σ st r (.halt st' h k) → ExecS SO σ st (.set x r) (.halt st' h k)
  | exec {σ st r st'} : EvR SO σ st r (.val st' []) → ExecS SO σ st (.exec r) (.normal σ st')
  | execHalt {σ st r st' h k} : EvR SO σ st r (.halt st' h k) → ExecS SO σ st (.exec r) (.halt st' h k)
  | ifTrue {σ st c st' t o} : EvC SO σ st c (.val st' true) → ExecS SO σ st' (.block t) o → ExecS SO σ st (.ifc c t) o
  | ifFalse {σ st c st' t} : EvC SO σ st c (.val st' false) → ExecS SO σ st (.ifc c t) (.normal σ st')
  | ifHalt {σ st c st' h k t} : EvC SO σ st c (.halt st' h k) → ExecS SO σ st (.ifc c t) (.halt st' h k)
  | brkUnlessNo {σ st c st'} : EvC SO σ st c (.val st' true) → ExecS SO σ st (.brkUnless c) (.normal σ st')
  | brkUnlessYes {σ st c st'} : EvC SO σ st c (.val st' false) → ExecS SO σ st (.brkUnless c) (.brk σ st')
  | brkUnlessHalt {σ st c st' h k} : EvC SO σ st c (.halt st' h k) → ExecS SO σ st (.brkUnless c) (.halt st' h k)
  | ifEqYes {σ st x v t e o} : σ x = v → ExecS SO σ st (.block t) o → ExecS SO σ st (.ifEq x v t e) o
  | ifEqNo {σ st x v t e o} : σ x ≠ v → ExecS SO σ st (.block e) o → ExecS SO σ st (.ifEq x v t e) o
  | loopNext {σ st σ1 st1 b o} :
      ExecS SO σ st (.block b) (.normal σ1 st1) → ExecS SO σ1 st1 (.loop b) o → ExecS SO σ st (.loop b) o
  | loopCont {σ st σ1 st1 b o} :
      ExecS SO σ st (.block b) (.cont σ1 st1) → ExecS SO σ1 st1 (.loop b) o → ExecS SO σ st (.loop b) o
  | loopBrk {σ st σ1 st1 b} : ExecS SO σ st (.block b) (.brk σ1 st1) → ExecS SO σ st (.loop b) (.normal σ1 st1)
  | loopExit {σ st b o} : ExecS SO σ st (.block b) o → o.exit → ExecS SO σ st (.loop b) o
  | vloopNext {σ st σ1 st1 x b o} :
      ExecS SO σ st (.block b) (.normal σ1 st1) → ExecS SO σ1 st1 (.vloop x b) o → ExecS SO σ st (.vloop x b) o
  | vloopCont {σ st σ1 st1 x b o} :
      ExecS SO σ st (.block b) (.cont σ1 st1) → ExecS SO σ1 st1 (.vloop x b) o → ExecS SO σ st (.vloop x b) o
  | vloopVal {σ st σ1 st1 x b v} :
      ExecS SO σ st (.block b) (.brkv v σ1 st1) → ExecS SO σ st (.vloop x b) (.normal (upd σ1 [x] [boolWord v]) st1)
  | vloopExit {σ st x b o} : ExecS SO σ st (.block b) o → o.exit → ExecS SO σ st (.vloop x b) o
  | stopYes {σ st x} : σ x ≠ 0 → ExecS SO σ st (.ifStop x) (.brk σ st)
  | stopNo {σ st x} : σ x = 0 → ExecS SO σ st (.ifStop x) (.normal σ st)
  | brk {σ st} : ExecS SO σ st .brk (.brk σ st)
  | cont {σ st} : ExecS SO σ st .cont (.cont σ st)
  | brkv {σ st b} : ExecS SO σ st (.brkv b) (.brkv b σ st)
  | ret {σ st} : ExecS SO σ st .ret (.ret σ st)

end Hyperdrive.Surface
