/-!
# Syntax: Yul (input) and Cairo-Core (output)

Cairo-Core is the fragment of Cairo that hyperdrive emits, before the
trusted printer adds name mangling, temporaries for nested calls (in Yul's
right-to-left order) and `?` after calls.
-/

namespace Hyperdrive

/-- Every Yul value is a 256-bit word. Builtins are uninterpreted (see
`Oracle`), so words only need decidable equality and a zero. -/
abbrev Word := Nat
abbrev Name := String

/-- Yul expressions. Builtins and user functions are both calls. -/
inductive Expr where
  | lit (v : Word)
  | var (x : Name)
  | call (f : Name) (args : List Expr)

/-- Yul statements (function definitions are hoisted; see `Correct.lean`). -/
inductive Stmt where
  | block (ss : List Stmt)
  | letv (xs : List Name) (e : Option Expr)
  | assign (xs : List Name) (e : Expr)
  | expr (e : Expr)
  | if_ (c : Expr) (body : List Stmt)
  | switch (e : Expr) (cases : List (Word × List Stmt)) (dflt : Option (List Stmt))
  | for_ (init : List Stmt) (c : Expr) (post : List Stmt) (body : List Stmt)
  /-- A `for` loop whose `init` has already run (a semantic form). -/
  | loop_ (c : Expr) (post : List Stmt) (body : List Stmt)
  | brk
  | cont
  | leave

/-- Cairo-Core variables: Yul's own, the switch scrutinee `sw`, and the
`stop` value of a continue-wrapper loop. -/
inductive CVar where
  | user (x : Name)
  | sw
  | stop
  deriving DecidableEq

/-- Cairo-Core statements. -/
inductive CStmt where
  | block (ss : List CStmt)
  /-- `let mut xs = e;` -/
  | letv (xs : List CVar) (e : Option Expr)
  | assign (xs : List CVar) (e : Expr)
  | expr (e : Expr)
  /-- `if c != 0 { t }` -/
  | ifNZ (c : Expr) (t : CStmt)
  /-- `if c == 0 { break; }` -/
  | ifZBrk (c : Expr)
  /-- `if sw == v { t } else { e }` -/
  | ifEqSw (v : Word) (t e : CStmt)
  /-- `loop { body }` -/
  | loop (body : CStmt)
  /-- `let stop: bool = loop { body };` -/
  | vloop (body : CStmt)
  /-- `if stop { break; }` -/
  | ifStopBrk
  | brk
  | cont
  /-- `break b;` out of a `vloop` -/
  | brkv (b : Bool)
  /-- `return Ok(return variables);` -/
  | ret

end Hyperdrive
