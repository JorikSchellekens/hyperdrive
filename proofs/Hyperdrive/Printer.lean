import Hyperdrive.Surface

/-!
# The printer, Cairo-Core to the Cairo surface

A Lean copy of the part of `crates/hd-lower/src/lower.rs` that turns the
lowering's Cairo-Core shapes into Cairo text (`Lowerer::expr`, `args`,
`cond`, `stmt`, `for_loop`, `function`): it is `printS` below, from
Cairo-Core (`Syntax.lean`) to the surface fragment of `Surface.lean`.
`Render.lean` prints a surface program as the exact text the Rust printer
writes, and `hyperdrive`'s differential test (crates/hd-lower/tests/
lean_diff.rs) compares the two on generated programs.

- Nested calls: arguments are flattened right to left, as Yul evaluates
  them; each argument that is a call is bound to a fresh temporary
  `let t<n> = ..;` before the call that uses it.
- `?` follows a call when `Cfg.q` says so: user functions that can end the
  frame successfully (crates/hd-lower/src/halts.rs) and the builtins
  `return`, `stop`, `selfdestruct`, which print as `return Err(..)`.
- Conditions: `lt`/`gt`/`eq` print as Cairo comparisons and `iszero` of a
  comparison as its negation (`Lowerer::cond`).
- `switch`: `let sw<n> = e;` and an `if sw<n> == v` chain; a loop whose body
  has `continue` keeps its value in `stop<n>`.

Proved: `print_ok` (PrinterSim.lean), `printed_correct` (PrinterLower.lean),
`printFun_correct`, `program_printed_correct` (PrinterProgram.lean): Yul to
printed Cairo, composing `lower_correct` / `program_correct`; and the
mangling facts in Render.lean.

Trusted, and only this:
- the Cairo compiler runs the printed fragment as `ExecS` says: flat
  variables (Cairo scopes `let`, the printer never reads a name outside the
  scope that bound it), tuple `let`s, `?` on `Result<_, Halt>`, `loop` with
  `break v`, left-to-right argument evaluation over atoms;
- the runtime functions behave as the surface oracle (`BHyp`): what Yul's
  builtins do, `Err` only from the builtins printed with `?`, and `lt`,
  `gt`, `eq`, `iszero` the EVM's (`iszero` is also checked against the
  Cairo runtime by crates/hd-cairo/tests/lean_diff.rs);
- `Render.lean` (Ident and statement trees to text) is the Rust printer's
  text: compared on generated programs, not proved.
-/

namespace Hyperdrive.Surface

/-- The printer's view of a program. -/
structure Cfg where
  /-- user function names (`Lowerer::arity`) -/
  user : Name → Bool
  /-- calls printed with `?` (or as `return Err(..)`) -/
  q : Name → Bool

/-- `Lowerer::fresh`'s counter, and the fresh `sw`/`stop` names a following
`if sw == ..` / `if stop { break; }` reads (set only right after their
`let`). -/
structure PS where
  n : Nat
  sw : Option Nat := none
  stop : Option Nat := none

def clr (p : PS) : PS := ⟨p.n, none, none⟩

def idOf : CVar → Ident
  | .user x => .v x
  | .sw => .sw 0
  | .stop => .stop 0

mutual
/-- Flatten an expression: temporaries, then the value. -/
def flatE (C : Cfg) : Expr → Nat → List SStmt × Rhs × Nat
  | .lit v, n => ([], .atom (.lit v), n)
  | .var x, n => ([], .atom (.var (.v x)), n)
  | .call f args, n =>
      let r := flatArgs C args n
      (r.1, .call f r.2.1 (C.q f), r.2.2)
/-- Flatten call arguments to atoms, the last argument first. -/
def flatArgs (C : Cfg) : List Expr → Nat → List SStmt × List Atom × Nat
  | [], n => ([], [], n)
  | .lit v :: es, n =>
      let r := flatArgs C es n
      (r.1, .lit v :: r.2.1, r.2.2)
  | .var x :: es, n =>
      let r := flatArgs C es n
      (r.1, .var (.v x) :: r.2.1, r.2.2)
  | .call f as :: es, n =>
      let r := flatArgs C es n
      let e := flatE C (.call f as) r.2.2
      (r.1 ++ e.1 ++ [.let_ [.t (e.2.2 + 1)] e.2.1], .var (.t (e.2.2 + 1)) :: r.2.1, e.2.2 + 1)
end

def isCmp (f : Name) : Bool := f == "lt" || f == "gt" || f == "eq"

/-- An expression `Lowerer::cond` prints as a Cairo comparison. -/
def condShape (C : Cfg) : Expr → Bool
  | .call f [_, _] => !C.user f && isCmp f
  | .call f [_] => !C.user f && f == "iszero"
  | _ => false

/-- The generic condition `!rt::word::is_zero(e)`. -/
def nzCond (C : Cfg) (e : Expr) (n : Nat) : List SStmt × Cond × Nat :=
  let r := flatE C e n
  (r.1, .nz r.2.1, r.2.2)

/-- `Lowerer::cond`. -/
def printCond (C : Cfg) : Expr → Nat → List SStmt × Cond × Nat
  | .call f [a, b], n =>
      if !C.user f && isCmp f then
        let r := flatArgs C [a, b] n
        (r.1, .cmp f (r.2.1.getD 0 (.lit 0)) (r.2.1.getD 1 (.lit 0)), r.2.2)
      else nzCond C (.call f [a, b]) n
  | .call f [x], n =>
      if !C.user f && f == "iszero" then
        if condShape C x then
          let r := printCond C x n
          (r.1, .neg r.2.1, r.2.2)
        else
          let r := flatArgs C [x] n
          (r.1, .isz (r.2.1.getD 0 (.lit 0)), r.2.2)
      else nzCond C (.call f [x]) n
  | e, n => nzCond C e n

/-- A block that is a lowered `switch` prints without braces. -/
def startsSw : List CStmt → Bool
  | .letv [.sw] _ :: _ => true
  | _ => false

def wrap (ss : List CStmt) (l : List SStmt) : SStmt := if startsSw ss then .seq l else .block l

/-- Multiple assignment: `let (t.., ) = r; x = t; ..` (`Lowerer::stmt`). -/
def multiSet : List CVar → Nat → List SStmt
  | [], _ => []
  | x :: xs, k => .set (idOf x) (.atom (.var (.t k))) :: multiSet xs (k + 1)

/-- `t<k>, .., t<k + len - 1>` -/
def temps : Nat → Nat → List Ident
  | _, 0 => []
  | k, len + 1 => .t k :: temps (k + 1) len

mutual
/-- Print one Cairo-Core statement. -/
def printS (C : Cfg) : CStmt → PS → List SStmt × PS
  | .block ss, p =>
      let r := printL C ss (clr p)
      ([wrap ss r.1], clr r.2)
  | .letv xs none, p => (xs.map fun x => .zero (idOf x), clr p)
  | .letv xs (some e), p =>
      let r := flatE C e p.n
      if xs = [.sw] then
        (r.1 ++ [.let_ [.sw (r.2.2 + 1)] r.2.1], ⟨r.2.2 + 1, some (r.2.2 + 1), none⟩)
      else (r.1 ++ [.let_ (xs.map idOf) r.2.1], ⟨r.2.2, none, none⟩)
  | .assign xs e, p =>
      let r := flatE C e p.n
      if xs.length = 1 then
        (r.1 ++ [.set (idOf (xs.headD .sw)) r.2.1], ⟨r.2.2, none, none⟩)
      else
        (r.1 ++ [.let_ (temps (r.2.2 + 1) xs.length) r.2.1] ++ multiSet xs (r.2.2 + 1),
          ⟨r.2.2 + xs.length, none, none⟩)
  | .expr e, p =>
      let r := flatE C e p.n
      (r.1 ++ [.exec r.2.1], ⟨r.2.2, none, none⟩)
  | .ifNZ e t, p =>
      let c := printCond C e p.n
      let b := printS C t ⟨c.2.2, none, none⟩
      (c.1 ++ [.ifc c.2.1 b.1], clr b.2)
  | .ifZBrk e, p =>
      let c := printCond C e p.n
      (c.1 ++ [.brkUnless c.2.1], ⟨c.2.2, none, none⟩)
  | .ifEqSw v t e, p =>
      let b := printS C t (clr p)
      let d := printS C e ⟨b.2.n, p.sw, none⟩
      ([.ifEq (.sw (p.sw.getD 0)) v b.1 d.1], clr d.2)
  | .loop b, p =>
      let r := printS C b (clr p)
      ([.loop r.1], clr r.2)
  | .vloop b, p =>
      let r := printS C b ⟨p.n + 1, none, none⟩
      ([.vloop (.stop (p.n + 1)) r.1], ⟨r.2.n, none, some (p.n + 1)⟩)
  | .ifStopBrk, p => ([.ifStop (.stop (p.stop.getD 0))], clr p)
  | .brk, p => ([.brk], clr p)
  | .cont, p => ([.cont], clr p)
  | .brkv b, p => ([.brkv b], clr p)
  | .ret, p => ([.ret], clr p)
/-- Print a statement list, threading the counter. -/
def printL (C : Cfg) : List CStmt → PS → List SStmt × PS
  | [], p => ([], p)
  | s :: ss, p =>
      let a := printS C s p
      let b := printL C ss a.2
      (a.1 ++ b.1, b.2)
end

end Hyperdrive.Surface
