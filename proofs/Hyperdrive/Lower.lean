import Hyperdrive.Syntax

/-!
# The lowering, Yul to Cairo-Core

A Lean copy of `crates/hd-lower/src/lower.rs` (statement level). It is
syntax-directed: one Cairo-Core shape per Yul construct.

- `if c {b}`        -> `if c != 0 {b}`
- `switch e ...`    -> `let sw = e; if sw == v1 {..} else if ... else {default}`
- `for {i} c {p} {b}` -> `{ i; loop { if c == 0 {break;} b; p } }`; when `b`
  contains `continue`, `b` runs in `let stop: bool = loop { b; break false; };
  if stop { break; }` with `break` -> `break true` and `continue` -> `break false`.
- `leave` -> `return Ok(..)`; halting builtins are calls (the oracle).
-/

namespace Hyperdrive

mutual
/-- Does a loop body contain a `continue` of this loop (not of a nested one)? -/
def hasCont : Stmt → Bool
  | .cont => true
  | .block ss => hasContL ss
  | .if_ _ b => hasContL b
  | .switch _ cs d => hasContCases cs || hasContOpt d
  | _ => false
def hasContL : List Stmt → Bool
  | [] => false
  | s :: ss => hasCont s || hasContL ss
def hasContCases : List (Word × List Stmt) → Bool
  | [] => false
  | (_, b) :: cs => hasContL b || hasContCases cs
def hasContOpt : Option (List Stmt) → Bool
  | none => false
  | some b => hasContL b
end

/-- The Cairo-Core loop for `loop_ c post body`. `wrapped` is `hasContL body`;
`bodyW` / `bodyP` are the body lowered inside / outside the wrapper. -/
def mkLoop (c : Expr) (wrapped : Bool) (bodyW bodyP post : List CStmt) : CStmt :=
  if wrapped then
    .loop (.block (.ifZBrk c :: .vloop (.block (bodyW ++ [.brkv false])) :: .ifStopBrk :: post))
  else
    .loop (.block (.ifZBrk c :: (bodyP ++ post)))

mutual
/-- Lower a statement. `w`: inside a continue-wrapper loop. -/
def lowerS (w : Bool) : Stmt → CStmt
  | .block ss => .block (lowerL w ss)
  | .letv xs e => .letv (xs.map .user) e
  | .assign xs e => .assign (xs.map .user) e
  | .expr e => .expr e
  | .if_ c b => .ifNZ c (.block (lowerL w b))
  | .switch e cs d => .block [.letv [.sw] (some e), lowerCases w cs (lowerOpt w d)]
  | .for_ init c post body =>
      .block (lowerL w init ++ [mkLoop c (hasContL body) (lowerL true body) (lowerL false body) (lowerL false post)])
  | .loop_ c post body => mkLoop c (hasContL body) (lowerL true body) (lowerL false body) (lowerL false post)
  | .brk => if w then .brkv true else .brk
  | .cont => if w then .brkv false else .cont
  | .leave => .ret
def lowerL (w : Bool) : List Stmt → List CStmt
  | [] => []
  | s :: ss => lowerS w s :: lowerL w ss
def lowerCases (w : Bool) : List (Word × List Stmt) → CStmt → CStmt
  | [], dc => dc
  | (u, b) :: cs, dc => .ifEqSw u (.block (lowerL w b)) (lowerCases w cs dc)
def lowerOpt (w : Bool) : Option (List Stmt) → CStmt
  | none => .block []
  | some d => .block (lowerL w d)
end

end Hyperdrive
