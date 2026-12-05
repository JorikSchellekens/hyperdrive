import Hyperdrive.Syntax

/-!
# Big-step semantics of Yul and Cairo-Core

Both languages share one expression semantics. Calls go to an `Oracle`: the
meaning of EVM builtins (the runtime library, which is in the trusted base
and tested against revm) and of user functions (see `Correct.lean`). The
world state `St` (memory, storage, logs, ...) and halting reasons `H`
(return, revert, stop, invalid) are abstract.
-/

namespace Hyperdrive

variable {St H : Type}

inductive Res (St H : Type) where
  | val (st : St) (vs : List Word)
  | halt (st : St) (h : H)

abbrev Oracle (St H : Type) := Name → List Word → St → Res St H → Prop

/-- What is being evaluated: one expression, or call arguments. -/
inductive Code where
  | one (e : Expr)
  | args (es : List Expr)

/-- Expression evaluation. Arguments are evaluated right to left, as in Yul. -/
inductive Ev (O : Oracle St H) (env : Name → Word) : St → Code → Res St H → Prop where
  | lit {st v} : Ev O env st (.one (.lit v)) (.val st [v])
  | var {st x} : Ev O env st (.one (.var x)) (.val st [env x])
  | call {st st1 f args vs r} :
      Ev O env st (.args args) (.val st1 vs) → O f vs st1 r → Ev O env st (.one (.call f args)) r
  | callHalt {st st1 f args h} :
      Ev O env st (.args args) (.halt st1 h) → Ev O env st (.one (.call f args)) (.halt st1 h)
  | nil {st} : Ev O env st (.args []) (.val st [])
  | cons {st st1 st2 e es vs v} :
      Ev O env st (.args es) (.val st1 vs) → Ev O env st1 (.one e) (.val st2 [v]) →
      Ev O env st (.args (e :: es)) (.val st2 (v :: vs))
  | haltTail {st st1 e es h} :
      Ev O env st (.args es) (.halt st1 h) → Ev O env st (.args (e :: es)) (.halt st1 h)
  | haltHead {st st1 st2 e es vs h} :
      Ev O env st (.args es) (.val st1 vs) → Ev O env st1 (.one e) (.halt st2 h) →
      Ev O env st (.args (e :: es)) (.halt st2 h)

/-- Simultaneous update `xs := vs`. -/
def upd {α : Type} [DecidableEq α] (env : α → Word) : List α → List Word → (α → Word)
  | x :: xs, v :: vs => fun z => if z = x then v else upd env xs vs z
  | _, _ => env

/-- The case a `switch` selects: the first matching case, else the default. -/
def select (v : Word) : List (Word × List Stmt) → Option (List Stmt) → Option (List Stmt)
  | [], d => d
  | (u, b) :: cs, d => if u = v then some b else select v cs d

/-! ## Yul -/

inductive OutY (St H : Type) where
  | normal (y : Name → Word) (st : St)
  | brk (y : Name → Word) (st : St)
  | cont (y : Name → Word) (st : St)
  | leave (y : Name → Word) (st : St)
  | halt (st : St) (h : H)

def OutY.abrupt : OutY St H → Prop
  | .normal .. => False
  | _ => True

/-- Leaves the enclosing function: `leave` or a halt. -/
def OutY.exit : OutY St H → Prop
  | .leave .. | .halt .. => True
  | _ => False

/-- Ends a loop body so that `post` runs next. -/
def OutY.next : OutY St H → (Name → Word) → St → Prop
  | .normal y st, y', st' | .cont y st, y', st' => y = y' ∧ st = st'
  | _, _, _ => False

inductive ExecY (O : Oracle St H) : (Name → Word) → St → Stmt → OutY St H → Prop where
  | blockNil {y st} : ExecY O y st (.block []) (.normal y st)
  | blockCons {y st y1 st1 s ss o} :
      ExecY O y st s (.normal y1 st1) → ExecY O y1 st1 (.block ss) o → ExecY O y st (.block (s :: ss)) o
  | blockAbrupt {y st s ss o} : ExecY O y st s o → o.abrupt → ExecY O y st (.block (s :: ss)) o
  | letSome {y st st1 xs e vs} :
      Ev O y st (.one e) (.val st1 vs) → xs.length = vs.length →
      ExecY O y st (.letv xs (some e)) (.normal (upd y xs vs) st1)
  | letNone {y st xs} : ExecY O y st (.letv xs none) (.normal (upd y xs (xs.map fun _ => 0)) st)
  | letHalt {y st st1 xs e h} :
      Ev O y st (.one e) (.halt st1 h) → ExecY O y st (.letv xs (some e)) (.halt st1 h)
  | assign {y st st1 xs e vs} :
      Ev O y st (.one e) (.val st1 vs) → xs.length = vs.length →
      ExecY O y st (.assign xs e) (.normal (upd y xs vs) st1)
  | assignHalt {y st st1 xs e h} :
      Ev O y st (.one e) (.halt st1 h) → ExecY O y st (.assign xs e) (.halt st1 h)
  | expr {y st st1 e} : Ev O y st (.one e) (.val st1 []) → ExecY O y st (.expr e) (.normal y st1)
  | exprHalt {y st st1 e h} : Ev O y st (.one e) (.halt st1 h) → ExecY O y st (.expr e) (.halt st1 h)
  | ifFalse {y st st1 c b} : Ev O y st (.one c) (.val st1 [0]) → ExecY O y st (.if_ c b) (.normal y st1)
  | ifTrue {y st st1 c b v o} :
      Ev O y st (.one c) (.val st1 [v]) → v ≠ 0 → ExecY O y st1 (.block b) o → ExecY O y st (.if_ c b) o
  | ifHalt {y st st1 c b h} : Ev O y st (.one c) (.halt st1 h) → ExecY O y st (.if_ c b) (.halt st1 h)
  | switchHit {y st st1 e cs d v b o} :
      Ev O y st (.one e) (.val st1 [v]) → select v cs d = some b → ExecY O y st1 (.block b) o →
      ExecY O y st (.switch e cs d) o
  | switchMiss {y st st1 e cs d v} :
      Ev O y st (.one e) (.val st1 [v]) → select v cs d = none → ExecY O y st (.switch e cs d) (.normal y st1)
  | switchHalt {y st st1 e cs d h} :
      Ev O y st (.one e) (.halt st1 h) → ExecY O y st (.switch e cs d) (.halt st1 h)
  | brk {y st} : ExecY O y st .brk (.brk y st)
  | cont {y st} : ExecY O y st .cont (.cont y st)
  | leave {y st} : ExecY O y st .leave (.leave y st)
  | for_ {y st y1 st1 init c post body o} :
      ExecY O y st (.block init) (.normal y1 st1) → ExecY O y1 st1 (.loop_ c post body) o →
      ExecY O y st (.for_ init c post body) o
  | forExit {y st init c post body o} :
      ExecY O y st (.block init) o → o.exit → ExecY O y st (.for_ init c post body) o
  | loopDone {y st st1 c post body} :
      Ev O y st (.one c) (.val st1 [0]) → ExecY O y st (.loop_ c post body) (.normal y st1)
  | loopHalt {y st st1 c post body h} :
      Ev O y st (.one c) (.halt st1 h) → ExecY O y st (.loop_ c post body) (.halt st1 h)
  | loopNext {y st st1 y2 st2 y3 st3 c post body v ob o} :
      Ev O y st (.one c) (.val st1 [v]) → v ≠ 0 → ExecY O y st1 (.block body) ob → ob.next y2 st2 →
      ExecY O y2 st2 (.block post) (.normal y3 st3) → ExecY O y3 st3 (.loop_ c post body) o →
      ExecY O y st (.loop_ c post body) o
  | loopBreak {y st st1 y2 st2 c post body v} :
      Ev O y st (.one c) (.val st1 [v]) → v ≠ 0 → ExecY O y st1 (.block body) (.brk y2 st2) →
      ExecY O y st (.loop_ c post body) (.normal y2 st2)
  | loopBodyExit {y st st1 c post body v o} :
      Ev O y st (.one c) (.val st1 [v]) → v ≠ 0 → ExecY O y st1 (.block body) o → o.exit →
      ExecY O y st (.loop_ c post body) o
  | loopPostExit {y st st1 y2 st2 c post body v ob o} :
      Ev O y st (.one c) (.val st1 [v]) → v ≠ 0 → ExecY O y st1 (.block body) ob → ob.next y2 st2 →
      ExecY O y2 st2 (.block post) o → o.exit → ExecY O y st (.loop_ c post body) o

/-! ## Cairo-Core -/

/-- Yul's view of a Cairo-Core environment. -/
def proj (c : CVar → Word) : Name → Word := fun x => c (.user x)

inductive OutC (St H : Type) where
  | normal (c : CVar → Word) (st : St)
  | brk (c : CVar → Word) (st : St)
  | cont (c : CVar → Word) (st : St)
  | brkv (b : Bool) (c : CVar → Word) (st : St)
  | ret (c : CVar → Word) (st : St)
  | halt (st : St) (h : H)

def OutC.abrupt : OutC St H → Prop
  | .normal .. => False
  | _ => True

def OutC.exit : OutC St H → Prop
  | .ret .. | .halt .. => True
  | _ => False

def boolWord (b : Bool) : Word := if b then 1 else 0

inductive ExecC (O : Oracle St H) : (CVar → Word) → St → CStmt → OutC St H → Prop where
  | blockNil {c st} : ExecC O c st (.block []) (.normal c st)
  | blockCons {c st c1 st1 s ss o} :
      ExecC O c st s (.normal c1 st1) → ExecC O c1 st1 (.block ss) o → ExecC O c st (.block (s :: ss)) o
  | blockAbrupt {c st s ss o} : ExecC O c st s o → o.abrupt → ExecC O c st (.block (s :: ss)) o
  | letSome {c st st1 xs e vs} :
      Ev O (proj c) st (.one e) (.val st1 vs) → xs.length = vs.length →
      ExecC O c st (.letv xs (some e)) (.normal (upd c xs vs) st1)
  | letNone {c st xs} : ExecC O c st (.letv xs none) (.normal (upd c xs (xs.map fun _ => 0)) st)
  | letHalt {c st st1 xs e h} :
      Ev O (proj c) st (.one e) (.halt st1 h) → ExecC O c st (.letv xs (some e)) (.halt st1 h)
  | assign {c st st1 xs e vs} :
      Ev O (proj c) st (.one e) (.val st1 vs) → xs.length = vs.length →
      ExecC O c st (.assign xs e) (.normal (upd c xs vs) st1)
  | assignHalt {c st st1 xs e h} :
      Ev O (proj c) st (.one e) (.halt st1 h) → ExecC O c st (.assign xs e) (.halt st1 h)
  | expr {c st st1 e} : Ev O (proj c) st (.one e) (.val st1 []) → ExecC O c st (.expr e) (.normal c st1)
  | exprHalt {c st st1 e h} : Ev O (proj c) st (.one e) (.halt st1 h) → ExecC O c st (.expr e) (.halt st1 h)
  | ifNZFalse {c st st1 e t} : Ev O (proj c) st (.one e) (.val st1 [0]) → ExecC O c st (.ifNZ e t) (.normal c st1)
  | ifNZTrue {c st st1 e t v o} :
      Ev O (proj c) st (.one e) (.val st1 [v]) → v ≠ 0 → ExecC O c st1 t o → ExecC O c st (.ifNZ e t) o
  | ifNZHalt {c st st1 e t h} : Ev O (proj c) st (.one e) (.halt st1 h) → ExecC O c st (.ifNZ e t) (.halt st1 h)
  | ifZBrkYes {c st st1 e} : Ev O (proj c) st (.one e) (.val st1 [0]) → ExecC O c st (.ifZBrk e) (.brk c st1)
  | ifZBrkNo {c st st1 e v} :
      Ev O (proj c) st (.one e) (.val st1 [v]) → v ≠ 0 → ExecC O c st (.ifZBrk e) (.normal c st1)
  | ifZBrkHalt {c st st1 e h} : Ev O (proj c) st (.one e) (.halt st1 h) → ExecC O c st (.ifZBrk e) (.halt st1 h)
  | ifEqYes {c st v t e o} : c .sw = v → ExecC O c st t o → ExecC O c st (.ifEqSw v t e) o
  | ifEqNo {c st v t e o} : c .sw ≠ v → ExecC O c st e o → ExecC O c st (.ifEqSw v t e) o
  | loopNext {c st c1 st1 b o} :
      ExecC O c st b (.normal c1 st1) → ExecC O c1 st1 (.loop b) o → ExecC O c st (.loop b) o
  | loopCont {c st c1 st1 b o} :
      ExecC O c st b (.cont c1 st1) → ExecC O c1 st1 (.loop b) o → ExecC O c st (.loop b) o
  | loopBrk {c st c1 st1 b} : ExecC O c st b (.brk c1 st1) → ExecC O c st (.loop b) (.normal c1 st1)
  | loopExit {c st b o} : ExecC O c st b o → o.exit → ExecC O c st (.loop b) o
  | vloopNext {c st c1 st1 b o} :
      ExecC O c st b (.normal c1 st1) → ExecC O c1 st1 (.vloop b) o → ExecC O c st (.vloop b) o
  | vloopVal {c st c1 st1 b v} :
      ExecC O c st b (.brkv v c1 st1) → ExecC O c st (.vloop b) (.normal (upd c1 [.stop] [boolWord v]) st1)
  | vloopExit {c st b o} : ExecC O c st b o → o.exit → ExecC O c st (.vloop b) o
  | stopYes {c st} : c .stop ≠ 0 → ExecC O c st .ifStopBrk (.brk c st)
  | stopNo {c st} : c .stop = 0 → ExecC O c st .ifStopBrk (.normal c st)
  | brk {c st} : ExecC O c st .brk (.brk c st)
  | cont {c st} : ExecC O c st .cont (.cont c st)
  | brkv {c st b} : ExecC O c st (.brkv b) (.brkv b c st)
  | ret {c st} : ExecC O c st .ret (.ret c st)

end Hyperdrive
