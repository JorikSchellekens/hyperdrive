import Hyperdrive.Pipeline.Sim
import Hyperdrive.Pipeline.Fix
import Hyperdrive.Passes

/-!
# Memory forwarding, as a whole-program transformation

A Lean transcription of `crates/hd-lower/src/memfwd.rs` (`memfwdProg`) and
the proof that its output simulates its input (`memfwd_correct`).

The pass tracks facts "mload(o) reads the value of atom a" (a literal or a
variable) along Yul's control flow (M1-M4), across user calls by per-function
write summaries, into functions from the facts common to their call sites
(M5), rewrites slot hashes of known words (M6), names stored call results
(M7, `let t := e  mstore(o, t)`) and reads through `memoryguard`.

Memory is abstract (`Mem`): a byte array and a coverage predicate (the bytes
[o, o + 32) lie below msize, so `mload(o)` does not expand memory). A fact
at a state is `FactAt`: covered, and `Spec.mload` (Memory.lean's byte model)
reads the value. The builtins' memory behaviour is a set of named laws
(`Laws`); `concrete_mload`, `concrete_mstore`, `concrete_frame_mstore` and
`concrete_frame_mload` prove the mload/mstore laws for a concrete byte-array
memory with msize, so the abstraction is grounded.

Summaries (a post-fixed point, `summOK`) and entry facts (`entryOK`: every
recorded call site contains them) are computed, then checked; when a check
fails the pass falls back to "writes anything" and "no entry facts", so
correctness rests on the checks alone. The summary check always passes
(`summaries_eq`: the rounds reach a fixed point within their bound, and
`summaries_rust`: memfwd.rs's loop returns the same summaries); the entry
check passes whenever the entry iteration reaches a fixed point within its
bound (`entryOK_of_fix`, `entries_fix`). M7's fresh names are proved
fresh (`freshOK_freshName`).

Structure of the proof:
- `fwE_sim`: expressions (facts read, M1/M2/M6/memoryguard rewrites).
- `exec_frame`: the write analysis is sound (`block_writes`, summaries,
  surely-halting blocks).
- `m7_step`: M7.
- `stmt_sim`: statements, by induction on the original execution, for any
  facts and counter the pass may be in (joins, divergence, loops).
- `summaries_sound`, `memfwdWith_sim`: calls, by induction on call depth.
- `memfwd_correct`: the pass.
-/

namespace Hyperdrive.PipelineProof.MemFwd

open Hyperdrive

/-- 2^256 -/
abbrev W : Nat := 2 ^ 256

/-! ## The transcription -/

/-- The value side of a fact: a literal or a variable (memfwd.rs keeps an
`Expr` that is always one of these). -/
inductive Atom where
  | lit (v : Word)
  | var (x : Name)
  deriving DecidableEq

def Atom.expr : Atom → Expr
  | .lit v => .lit v
  | .var x => .var x

/-- Facts: literal offset -> atom (memfwd.rs `Facts`, a map; here a list
whose first entry for an offset is the one `lookup` returns). -/
abbrev Facts := List (Word × Atom)
abbrev Range := Word × Word
/-- Memory a statement or call may write: literal ranges [start, end), or
anything (`none`). -/
abbrev Writes := Option (List Range)
/-- Call sites recorded for M5: callee and the literal facts there. -/
abbrev Sites := List (Name × Facts)

def litE : Expr → Option Word
  | .lit v => some v
  | _ => none

/-- `join`: union, or anything past 32 ranges. -/
def joinW : Writes → Writes → Writes
  | _, none => none
  | none, some _ => none
  | some x, some y =>
    let z := y.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) x
    if z.length > 32 then none else some z

/-- `range`: [p, p + n) for literal p, n; `some none` when n = 0. -/
def rangeOf : Option Word → Option Word → Option (Option Range)
  | some p, some n => if n = 0 then some none else if p + n < W then some (some (p, p + n)) else none
  | _, _ => none

def toWrites : Option (Option Range) → Writes
  | none => none
  | some none => some []
  | some (some r) => some [r]

def haltNames : List Name := ["return", "revert", "stop", "invalid", "selfdestruct"]

/-- `no_mem_write`. -/
def noMemWrite (f : Name) : Bool :=
  [ "add", "sub", "mul", "div", "sdiv", "mod", "smod", "exp", "not", "lt", "gt", "slt", "sgt", "eq",
    "iszero", "and", "or", "xor", "byte", "shl", "shr", "sar", "addmod", "mulmod", "signextend",
    "clz", "keccak256", "pop", "mload", "msize", "sload", "sstore", "tload", "tstore",
    "calldataload", "calldatasize", "returndatasize", "codesize", "callvalue", "caller", "address",
    "origin", "timestamp", "number", "chainid", "coinbase", "gas", "gaslimit", "basefee",
    "gasprice", "blobbasefee", "blobhash", "blockhash", "selfbalance", "balance", "extcodesize", "log0", "log1",
    "log2", "log3", "log4", "return", "revert", "stop", "invalid", "selfdestruct", "memoryguard",
    "datasize", "dataoffset", "loadimmutable", "setimmutable", "linkersymbol", "create", "create2",
    "hd.slot_hash", "hd.slot_hash_words", "hd.slot_hash_word" ].contains f

/-- `builtin_writes`, from which arguments are literals (and their values). -/
def bwrites (f : Name) (a : List (Option Word)) : Writes :=
  match f, a with
  | "mstore", [some p, _] => if p + 32 < W then some [(p, p + 32)] else none
  | "mstore", [none, _] => none
  | "mstore8", [some p, _] => if p + 1 < W then some [(p, p + 1)] else none
  | "mstore8", [none, _] => none
  | "calldatacopy", [p, _, n] => toWrites (rangeOf p n)
  | "codecopy", [p, _, n] => toWrites (rangeOf p n)
  | "datacopy", [p, _, n] => toWrites (rangeOf p n)
  | "returndatacopy", [p, _, n] => toWrites (rangeOf p n)
  | "mcopy", [p, _, n] => toWrites (rangeOf p n)
  | "call", [_, _, _, _, _, p, n] => toWrites (rangeOf p n)
  | "staticcall", [_, _, _, _, p, n] => toWrites (rangeOf p n)
  | "delegatecall", [_, _, _, _, p, n] => toWrites (rangeOf p n)
  | f, _ => if noMemWrite f then some [] else none

/-- `overlaps`: [o, o + 32) (saturating) meets [s, e). -/
def overlaps (o : Word) (r : Range) : Bool := decide (o < r.2 ∧ r.1 < min (o + 32) (W - 1))

def kill : Writes → Facts → Facts
  | none, _ => []
  | some rs, F => F.filter (fun p => !rs.any (overlaps p.1))

def meet (F G : Facts) : Facts := F.filter (fun p => G.lookup p.1 == some p.2)

def isLitAtom : Atom → Bool
  | .lit _ => true
  | .var _ => false

def lits (F : Facts) : Facts := F.filter (fun p => isLitAtom p.2)

/-- `BTreeMap::insert`. -/
def ins (o : Word) (a : Atom) (F : Facts) : Facts := (o, a) :: F.filter (fun p => p.1 != o)

/-- Drop the facts about variables declared in a block that ends (M4). -/
def dropVars (ds : List Name) (F : Facts) : Facts :=
  F.filter (fun p => match p.2 with | .var x => !ds.contains x | .lit _ => true)

/-- What the pass needs to know about the program. -/
structure Ctx where
  /-- `writes.get(n).is_some()`: a user function. -/
  user : Name → Bool
  /-- Write summaries of user functions. -/
  S : Name → Writes
  /-- Functions whose entry facts come from their call sites. -/
  uniq : Name → Bool
  /-- Variables assigned anywhere in the function (or top-level code). -/
  A : List Name
  /-- The n-th fresh variable (M7). -/
  fresh : Nat → Name

structure RE where
  F : Facts
  e : Expr
  sites : Sites

structure RA where
  F : Facts
  es : List Expr
  sites : Sites

/-- M6 on rewritten arguments. -/
def slotHash (F : Facts) (f : Name) (args : List Expr) : Option Expr :=
  if f = "hd.slot_hash" then
    match args with
    | [p, l] =>
      match litE p, litE l with
      | some p, some l =>
        if l = 64 then
          if p + 32 < W then
            match F.lookup p, F.lookup (p + 32) with
            | some a, some b => some (.call "hd.slot_hash_words" [a.expr, b.expr])
            | _, _ => none
          else none
        else if l = 32 then
          match F.lookup p with
          | some a => some (.call "hd.slot_hash_word" [a.expr])
          | none => none
        else none
      | _, _ => none
    | _ => none
  else none

/-- M1 on rewritten arguments. -/
def mloadFwd (F : Facts) (f : Name) (args : List Expr) : Option Expr :=
  if f = "mload" then
    match args with
    | [a] =>
      match litE a with
      | some o => (F.lookup o).map Atom.expr
      | none => none
    | _ => none
  else none

/-- The stored value of `mstore(o, v)` as an atom (`memoryguard(x)` is x). -/
def storedAtom (A : List Name) : Expr → Option Atom
  | .call "memoryguard" [.lit x] => some (.lit x)
  | .lit x => some (.lit x)
  | .var x => if A.contains x then none else some (.var x)
  | _ => none

/-- The fact a store creates. -/
def mstoreFact (C : Ctx) (F : Facts) (f : Name) (args : List Expr) : Facts :=
  if f = "mstore" then
    match args with
    | [a0, a1] =>
      match litE a0 with
      | some o =>
        match storedAtom C.A a1 with
        | some a => ins o a F
        | none => F
      | none => F
    | _ => F
  else F

/-- A call, its arguments already rewritten (`Fw::expr` after the loop). -/
def fwCall (C : Ctx) (F : Facts) (f : Name) (args : List Expr) (s : Sites) : RE :=
  if C.user f then
    ⟨kill (C.S f) F, .call f args, s ++ (if C.uniq f then [(f, lits F)] else [])⟩
  else
    match slotHash F f args with
    | some e => ⟨F, e, s⟩
    | none =>
      match mloadFwd F f args with
      | some e => ⟨F, e, s⟩
      | none => ⟨mstoreFact C (kill (bwrites f (args.map litE)) F) f args, .call f args, s⟩

mutual
/-- `Fw::expr`: arguments right to left, then the call. -/
def fwE (C : Ctx) (F : Facts) : Expr → RE
  | .lit v => ⟨F, .lit v, []⟩
  | .var x => ⟨F, .var x, []⟩
  | .call f args =>
    let r := fwArgs C F args
    fwCall C r.F f r.es r.sites
def fwArgs (C : Ctx) (F : Facts) : List Expr → RA
  | [] => ⟨F, [], []⟩
  | a :: as =>
    let r := fwArgs C F as
    let r2 := fwE C r.F a
    ⟨r2.F, r2.e :: r.es, r.sites ++ r2.sites⟩
end

/-- `let xs := e`, and M1's fact for `let x := mload(o)`. -/
def letFact (C : Ctx) (F : Facts) (xs : List Name) (e : Expr) : Facts :=
  match xs, e with
  | [x], .call "mload" [a] =>
    match litE a with
    | some o => if C.A.contains x then F else ins o (.var x) F
    | none => F
  | _, _ => F

structure RS where
  F : Facts
  c : Nat
  sites : Sites
  s : Stmt

structure RL where
  oF : Option Facts
  c : Nat
  sites : Sites
  ss : List Stmt

def fwLet (C : Ctx) (F : Facts) (c : Nat) (xs : List Name) : Option Expr → RS
  | none => ⟨F, c, [], .letv xs none⟩
  | some e =>
    let r := fwE C F e
    ⟨letFact C r.F xs r.e, c, r.sites, .letv xs (some r.e)⟩

def isHaltCall : Expr → Bool
  | .call f _ => haltNames.contains f
  | _ => false

mutual
/-- `diverges`. -/
def diverges : Stmt → Bool
  | .brk | .cont | .leave => true
  | .expr e => isHaltCall e
  | .block ss => divergesL ss
  | _ => false
def divergesL : List Stmt → Bool
  | [] => false
  | s :: ss => diverges s || divergesL ss
end

/-- Variables a statement declares in its block. -/
def letsOf : Stmt → List Name
  | .letv xs _ => xs
  | _ => []

def declsOf : List Stmt → List Name
  | [] => []
  | s :: ss => letsOf s ++ declsOf ss

/-- M7: `mstore(o, e)`, o in {0, 32}, e a call. -/
def m7 : Stmt → Option (Expr × Expr)
  | .expr (.call "mstore" [a0, .call g gs]) =>
    if litE a0 = some 0 ∨ litE a0 = some 32 then some (a0, .call g gs) else none
  | _ => none

mutual
/-- Does a `break`, `continue` or `leave` occur anywhere (`escapes`)? -/
def esc : Stmt → Bool
  | .brk | .cont | .leave => true
  | .block ss => escL ss
  | .if_ _ b => escL b
  | .switch _ cs d => escCases cs || escOpt d
  | .for_ i _ p b => escL i || escL p || escL b
  | .loop_ _ p b => escL p || escL b
  | _ => false
def escL : List Stmt → Bool
  | [] => false
  | s :: ss => esc s || escL ss
def escCases : List (Word × List Stmt) → Bool
  | [] => false
  | (_, b) :: cs => escL b || escCases cs
def escOpt : Option (List Stmt) → Bool
  | none => false
  | some b => escL b
end

def haltStmt : Stmt → Bool
  | .expr e => isHaltCall e
  | _ => false

/-- `surely_halts`. -/
def surelyHalts (ss : List Stmt) : Bool := ss.any haltStmt && !escL ss

mutual
/-- `expr_writes`: arguments left to right, then the call. -/
def exprW (u : Name → Bool) (S : Name → Writes) : Expr → Writes → Writes
  | .call f args, acc => joinW (argsW u S args acc) (if u f then S f else bwrites f (args.map litE))
  | _, acc => acc
def argsW (u : Name → Bool) (S : Name → Writes) : List Expr → Writes → Writes
  | [], acc => acc
  | a :: as, acc => argsW u S as (exprW u S a acc)
end

mutual
/-- `block_writes`, statement by statement; a block that surely halts adds
nothing. -/
def stmtW (u : Name → Bool) (S : Name → Writes) : Stmt → Writes → Writes
  | .block ss, acc => if surelyHalts ss then acc else listW u S ss acc
  | .letv _ (some e), acc => exprW u S e acc
  | .letv _ none, acc => acc
  | .assign _ e, acc => exprW u S e acc
  | .expr e, acc => exprW u S e acc
  | .if_ c b, acc => if surelyHalts b then exprW u S c acc else listW u S b (exprW u S c acc)
  | .switch e cs d, acc => optW u S d (casesW u S cs (exprW u S e acc))
  | .for_ i c p b, acc =>
    let a1 := if surelyHalts i then acc else listW u S i acc
    let a2 := exprW u S c a1
    let a3 := if surelyHalts p then a2 else listW u S p a2
    if surelyHalts b then a3 else listW u S b a3
  | .loop_ c p b, acc =>
    let a2 := exprW u S c acc
    let a3 := if surelyHalts p then a2 else listW u S p a2
    if surelyHalts b then a3 else listW u S b a3
  | _, acc => acc
def listW (u : Name → Bool) (S : Name → Writes) : List Stmt → Writes → Writes
  | [], acc => acc
  | s :: ss, acc => listW u S ss (stmtW u S s acc)
def casesW (u : Name → Bool) (S : Name → Writes) : List (Word × List Stmt) → Writes → Writes
  | [], acc => acc
  | (_, b) :: cs, acc => casesW u S cs (if surelyHalts b then acc else listW u S b acc)
def optW (u : Name → Bool) (S : Name → Writes) : Option (List Stmt) → Writes → Writes
  | none, acc => acc
  | some b, acc => if surelyHalts b then acc else listW u S b acc
end

def blockW (u : Name → Bool) (S : Name → Writes) (ss : List Stmt) (acc : Writes) : Writes :=
  if surelyHalts ss then acc else listW u S ss acc

/-- The writes a loop kills at its head: cond, body, post (`Fw::stmt`, For). -/
def loopW (C : Ctx) (c : Expr) (post body : List Stmt) : Writes :=
  blockW C.user C.S post (blockW C.user C.S body (exprW C.user C.S c (some [])))

/-- The end of `Fw::block`: drop facts about the block's variables. -/
def blockOut (r : RL) : RL := ⟨r.oF.map (dropVars (declsOf r.ss)), r.c, r.sites, r.ss⟩

def meetOpt : Option Facts → Option Facts → Option Facts
  | some a, some o => some (meet a o)
  | none, o => o
  | a, none => a

structure RI where
  F : Facts
  c : Nat
  sites : Sites
  ss : List Stmt

structure RC where
  acc : Option Facts
  c : Nat
  sites : Sites
  cs : List (Word × List Stmt)

structure RD where
  acc : Option Facts
  c : Nat
  sites : Sites
  d : Option (List Stmt)

mutual
/-- `Fw::stmt`. -/
def fwS (C : Ctx) (F : Facts) (c : Nat) : Stmt → RS
  | .block ss =>
    let r := blockOut (fwL C F c ss)
    ⟨r.oF.getD [], r.c, r.sites, .block r.ss⟩
  | .letv xs e => fwLet C F c xs e
  | .assign xs e =>
    let r := fwE C F e
    ⟨r.F, c, r.sites, .assign xs r.e⟩
  | .expr e =>
    let r := fwE C F e
    ⟨r.F, c, r.sites, .expr r.e⟩
  | .if_ cnd b =>
    let r := fwE C F cnd
    let rb := blockOut (fwL C r.F c b)
    ⟨(match rb.oF with | some o => meet r.F o | none => r.F), rb.c, r.sites ++ rb.sites, .if_ r.e rb.ss⟩
  | .switch e cs d =>
    let r := fwE C F e
    let rc := fwCases C r.F c cs (if d.isNone then some r.F else none)
    let rd := fwDef C r.F rc.c d rc.acc
    ⟨rd.acc.getD [], rd.c, r.sites ++ rc.sites ++ rd.sites, .switch r.e rc.cs rd.d⟩
  | .for_ init cnd post body =>
    let ri := fwInit C F c init
    let H := kill (loopW C cnd post body) ri.F
    let rcnd := fwE C H cnd
    let rb := blockOut (fwL C H ri.c body)
    let rp := blockOut (fwL C H rb.c post)
    ⟨dropVars (declsOf ri.ss) H, rp.c, ri.sites ++ rcnd.sites ++ rb.sites ++ rp.sites,
      .for_ ri.ss rcnd.e rp.ss rb.ss⟩
  | .loop_ cnd post body =>
    let H := kill (loopW C cnd post body) F
    let rcnd := fwE C H cnd
    let rb := blockOut (fwL C H c body)
    let rp := blockOut (fwL C H rb.c post)
    ⟨H, rp.c, rcnd.sites ++ rb.sites ++ rp.sites, .loop_ rcnd.e rp.ss rb.ss⟩
  | .brk => ⟨F, c, [], .brk⟩
  | .cont => ⟨F, c, [], .cont⟩
  | .leave => ⟨F, c, [], .leave⟩
/-- The loop of `Fw::block`: M7, and code after a divergent statement kept
as it is. -/
def fwL (C : Ctx) (F : Facts) (c : Nat) : List Stmt → RL
  | [] => ⟨some F, c, [], []⟩
  | s :: ss =>
    match m7 s with
    | some (a0, a1) =>
      let t := C.fresh c
      let r1 := fwLet C F (c + 1) [t] (some a1)
      let r2 := fwE C r1.F (.call "mstore" [a0, .var t])
      let r := fwL C r2.F (c + 1) ss
      ⟨r.oF, r.c, r1.sites ++ r2.sites ++ r.sites, r1.s :: .expr r2.e :: r.ss⟩
    | none =>
      let r1 := fwS C F c s
      if diverges r1.s then ⟨none, r1.c, r1.sites, r1.s :: ss⟩
      else
        let r := fwL C r1.F r1.c ss
        ⟨r.oF, r.c, r1.sites ++ r.sites, r1.s :: r.ss⟩
/-- A `for` loop's init statements (`Fw::stmt` on each, in the loop's scope). -/
def fwInit (C : Ctx) (F : Facts) (c : Nat) : List Stmt → RI
  | [] => ⟨F, c, [], []⟩
  | s :: ss =>
    let r := fwS C F c s
    let r2 := fwInit C r.F r.c ss
    ⟨r2.F, r2.c, r.sites ++ r2.sites, r.s :: r2.ss⟩
def fwCases (C : Ctx) (F : Facts) (c : Nat) : List (Word × List Stmt) → Option Facts → RC
  | [], acc => ⟨acc, c, [], []⟩
  | (u, b) :: cs, acc =>
    let rb := blockOut (fwL C F c b)
    let r := fwCases C F rb.c cs (meetOpt acc rb.oF)
    ⟨r.acc, r.c, rb.sites ++ r.sites, (u, rb.ss) :: r.cs⟩
def fwDef (C : Ctx) (F : Facts) (c : Nat) : Option (List Stmt) → Option Facts → RD
  | none, acc => ⟨acc, c, [], none⟩
  | some d, acc =>
    let rb := blockOut (fwL C F c d)
    ⟨meetOpt acc rb.oF, rb.c, rb.sites, some rb.ss⟩
end

/-! ### The whole object (`forward_object`) -/

mutual
/-- `assigned_vars`. -/
def asgS : Stmt → List Name
  | .assign xs _ => xs
  | .block ss => asgL ss
  | .if_ _ b => asgL b
  | .for_ i _ p b => asgL i ++ asgL p ++ asgL b
  | .loop_ _ p b => asgL p ++ asgL b
  | .switch _ cs d => asgCases cs ++ asgOpt d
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
def callsE : Expr → List Name
  | .call f args => f :: callsEs args
  | _ => []
def callsEs : List Expr → List Name
  | [] => []
  | a :: as => callsE a ++ callsEs as
end

mutual
/-- `calls_in_block`. -/
def callsS : Stmt → List Name
  | .block ss => callsL ss
  | .letv _ (some e) => callsE e
  | .assign _ e => callsE e
  | .expr e => callsE e
  | .if_ c b => callsE c ++ callsL b
  | .switch e cs d => callsE e ++ callsCases cs ++ callsOpt d
  | .for_ i c p b => callsL i ++ callsE c ++ callsL p ++ callsL b
  | .loop_ c p b => callsE c ++ callsL p ++ callsL b
  | _ => []
def callsL : List Stmt → List Name
  | [] => []
  | s :: ss => callsS s ++ callsL ss
def callsCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => callsL b ++ callsCases cs
def callsOpt : Option (List Stmt) → List Name
  | none => []
  | some b => callsL b
end

def userOf (p : Program) (f : Name) : Bool := (p.fs f).isSome

/-- Every syntactic call, in the code and in every function body. -/
def allCalls (p : Program) : List Name := callsL p.code ++ (p.fns.map (fun q => callsL q.2.body)).flatten

/-- `unique`: called somewhere, and not from its own body. -/
def uniqOf (p : Program) (g : Name) : Bool :=
  (allCalls p).contains g &&
    match p.fs g with
    | some fd => !(callsL fd.body).contains g
    | none => true

def ctxOf (p : Program) (S : Name → Writes) (U : Name → Bool) (A : List Name) (fresh : Nat → Name) : Ctx :=
  ⟨userOf p, S, U, A, fresh⟩

/-- Rewrite the function bodies, each from its entry facts. -/
def fwFns (p : Program) (S : Name → Writes) (U : Name → Bool) (E : Name → Facts) (fresh : Nat → Name) :
    Nat → List (Name × FunDef) → Nat × Sites × List (Name × FunDef)
  | c, [] => (c, [], [])
  | c, (g, fd) :: rest =>
    let r := blockOut (fwL (ctxOf p S U (asgL fd.body) fresh) (E g) c fd.body)
    let rr := fwFns p S U E fresh r.c rest
    (rr.1, r.sites ++ rr.2.1, (g, { fd with body := r.ss }) :: rr.2.2)

/-- The pass with given summaries `S`, uniqueness `U` and entry facts `E`:
the rewritten program and every call site recorded. -/
def memfwdWith (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (U : Name → Bool) (E : Name → Facts)
    (p : Program) : Program × Sites :=
  let rc := blockOut (fwL (ctxOf p S U (asgL p.code) fresh) [] c0 p.code)
  let rf := fwFns p S U E fresh rc.c p.fns
  (⟨rc.ss, rf.2.2⟩, rc.sites ++ rf.2.1)

/-- `w1` is contained in `w2`. -/
def wle : Writes → Writes → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => x.all (fun r => y.contains r)

/-- One round of `summaries` (functions in order, each seeing the updates
before it). -/
def summRound (p : Program) (S : Name → Writes) : List (Name × FunDef) → (Name → Writes) × Bool
  | [] => (S, false)
  | (g, fd) :: rest =>
    let acc := blockW (userOf p) S fd.body (some [])
    if acc != S g then
      let j := joinW (S g) acc
      if j != S g then ((summRound p (fun h => if h = g then j else S h) rest).1, true)
      else summRound p S rest
    else summRound p S rest

def summIter (p : Program) : Nat → (Name → Writes) → (Name → Writes)
  | 0, S => S
  | k + 1, S =>
    let r := summRound p S p.fns
    if r.2 then summIter p k r.1 else r.1

/-- A post-fixed point: every body writes within its summary. -/
def summOK (p : Program) (S : Name → Writes) : Bool :=
  p.fns.all (fun q => wle (blockW (userOf p) S q.2.body (some [])) (S q.1))

/-- `summaries`: the fixed point of the rounds; if the check fails, every
function may write anything (never: `summaries_eq`). -/
def summaries (p : Program) : Name → Writes :=
  let S := summIter p (34 * (p.fns.length + 1)) (fun _ => some [])
  if summOK p S then S else fun _ => none

/-! ### The summary bound

Rust's `summaries` loops until a round changes nothing. `summaries_eq`:
within `33 * |fns| + 1` rounds a round changes nothing (a summary is at
most 32 ranges or `none`, and a change adds a range or makes it `none`), so
the check `summOK` always passes and the fallback never runs;
`summaries_rust`: Rust's loop with more fuel than that (memfwd.rs bounds it
by `34 * (|fns| + 1)` rounds) returns the same summaries. -/

/-- A summary's height: its number of ranges, 33 for `none`. -/
def wpot : Writes → Nat
  | none => 33
  | some l => l.length

/-- Summaries have at most 32 ranges. -/
def WInv (S : Name → Writes) : Prop := ∀ g l, S g = some l → l.length ≤ 32

theorem foldl_add_prefix : ∀ (y x : List Range),
    ∃ e, y.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) x = x ++ e
  | [], x => ⟨[], by simp⟩
  | r :: y, x => by
    simp only [List.foldl]
    split
    · exact foldl_add_prefix y x
    · obtain ⟨e, he⟩ := foldl_add_prefix y (x ++ [r])
      exact ⟨[r] ++ e, by rw [he, List.append_assoc]⟩

theorem foldl_add_mem : ∀ (y x : List Range), ∀ r ∈ y,
    r ∈ y.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) x
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: y, x, r, h => by
    simp only [List.foldl]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i hc
        obtain ⟨e, he⟩ := foldl_add_prefix y x
        rw [he]; exact List.mem_append_left _ (by simpa using hc)
      · obtain ⟨e, he⟩ := foldl_add_prefix y (x ++ [r])
        rw [he]; simp
    · split
      · exact foldl_add_mem y x r h
      · exact foldl_add_mem y _ r h

theorem joinW_inv (w a : Writes) : ∀ l, joinW w a = some l → l.length ≤ 32 := by
  intro l h
  cases a with
  | none => cases w <;> simp [joinW] at h
  | some y =>
    cases w with
    | none => simp [joinW] at h
    | some x =>
      simp only [joinW] at h
      split at h
      · cases h
      · cases h; omega

theorem joinW_ge (w a : Writes) (hw : ∀ l, w = some l → l.length ≤ 32) : wpot w ≤ wpot (joinW w a) := by
  cases a with
  | none => cases w with
    | none => simp [joinW, wpot]
    | some x => have := hw x rfl; simp only [joinW, wpot]; omega
  | some y =>
    cases w with
    | none => simp [joinW, wpot]
    | some x =>
      have := hw x rfl
      simp only [joinW]
      split
      · simp only [wpot]; omega
      · obtain ⟨e, he⟩ := foldl_add_prefix y x
        simp only [wpot, he, List.length_append]; omega

theorem joinW_gt (w a : Writes) (hw : ∀ l, w = some l → l.length ≤ 32) (hne : joinW w a ≠ w) :
    wpot w < wpot (joinW w a) := by
  cases a with
  | none => cases w with
    | none => simp [joinW] at hne
    | some x => have := hw x rfl; simp only [joinW, wpot]; omega
  | some y =>
    cases w with
    | none => simp [joinW] at hne
    | some x =>
      have := hw x rfl
      simp only [joinW] at hne ⊢
      split
      · simp only [wpot]; omega
      · rename_i hz
        simp only [hz, ↓reduceIte] at hne
        obtain ⟨e, he⟩ := foldl_add_prefix y x
        rw [he] at hne ⊢
        cases e with
        | nil => simp at hne
        | cons _ _ => simp only [wpot, List.length_append, List.length_cons]; omega

theorem wle_refl : ∀ w : Writes, wle w w = true
  | none => rfl
  | some x => by simp [wle]

theorem joinW_fix (w a : Writes) (h : joinW w a = w) : wle a w = true := by
  cases w with
  | none => cases a <;> rfl
  | some x =>
    cases a with
    | none => simp [joinW] at h
    | some y =>
      simp only [joinW] at h
      split at h
      · cases h
      · have heq := Option.some.inj h
        simp only [wle, List.all_eq_true, List.contains_iff_mem]
        intro r hr
        have := foldl_add_mem y x r hr
        rw [heq] at this
        simpa using this

theorem summRound_spec (p : Program) : ∀ (l : List (Name × FunDef)) (S : Name → Writes), WInv S →
    WInv (summRound p S l).1 ∧ (∀ h, wpot (S h) ≤ wpot ((summRound p S l).1 h)) ∧
    ((summRound p S l).2 = true → ∃ q ∈ l, wpot (S q.1) < wpot ((summRound p S l).1 q.1)) ∧
    ((summRound p S l).2 = false → (summRound p S l).1 = S ∧
      ∀ q ∈ l, wle (blockW (userOf p) S q.2.body (some [])) (S q.1) = true)
  | [], S, hS => by
    simp only [summRound]
    exact ⟨hS, fun _ => Nat.le_refl _, by simp, by simp⟩
  | (g, fd) :: rest, S, hS => by
    simp only [summRound]
    split
    · rename_i h1
      split
      · rename_i h2
        have hne : joinW (S g) (blockW (userOf p) S fd.body (some [])) ≠ S g := by simpa using h2
        let S1 : Name → Writes := fun h => if h = g then joinW (S g) (blockW (userOf p) S fd.body (some [])) else S h
        have hS1 : WInv S1 := by
          intro h l hl
          by_cases hh : h = g
          · simp only [S1, hh, ↓reduceIte] at hl; exact joinW_inv _ _ l hl
          · simp only [S1, hh, ↓reduceIte] at hl; exact hS h l hl
        have ge1 : ∀ h, wpot (S h) ≤ wpot (S1 h) := by
          intro h
          by_cases hh : h = g
          · subst hh; simp only [S1, ↓reduceIte]; exact joinW_ge _ _ (hS h)
          · simp only [S1, hh, ↓reduceIte]; exact Nat.le_refl _
        obtain ⟨i1, i2, _, _⟩ := summRound_spec p rest S1 hS1
        refine ⟨i1, fun h => Nat.le_trans (ge1 h) (i2 h), fun _ => ⟨(g, fd), List.mem_cons_self, ?_⟩,
          fun h => by cases h⟩
        have := joinW_gt _ _ (hS g) hne
        have h3 := i2 g
        simp only [S1, ↓reduceIte] at h3
        exact Nat.lt_of_lt_of_le this h3
      · rename_i h2
        have heq : joinW (S g) (blockW (userOf p) S fd.body (some [])) = S g := by simpa using h2
        obtain ⟨i1, i2, i3, i4⟩ := summRound_spec p rest S hS
        refine ⟨i1, i2, fun h => ?_, fun h => ⟨(i4 h).1, ?_⟩⟩
        · obtain ⟨q, hq, hlt⟩ := i3 h
          exact ⟨q, List.mem_cons_of_mem _ hq, hlt⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact joinW_fix _ _ heq
          · exact (i4 h).2 q hq
    · rename_i h1
      have heq : blockW (userOf p) S fd.body (some []) = S g := by simpa using h1
      obtain ⟨i1, i2, i3, i4⟩ := summRound_spec p rest S hS
      refine ⟨i1, i2, fun h => ?_, fun h => ⟨(i4 h).1, ?_⟩⟩
      · obtain ⟨q, hq, hlt⟩ := i3 h
        exact ⟨q, List.mem_cons_of_mem _ hq, hlt⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only; rw [heq]; exact wle_refl _
        · exact (i4 h).2 q hq

theorem summIter_loop (p : Program) : ∀ k S, summIter p k S = Fix.loop (fun S => summRound p S p.fns) k S
  | 0, _ => rfl
  | k + 1, S => by
    simp only [summIter, Fix.loop]
    split
    · exact summIter_loop p k _
    · rfl

theorem summ_stable (p : Program) :
    ∃ k, (summRound p (Fix.itr (fun S => (summRound p S p.fns).1) k (fun _ => some [])) p.fns).2 = false ∧
      ∀ fuel, 33 * p.fns.length < fuel →
        summIter p fuel (fun _ => some []) = Fix.itr (fun S => (summRound p S p.fns).1) k (fun _ => some []) := by
  obtain ⟨k, _, hk, hl⟩ := Fix.loop_stable_inv (fun S => summRound p S p.fns) WInv
    (fun S => Fix.sumL (fun q => wpot (S q.1)) p.fns) (33 * p.fns.length) (fun _ => some [])
    (fun _ l h => by cases h; simp)
    (fun S h => (summRound_spec p p.fns S h).1)
    (fun S h hf => ((summRound_spec p p.fns S h).2.2.2 hf).1)
    (fun S h hc => by
      obtain ⟨_, i2, i3, _⟩ := summRound_spec p p.fns S h
      exact Fix.sumL_lt p.fns (fun q _ => i2 q.1) (i3 hc))
    (fun S h => Fix.sumL_bound p.fns (fun q _ => by
      cases hq : S q.1 with
      | none => simp [wpot]
      | some l => have := h q.1 l hq; simp only [wpot]; omega))
  exact ⟨k, hk, fun fuel hf => by rw [summIter_loop]; exact hl fuel hf⟩

theorem summOK_of_stable (p : Program) (S : Name → Writes) (h : (summRound p S p.fns).2 = false) (hS : WInv S) :
    summOK p S = true := by
  have := ((summRound_spec p p.fns S hS).2.2.2 h).2
  simp only [summOK, List.all_eq_true]
  exact this

theorem itr_winv (p : Program) : ∀ k, WInv (Fix.itr (fun S => (summRound p S p.fns).1) k (fun _ => some []))
  | 0 => fun _ l h => by cases h; simp
  | k + 1 => (summRound_spec p p.fns _ (itr_winv p k)).1

/-- **The summary bound suffices.** The check after the rounds always
passes, so `summaries` is the iteration itself. -/
theorem summaries_eq (p : Program) :
    summaries p = summIter p (34 * (p.fns.length + 1)) (fun _ => some []) := by
  obtain ⟨k, hk, hl⟩ := summ_stable p
  have hf : 33 * p.fns.length < 34 * (p.fns.length + 1) := by omega
  have hok : summOK p (summIter p (34 * (p.fns.length + 1)) (fun _ => some [])) = true := by
    rw [hl _ hf]; exact summOK_of_stable p _ hk (itr_winv p k)
  unfold summaries
  simp only [hok, ↓reduceIte]

/-- **Rust's loop computes `summaries`.** memfwd.rs's `summaries`, rounds
until one changes nothing, returns the same summaries for any bound on its
rounds above `33 * |fns|`. -/
theorem summaries_rust (p : Program) (fuel : Nat) (hf : 33 * p.fns.length < fuel) :
    summIter p fuel (fun _ => some []) = summaries p := by
  obtain ⟨k, _, hl⟩ := summ_stable p
  rw [summaries_eq, hl fuel hf, hl _ (by omega)]

def meetAll : List Facts → Facts
  | [] => []
  | f :: fs => fs.foldl meet f

/-- One step of the entry facts: the facts common to every call site of a
unique function, when every one of them was reached. -/
def entryStep (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) (E : Name → Facts) :
    Name → Facts := fun g =>
  let at_ := ((memfwdWith fresh c0 S (uniqOf p) E p).2.filter (fun q => q.1 == g)).map (·.2)
  if uniqOf p g && at_.length == (allCalls p).count g && at_.length > 0 then lits (meetAll at_) else []

def entryIter (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) :
    Nat → (Name → Facts) → (Name → Facts)
  | 0, E => E
  | k + 1, E => entryIter fresh c0 S p k (entryStep fresh c0 S p E)

/-- Entry facts are valid: literal facts, empty for a function that is not
unique, and contained in the facts at every recorded call site. -/
def entryOK (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) (E : Name → Facts) : Bool :=
  (memfwdWith fresh c0 S (uniqOf p) E p).2.all (fun q => (E q.1).all (fun x => q.2.contains x)) &&
    p.fns.all (fun q => (E q.1).all (fun x => isLitAtom x.2) && (uniqOf p q.1 || (E q.1).isEmpty))

/-- M5: entry facts by iterating `entryStep` from none, `|fns| + 1` times
(memfwd.rs stops early at a fixed point, which every later round repeats:
`entryIter_fix`), kept if valid, else none. -/
def entries (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) : Name → Facts :=
  let E := entryIter fresh c0 S p (p.fns.length + 1) (fun _ => [])
  if entryOK fresh c0 S p E then E else fun _ => []

/-! ### Fresh names (M7) -/

def freshName (k : Nat) : Name := "_hd_w" ++ toString k

/-- The index of a name `_hd_w<digits>...`. -/
def parseFresh (n : Name) : Option Nat :=
  let l := n.toList
  if l.take 5 = "_hd_w".toList then
    let ds := (l.drop 5).takeWhile Char.isDigit
    if ds.isEmpty then none else some (Nat.ofDigitChars 10 ds 0)
  else none

mutual
def namesE : Expr → List Name
  | .lit _ => []
  | .var x => [x]
  | .call f args => f :: namesEs args
def namesEs : List Expr → List Name
  | [] => []
  | a :: as => namesE a ++ namesEs as
end

mutual
def namesS : Stmt → List Name
  | .block ss => namesL ss
  | .letv xs (some e) => xs ++ namesE e
  | .letv xs none => xs
  | .assign xs e => xs ++ namesE e
  | .expr e => namesE e
  | .if_ c b => namesE c ++ namesL b
  | .switch e cs d => namesE e ++ namesCases cs ++ namesOpt d
  | .for_ i c p b => namesL i ++ namesE c ++ namesL p ++ namesL b
  | .loop_ c p b => namesE c ++ namesL p ++ namesL b
  | _ => []
def namesL : List Stmt → List Name
  | [] => []
  | s :: ss => namesS s ++ namesL ss
def namesCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => namesL b ++ namesCases cs
def namesOpt : Option (List Stmt) → List Name
  | none => []
  | some b => namesL b
end

def namesP (p : Program) : List Name :=
  namesL p.code ++ (p.fns.map (fun q => q.1 :: q.2.params ++ q.2.rets ++ namesL q.2.body)).flatten

/-- The first fresh index: past every `_hd_w<k>` already in the object. -/
def freshStart (p : Program) : Nat :=
  match (namesP p).filterMap parseFresh with
  | [] => 0
  | k :: ks => ks.foldl max k + 1

/-- **The pass** (`forward_object`). -/
def memfwdProg (p : Program) : Program :=
  let c0 := freshStart p
  let S := summaries p
  (memfwdWith freshName c0 S (uniqOf p) (entries freshName c0 S p) p).1

/-! ## Semantics of facts -/

section Sem

variable {St H : Type}

/-- Abstract memory: the byte array and coverage (the bytes [o, o + 32) are
below msize, so reading them does not expand memory). -/
structure Mem (St : Type) where
  mem : St → Nat → Nat
  cov : St → Nat → Prop

/-- A fact at a state: `mload(o)` reads `v` without expanding memory. -/
def FactAt (M : Mem St) (st : St) (o v : Nat) : Prop :=
  M.cov st o ∧ MemoryProof.Spec.mload (M.mem st) o = v

def aval (y : Name → Word) : Atom → Word
  | .lit v => v
  | .var x => y x

theorem aval_expr {St H : Type} (O : Oracle St H) (y : Name → Word) (st : St) (a : Atom) :
    Ev O y st (.one a.expr) (.val st [aval y a]) := by
  cases a <;> simp only [Atom.expr, aval] <;> constructor

/-- Every fact holds, its variables read in `y`. -/
def Holds (M : Mem St) (y : Name → Word) (st : St) (F : Facts) : Prop :=
  ∀ o a, (o, a) ∈ F → FactAt M st o (aval y a)

/-- Every literal fact holds. -/
def HoldsL (M : Mem St) (st : St) (F : Facts) : Prop :=
  ∀ o v, (o, Atom.lit v) ∈ F → FactAt M st o v

/-- Argument literals agree with argument values. -/
inductive Consistent : List (Option Word) → List Word → Prop
  | nil : Consistent [] []
  | cons {a : Option Word} {v : Word} {la vs} : (a = none ∨ a = some v) → Consistent la vs →
      Consistent (a :: la) (v :: vs)

/-- Named laws of the builtins' memory behaviour (hypotheses on the builtin
oracle `B`; `concrete_laws` proves `mload`, `mstore` and `frame` for
`mstore`/`mload` in a byte-array model with msize).

- `mload`: `mload(o)` returns the word at o and covers it; it changes
  nothing when o is already covered.
- `mstore`: after `mstore(o, v)`, `mload(o)` reads v without expanding.
- `frame`: a builtin whose writes `bwrites` bounds (from its literal
  arguments) keeps every fact at an offset none of those ranges overlaps.
- `halt`: `return`, `revert`, `stop`, `invalid`, `selfdestruct` never
  return a value.
- `mguard`: `memoryguard(x)` is x.
- `slot64`, `slot32` (H-M6): `hd.slot_hash(p, 64)` with facts a at p and
  b at p + 32 has exactly the results of `hd.slot_hash_words(a, b)`, and
  `hd.slot_hash(p, 32)` with a at p those of `hd.slot_hash_word(a)`. -/
structure Laws (M : Mem St) (B : Oracle St H) : Prop where
  mload : ∀ o st r, B "mload" [o] st r →
    ∃ st' v, r = .val st' [v] ∧ FactAt M st' o v ∧ (M.cov st o → st' = st)
  mstore : ∀ o v st st' outs, B "mstore" [o, v] st (.val st' outs) → FactAt M st' o v
  frame : ∀ f la vs st st' outs ws, Consistent la vs → bwrites f la = some ws →
    B f vs st (.val st' outs) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt M st off v → FactAt M st' off v
  halt : ∀ f vs st st' outs, haltNames.contains f = true → ¬ B f vs st (.val st' outs)
  mguard : ∀ x st st' outs, B "memoryguard" [x] st (.val st' outs) → outs = [x]
  slot64 : ∀ p a b st r, FactAt M st p a → FactAt M st (p + 32) b →
    B "hd.slot_hash" [p, 64] st r → B "hd.slot_hash_words" [a, b] st r
  slot32 : ∀ p a st r, FactAt M st p a → B "hd.slot_hash" [p, 32] st r → B "hd.slot_hash_word" [a] st r

/-- Builtins the pass treats specially; a program must not define them. -/
def reserved : List Name :=
  ["mload", "mstore", "memoryguard", "hd.slot_hash", "hd.slot_hash_words", "hd.slot_hash_word",
    "return", "revert", "stop", "invalid", "selfdestruct"]

/-! ### List facts -/

theorem lookup_mem {F : Facts} {o : Word} {a : Atom} (h : F.lookup o = some a) : (o, a) ∈ F := by
  induction F with
  | nil => simp [List.lookup] at h
  | cons p F ih =>
    obtain ⟨k, b⟩ := p
    simp only [List.lookup] at h
    by_cases hk : o = k
    · subst hk; simp at h; subst h; simp
    · have : (o == k) = false := by simp [hk]
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem holds_sub {M : Mem St} {y : Name → Word} {st : St} {F G : Facts} (h : Holds M y st F)
    (hs : ∀ x ∈ G, x ∈ F) : Holds M y st G := fun o a hm => h o a (hs _ hm)

theorem mem_kill {w : Writes} {F : Facts} {x : Word × Atom} (h : x ∈ kill w F) : x ∈ F := by
  cases w with
  | none => simp [kill] at h
  | some rs => exact (List.mem_filter.1 h).1

theorem mem_kill_safe {rs : List Range} {F : Facts} {x : Word × Atom} (h : x ∈ kill (some rs) F) :
    ∀ r ∈ rs, overlaps x.1 r = false := by
  have := (List.mem_filter.1 h).2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  intro r hr
  simpa using this r hr

theorem mem_meet {F G : Facts} {x : Word × Atom} (h : x ∈ meet F G) : x ∈ F ∧ x ∈ G := by
  have h' := List.mem_filter.1 h
  refine ⟨h'.1, ?_⟩
  have : G.lookup x.1 = some x.2 := by simpa using h'.2
  exact lookup_mem this

theorem mem_lits {F : Facts} {x : Word × Atom} (h : x ∈ lits F) : x ∈ F ∧ isLitAtom x.2 = true :=
  List.mem_filter.1 h

theorem mem_ins {o : Word} {a : Atom} {F : Facts} {x : Word × Atom} (h : x ∈ ins o a F) :
    x = (o, a) ∨ x ∈ F := by
  simp only [ins, List.mem_cons] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.1 h).1

theorem mem_dropVars {ds : List Name} {F : Facts} {x : Word × Atom} (h : x ∈ dropVars ds F) :
    x ∈ F ∧ ∀ v, x.2 = .var v → v ∉ ds := by
  have h' := List.mem_filter.1 h
  refine ⟨h'.1, ?_⟩
  intro v hv
  have h2 := h'.2
  rw [hv] at h2
  simpa using h2

theorem kill_idem (w : Writes) (F : Facts) : kill w (kill w F) = kill w F := by
  cases w with
  | none => rfl
  | some rs => simp [kill, List.filter_filter]

/-! ### Writes -/

/-- No range of `w` overlaps the word at `off` (and `w` is not "anything"). -/
def Safe (off : Word) (w : Writes) : Prop := ∃ ws, w = some ws ∧ ∀ r ∈ ws, overlaps off r = false

theorem foldl_ins_mem (x y : List Range) :
    (∀ r ∈ x, r ∈ y.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) x) ∧
    (∀ r ∈ y, r ∈ y.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) x) := by
  induction y generalizing x with
  | nil => simp
  | cons b y ih =>
    simp only [List.foldl]
    have key : ∀ r ∈ x, r ∈ (if x.contains b then x else x ++ [b]) := by
      intro r hr; split <;> simp [hr]
    have kb : b ∈ (if x.contains b then x else x ++ [b]) := by
      split
      · rename_i h; simpa using h
      · simp
    obtain ⟨i1, i2⟩ := ih (if x.contains b then x else x ++ [b])
    refine ⟨fun r hr => i1 r (key r hr), fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact i1 _ kb
    · exact i2 r hr

theorem safe_join {off : Word} {a b : Writes} (h : Safe off (joinW a b)) : Safe off a ∧ Safe off b := by
  obtain ⟨ws, hw, hs⟩ := h
  cases a with
  | none => cases b <;> simp [joinW] at hw
  | some x =>
    cases b with
    | none => simp [joinW] at hw
    | some y =>
      simp only [joinW] at hw
      split at hw
      · simp at hw
      · simp only [Option.some.injEq] at hw
        subst hw
        obtain ⟨i1, i2⟩ := foldl_ins_mem x y
        exact ⟨⟨x, rfl, fun r hr => hs r (i1 r hr)⟩, ⟨y, rfl, fun r hr => hs r (i2 r hr)⟩⟩

mutual
/-- `off` is outside everything an expression may write. -/
def OkE (u : Name → Bool) (S : Name → Writes) (off : Word) : Expr → Prop
  | .call f args => OkEs u S off args ∧ Safe off (if u f then S f else bwrites f (args.map litE))
  | _ => True
def OkEs (u : Name → Bool) (S : Name → Writes) (off : Word) : List Expr → Prop
  | [] => True
  | a :: as => OkE u S off a ∧ OkEs u S off as
end

mutual
/-- `off` is outside everything a statement may write before a continuation
can see it. -/
def OkS (u : Name → Bool) (S : Name → Writes) (off : Word) : Stmt → Prop
  | .block ss => surelyHalts ss = true ∨ OkL u S off ss
  | .letv _ (some e) => OkE u S off e
  | .letv _ none => True
  | .assign _ e => OkE u S off e
  | .expr e => OkE u S off e
  | .if_ c b => OkE u S off c ∧ (surelyHalts b = true ∨ OkL u S off b)
  | .switch e cs d => OkE u S off e ∧ OkCases u S off cs ∧ OkOpt u S off d
  | .for_ i c p b => (surelyHalts i = true ∨ OkL u S off i) ∧ OkE u S off c ∧
      (surelyHalts p = true ∨ OkL u S off p) ∧ (surelyHalts b = true ∨ OkL u S off b)
  | .loop_ c p b => OkE u S off c ∧ (surelyHalts p = true ∨ OkL u S off p) ∧
      (surelyHalts b = true ∨ OkL u S off b)
  | _ => True
def OkL (u : Name → Bool) (S : Name → Writes) (off : Word) : List Stmt → Prop
  | [] => True
  | s :: ss => OkS u S off s ∧ OkL u S off ss
def OkCases (u : Name → Bool) (S : Name → Writes) (off : Word) : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => (surelyHalts b = true ∨ OkL u S off b) ∧ OkCases u S off cs
def OkOpt (u : Name → Bool) (S : Name → Writes) (off : Word) : Option (List Stmt) → Prop
  | none => True
  | some b => surelyHalts b = true ∨ OkL u S off b
end

mutual
theorem exprW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (e : Expr) (acc : Writes), Safe off (exprW u S e acc) → OkE u S off e ∧ Safe off acc
  | .lit _, acc, h => ⟨trivial, h⟩
  | .var _, acc, h => ⟨trivial, h⟩
  | .call f args, acc, h => by
    simp only [exprW] at h
    obtain ⟨h1, h2⟩ := safe_join h
    obtain ⟨h3, h4⟩ := argsW_safe u S off args acc h1
    exact ⟨⟨h3, h2⟩, h4⟩
theorem argsW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (es : List Expr) (acc : Writes), Safe off (argsW u S es acc) → OkEs u S off es ∧ Safe off acc
  | [], acc, h => ⟨trivial, h⟩
  | a :: as, acc, h => by
    simp only [argsW] at h
    obtain ⟨h1, h2⟩ := argsW_safe u S off as _ h
    obtain ⟨h3, h4⟩ := exprW_safe u S off a acc h2
    exact ⟨⟨h3, h1⟩, h4⟩
end

theorem ite_safe {u : Name → Bool} {S : Name → Writes} {off : Word} {ss : List Stmt} {acc : Writes}
    (hl : ∀ acc, Safe off (listW u S ss acc) → OkL u S off ss ∧ Safe off acc)
    (h : Safe off (if surelyHalts ss then acc else listW u S ss acc)) :
    (surelyHalts ss = true ∨ OkL u S off ss) ∧ Safe off acc := by
  by_cases hs : surelyHalts ss = true
  · rw [ite_eq_left hs] at h; exact ⟨Or.inl hs, h⟩
  · rw [ite_eq_right hs] at h
    obtain ⟨a, b⟩ := hl acc h
    exact ⟨Or.inr a, b⟩

mutual
theorem stmtW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (s : Stmt) (acc : Writes), Safe off (stmtW u S s acc) → OkS u S off s ∧ Safe off acc
  | .block ss, acc, h => by
    simp only [stmtW] at h
    exact ite_safe (listW_safe u S off ss) h
  | .letv _ (some e), acc, h => by simp only [stmtW] at h; exact exprW_safe u S off e acc h
  | .letv _ none, acc, h => ⟨trivial, h⟩
  | .assign _ e, acc, h => by simp only [stmtW] at h; exact exprW_safe u S off e acc h
  | .expr e, acc, h => by simp only [stmtW] at h; exact exprW_safe u S off e acc h
  | .if_ c b, acc, h => by
    simp only [stmtW] at h
    have h' : Safe off (if surelyHalts b then exprW u S c acc else listW u S b (exprW u S c acc)) := h
    by_cases hs : surelyHalts b = true
    · rw [ite_eq_left hs] at h'
      obtain ⟨h3, h4⟩ := exprW_safe u S off c acc h'
      exact ⟨⟨h3, Or.inl hs⟩, h4⟩
    · rw [ite_eq_right hs] at h'
      obtain ⟨h1, h2⟩ := listW_safe u S off b _ h'
      obtain ⟨h3, h4⟩ := exprW_safe u S off c acc h2
      exact ⟨⟨h3, Or.inr h1⟩, h4⟩
  | .switch e cs d, acc, h => by
    simp only [stmtW] at h
    obtain ⟨h1, h2⟩ := optW_safe u S off d _ h
    obtain ⟨h3, h4⟩ := casesW_safe u S off cs _ h2
    obtain ⟨h5, h6⟩ := exprW_safe u S off e acc h4
    exact ⟨⟨h5, h3, h1⟩, h6⟩
  | .for_ i c p b, acc, h => by
    simp only [stmtW] at h
    obtain ⟨h1, h2⟩ := ite_safe (listW_safe u S off b) h
    obtain ⟨h3, h4⟩ := ite_safe (listW_safe u S off p) h2
    obtain ⟨h5, h6⟩ := exprW_safe u S off c _ h4
    obtain ⟨h7, h8⟩ := ite_safe (listW_safe u S off i) h6
    exact ⟨⟨h7, h5, h3, h1⟩, h8⟩
  | .loop_ c p b, acc, h => by
    simp only [stmtW] at h
    obtain ⟨h1, h2⟩ := ite_safe (listW_safe u S off b) h
    obtain ⟨h3, h4⟩ := ite_safe (listW_safe u S off p) h2
    obtain ⟨h5, h6⟩ := exprW_safe u S off c _ h4
    exact ⟨⟨h5, h3, h1⟩, h6⟩
  | .brk, acc, h => ⟨trivial, h⟩
  | .cont, acc, h => ⟨trivial, h⟩
  | .leave, acc, h => ⟨trivial, h⟩
theorem listW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (ss : List Stmt) (acc : Writes), Safe off (listW u S ss acc) → OkL u S off ss ∧ Safe off acc
  | [], acc, h => ⟨trivial, h⟩
  | s :: ss, acc, h => by
    simp only [listW] at h
    obtain ⟨h1, h2⟩ := listW_safe u S off ss _ h
    obtain ⟨h3, h4⟩ := stmtW_safe u S off s acc h2
    exact ⟨⟨h3, h1⟩, h4⟩
theorem casesW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (cs : List (Word × List Stmt)) (acc : Writes), Safe off (casesW u S cs acc) →
      OkCases u S off cs ∧ Safe off acc
  | [], acc, h => ⟨trivial, h⟩
  | (_, b) :: cs, acc, h => by
    simp only [casesW] at h
    obtain ⟨h1, h2⟩ := casesW_safe u S off cs _ h
    obtain ⟨h3, h4⟩ := ite_safe (listW_safe u S off b) h2
    exact ⟨⟨h3, h1⟩, h4⟩
theorem optW_safe (u : Name → Bool) (S : Name → Writes) (off : Word) :
    ∀ (d : Option (List Stmt)) (acc : Writes), Safe off (optW u S d acc) → OkOpt u S off d ∧ Safe off acc
  | none, acc, h => ⟨trivial, h⟩
  | some b, acc, h => by
    simp only [optW] at h
    exact ite_safe (listW_safe u S off b) h
end

end Sem

/-! ## The write analysis is sound (`block_writes`, summaries) -/

section Frame

variable {St H : Type}

/-- The state of a non-halting outcome. -/
def stOf : OutY St H → Option St
  | .normal _ s | .brk _ s | .cont _ s | .leave _ s => some s
  | .halt _ _ => none

/-- What the frame argument needs of an oracle `O` (the original program's):
user calls write within their summaries, builtins are `B`. -/
structure FrameHyp (M : Mem St) (B O : Oracle St H) (fs : Name → Option FunDef) (u : Name → Bool)
    (S : Name → Writes) : Prop where
  user : ∀ f, u f = (fs f).isSome
  b : ∀ f vs st r, fs f = none → O f vs st r → B f vs st r
  uframe : ∀ f vs st st' outs ws, (fs f).isSome = true → S f = some ws → O f vs st (.val st' outs) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt M st off v → FactAt M st' off v
  reservedNone : ∀ f ∈ reserved, fs f = none

theorem consistent_args {O : Oracle St H} {y : Name → Word} :
    ∀ {es : List Expr} {st st' : St} {vs : List Word}, Ev O y st (.args es) (.val st' vs) →
      Consistent (es.map litE) vs
  | [], st, st', vs, h => by cases h; exact .nil
  | e :: es, st, st', vs, h => by
    cases h with
    | cons ht hh =>
      refine .cons ?_ (consistent_args ht)
      cases e with
      | lit l => cases hh; right; rfl
      | var x => left; rfl
      | call f a => left; rfl

theorem ev_frame {M : Mem St} {B O : Oracle St H} {fs : Name → Option FunDef} {u : Name → Bool}
    {S : Name → Writes} (L : Laws M B) (F : FrameHyp M B O fs u S) {off : Word} {y : Name → Word}
    {st : St} {k : Code} {r : Res St H} (h : Ev O y st k r) :
    ∀ st' vs, r = .val st' vs →
      (match k with | .one e => OkE u S off e | .args es => OkEs u S off es) →
      ∀ v, FactAt M st off v → FactAt M st' off v := by
  induction h with
  | lit => intro st' vs hr _ v hv; cases hr; exact hv
  | var => intro st' vs hr _ v hv; cases hr; exact hv
  | @call st st1 f args vs1 r ha ho iha =>
    intro st' vs hr hok v hv
    subst hr
    simp only [OkE] at hok
    have h1 := iha st1 vs1 rfl hok.1 v hv
    cases hf : fs f with
    | none =>
      have hu : u f = false := by rw [F.user, hf]; rfl
      rw [hu] at hok
      obtain ⟨ws, hw, hs⟩ := hok.2
      exact L.frame f _ vs1 st1 st' vs ws (consistent_args ha) (by simpa using hw) (F.b f _ _ _ hf ho)
        off v hs h1
    | some fd =>
      have hu : u f = true := by rw [F.user, hf]; rfl
      rw [hu] at hok
      obtain ⟨ws, hw, hs⟩ := hok.2
      exact F.uframe f vs1 st1 st' vs ws (by rw [hf]; rfl) (by simpa using hw) ho off v hs h1
  | callHalt => intro st' vs hr; cases hr
  | nil => intro st' vs hr _ v hv; cases hr; exact hv
  | cons _ _ ih1 ih2 =>
    intro st' vs hr hok v hv
    cases hr
    exact ih2 _ _ rfl hok.1 v (ih1 _ _ rfl hok.2 v hv)
  | haltTail => intro st' vs hr; cases hr
  | haltHead => intro st' vs hr; cases hr

theorem ev_frame1 {M : Mem St} {B O : Oracle St H} {fs : Name → Option FunDef} {u : Name → Bool}
    {S : Name → Writes} (L : Laws M B) (F : FrameHyp M B O fs u S) {off : Word} {y : Name → Word}
    {st st' : St} {e : Expr} {vs : List Word} (h : Ev O y st (.one e) (.val st' vs)) (hok : OkE u S off e)
    {v : Word} (hv : FactAt M st off v) : FactAt M st' off v :=
  ev_frame L F h st' vs rfl hok v hv

/-! ### Escapes and sure halts -/

theorem esc_block_cons {s : Stmt} {ss : List Stmt} (h : esc (.block (s :: ss)) = false) :
    esc s = false ∧ esc (.block ss) = false := by
  simp only [esc, escL, Bool.or_eq_false_iff] at h ⊢
  exact h

theorem select_esc {v : Word} :
    ∀ {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {b : List Stmt},
      select v cs d = some b → escCases cs = false → escOpt d = false → escL b = false
  | [], d, b, h, _, hd => by
    simp only [select] at h; subst h; simpa [escOpt] using hd
  | (u, b') :: cs, d, b, h, hc, hd => by
    simp only [select] at h
    simp only [escCases, Bool.or_eq_false_iff] at hc
    split at h
    · cases h; exact hc.1
    · exact select_esc h hc.2 hd

/-- Code without `break`, `continue` or `leave` ends normally or halts. -/
theorem noesc {O : Oracle St H} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY O y st s o) (he : esc s = false) : (∃ y' st', o = .normal y' st') ∨ (∃ st' h', o = .halt st' h') := by
  induction h with
  | blockNil => exact Or.inl ⟨_, _, rfl⟩
  | blockCons _ _ _ ih2 => exact ih2 (esc_block_cons he).2
  | blockAbrupt _ hab ih =>
    rcases ih (esc_block_cons he).1 with ⟨_, _, rfl⟩ | h
    · simp [OutY.abrupt] at hab
    · exact Or.inr h
  | letSome => exact Or.inl ⟨_, _, rfl⟩
  | letNone => exact Or.inl ⟨_, _, rfl⟩
  | letHalt => exact Or.inr ⟨_, _, rfl⟩
  | assign => exact Or.inl ⟨_, _, rfl⟩
  | assignHalt => exact Or.inr ⟨_, _, rfl⟩
  | expr => exact Or.inl ⟨_, _, rfl⟩
  | exprHalt => exact Or.inr ⟨_, _, rfl⟩
  | ifFalse => exact Or.inl ⟨_, _, rfl⟩
  | ifTrue _ _ _ ih => exact ih (by simpa [esc] using he)
  | ifHalt => exact Or.inr ⟨_, _, rfl⟩
  | switchHit _ hs _ ih =>
    simp only [esc, Bool.or_eq_false_iff] at he
    exact ih (by simpa [esc] using select_esc hs he.1 he.2)
  | switchMiss => exact Or.inl ⟨_, _, rfl⟩
  | switchHalt => exact Or.inr ⟨_, _, rfl⟩
  | brk => simp [esc] at he
  | cont => simp [esc] at he
  | leave => simp [esc] at he
  | for_ _ _ _ ih2 =>
    simp only [esc, Bool.or_eq_false_iff] at he
    exact ih2 (by simp [esc, he.1.2, he.2])
  | forExit _ hx ih =>
    simp only [esc, Bool.or_eq_false_iff] at he
    rcases ih (by simpa [esc] using he.1.1) with ⟨_, _, rfl⟩ | h
    · simp [OutY.exit] at hx
    · exact Or.inr h
  | loopDone => exact Or.inl ⟨_, _, rfl⟩
  | loopHalt => exact Or.inr ⟨_, _, rfl⟩
  | loopNext _ _ _ _ _ _ _ _ ih => exact ih he
  | loopBreak _ _ _ ih =>
    simp only [esc, Bool.or_eq_false_iff] at he
    rcases ih (by simpa [esc] using he.2) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | loopBodyExit _ _ _ hx ih =>
    simp only [esc, Bool.or_eq_false_iff] at he
    rcases ih (by simpa [esc] using he.2) with ⟨_, _, rfl⟩ | h
    · simp [OutY.exit] at hx
    · exact Or.inr h
  | loopPostExit _ _ _ _ _ hx _ ih =>
    simp only [esc, Bool.or_eq_false_iff] at he
    rcases ih (by simpa [esc] using he.1) with ⟨_, _, rfl⟩ | h
    · simp [OutY.exit] at hx
    · exact Or.inr h

/-- A block that ends normally ran every one of its statements normally. -/
theorem block_normal_all {O : Oracle St H} :
    ∀ {ss : List Stmt} {y : Name → Word} {st : St} {y' : Name → Word} {st' : St},
      ExecY O y st (.block ss) (.normal y' st') →
      ∀ s ∈ ss, ∃ y1 st1 y2 st2, ExecY O y1 st1 s (.normal y2 st2)
  | [], _, _, _, _, _, s, hs => by simp at hs
  | s0 :: ss, y, st, y', st', h, s, hs => by
    cases h with
    | blockCons h1 h2 =>
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨_, _, _, _, h1⟩
      · exact block_normal_all h2 s hs
    | blockAbrupt _ hab => simp [OutY.abrupt] at hab

/-- No halting builtin returns a value. -/
def NoHaltVal (O : Oracle St H) : Prop :=
  ∀ f vs st st' outs, haltNames.contains f = true → ¬ O f vs st (.val st' outs)

theorem noHaltVal_of {M : Mem St} {B O : Oracle St H} {fs : Name → Option FunDef}
    (L : Laws M B) (hr : ∀ f ∈ reserved, fs f = none) (hb : ∀ f vs st r, fs f = none → O f vs st r → B f vs st r) :
    NoHaltVal O := by
  intro f vs st st' outs hf ho
  have hres : f ∈ reserved := by
    simp only [haltNames, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hf
    simp only [reserved, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hf with h | h | h | h | h <;> simp [h]
  exact L.halt f vs st st' outs hf (hb f _ _ _ (hr f hres) ho)

theorem expr_halt_not_normal {O : Oracle St H} (hn : NoHaltVal O) {y : Name → Word} {st : St} {e : Expr}
    (he : isHaltCall e = true) {y' : Name → Word} {st' : St} : ¬ ExecY O y st (.expr e) (.normal y' st') := by
  intro h
  cases h with
  | expr hev =>
    cases e with
    | call f args =>
      cases hev with
      | call _ ho => exact hn f _ _ _ _ he ho
    | lit => simp [isHaltCall] at he
    | var => simp [isHaltCall] at he

/-- A block that surely halts halts. -/
theorem surely {O : Oracle St H} (hn : NoHaltVal O) {ss : List Stmt} (hs : surelyHalts ss = true)
    {y : Name → Word} {st : St} {o : OutY St H} (h : ExecY O y st (.block ss) o) :
    ∃ st' h', o = .halt st' h' := by
  simp only [surelyHalts, Bool.and_eq_true, Bool.not_eq_true'] at hs
  rcases noesc h (by simpa [esc] using hs.2) with ⟨y', st', rfl⟩ | h
  · exfalso
    obtain ⟨s, hm, hh⟩ := List.any_eq_true.1 hs.1
    obtain ⟨y1, st1, y2, st2, hx⟩ := block_normal_all h s hm
    cases s with
    | expr e => exact expr_halt_not_normal hn (by simpa [haltStmt] using hh) hx
    | _ => simp [haltStmt] at hh
  · exact h

theorem select_ok {u : Name → Bool} {S : Name → Writes} {off : Word} {v : Word} :
    ∀ {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {b : List Stmt},
      select v cs d = some b → OkCases u S off cs → OkOpt u S off d → surelyHalts b = true ∨ OkL u S off b
  | [], d, b, h, _, hd => by
    simp only [select] at h; subst h; exact hd
  | (u', b') :: cs, d, b, h, hc, hd => by
    simp only [select] at h
    split at h
    · cases h; exact hc.1
    · exact select_ok h hc.2 hd

/-- **Frame.** Code that does not halt keeps every fact at an offset outside
what the analysis says it may write. -/
theorem exec_frame {M : Mem St} {B O : Oracle St H} {fs : Name → Option FunDef} {u : Name → Bool}
    {S : Name → Writes} (L : Laws M B) (F : FrameHyp M B O fs u S) {off : Word} {y : Name → Word}
    {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    ∀ st', stOf o = some st' → OkS u S off s → ∀ v, FactAt M st off v → FactAt M st' off v := by
  have hn : NoHaltVal O := noHaltVal_of L F.reservedNone F.b
  induction h with
  | blockNil => intro st' ho _ v hv; cases ho; exact hv
  | @blockCons y st y1 st1 s ss o h1 h2 ih1 ih2 =>
    intro st' ho hok v hv
    rcases hok with hs | hok
    · obtain ⟨_, _, rfl⟩ := surely hn hs (.blockCons h1 h2); cases ho
    · exact ih2 st' ho (Or.inr hok.2) v (ih1 st1 rfl hok.1 v hv)
  | @blockAbrupt y st s ss o h1 hab ih =>
    intro st' ho hok v hv
    rcases hok with hs | hok
    · obtain ⟨_, _, rfl⟩ := surely hn hs (.blockAbrupt h1 hab); cases ho
    · exact ih st' ho hok.1 v hv
  | letSome he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok hv
  | letNone => intro st' ho _ v hv; cases ho; exact hv
  | letHalt => intro st' ho; cases ho
  | assign he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok hv
  | assignHalt => intro st' ho; cases ho
  | expr he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok hv
  | exprHalt => intro st' ho; cases ho
  | ifFalse he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok.1 hv
  | @ifTrue y st st1 c b v0 o he _ hb ih =>
    intro st' ho hok v hv
    exact ih st' ho hok.2 v (ev_frame1 L F he hok.1 hv)
  | ifHalt => intro st' ho; cases ho
  | switchHit he hs _ ih =>
    intro st' ho hok v hv
    exact ih st' ho (select_ok hs hok.2.1 hok.2.2) v (ev_frame1 L F he hok.1 hv)
  | switchMiss he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok.1 hv
  | switchHalt => intro st' ho; cases ho
  | brk => intro st' ho _ v hv; cases ho; exact hv
  | cont => intro st' ho _ v hv; cases ho; exact hv
  | leave => intro st' ho _ v hv; cases ho; exact hv
  | for_ _ _ ih1 ih2 =>
    intro st' ho hok v hv
    exact ih2 st' ho ⟨hok.2.1, hok.2.2.1, hok.2.2.2⟩ v (ih1 _ rfl hok.1 v hv)
  | forExit _ hx ih =>
    intro st' ho hok v hv
    exact ih st' ho hok.1 v hv
  | loopDone he => intro st' ho hok v hv; cases ho; exact ev_frame1 L F he hok.1 hv
  | loopHalt => intro st' ho; cases ho
  | @loopNext y st st1 y2 st2 y3 st3 c post body v0 ob o he _ hb hnx hp hl ihb ihp ihl =>
    intro st' ho hok v hv
    have h1 := ev_frame1 L F he hok.1 hv
    have h2 : FactAt M st2 off v := by
      cases ob with
      | normal y4 st4 =>
        simp only [OutY.next] at hnx; obtain ⟨rfl, rfl⟩ := hnx
        exact ihb _ rfl hok.2.2 v h1
      | cont y4 st4 =>
        simp only [OutY.next] at hnx; obtain ⟨rfl, rfl⟩ := hnx
        exact ihb _ rfl hok.2.2 v h1
      | _ => simp [OutY.next] at hnx
    exact ihl st' ho hok v (ihp _ rfl hok.2.1 v h2)
  | loopBreak he _ _ ihb =>
    intro st' ho hok v hv
    cases ho
    exact ihb _ rfl hok.2.2 v (ev_frame1 L F he hok.1 hv)
  | loopBodyExit he _ _ _ ihb =>
    intro st' ho hok v hv
    exact ihb st' ho hok.2.2 v (ev_frame1 L F he hok.1 hv)
  | @loopPostExit y st st1 y2 st2 c post body v0 ob o he _ hb hnx _ _ ihb ihp =>
    intro st' ho hok v hv
    have h1 := ev_frame1 L F he hok.1 hv
    have h2 : FactAt M st2 off v := by
      cases ob with
      | normal y4 st4 =>
        simp only [OutY.next] at hnx; obtain ⟨rfl, rfl⟩ := hnx
        exact ihb _ rfl hok.2.2 v h1
      | cont y4 st4 =>
        simp only [OutY.next] at hnx; obtain ⟨rfl, rfl⟩ := hnx
        exact ihb _ rfl hok.2.2 v h1
      | _ => simp [OutY.next] at hnx
    exact ihp st' ho hok.2.1 v h2

end Frame

/-! ## Simulation: expressions -/

section Main

variable {St H : Type}

/-- Names the pass may introduce (M7). -/
def Bad (C : Ctx) (c0 : Nat) (x : Name) : Prop := ∃ k, c0 ≤ k ∧ C.fresh k = x

/-- The rewritten program's environment agrees with the original on every
name the original can use. -/
def EnvR (C : Ctx) (c0 : Nat) (y y' : Name → Word) : Prop := ∀ x, ¬ Bad C c0 x → y' x = y x

/-- A variable that may appear in facts at counter `c`: in scope, never
assigned, or a fresh name already introduced. -/
def Prot (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) (x : Name) : Prop :=
  (x ∈ Γ ∧ x ∉ C.A ∧ ¬ Bad C c0 x) ∨ (∃ k, c0 ≤ k ∧ k < c ∧ x = C.fresh k)

/-- A variable a rewritten expression may read. -/
def Rdb (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) (x : Name) : Prop :=
  (x ∈ Γ ∧ ¬ Bad C c0 x) ∨ (∃ k, c0 ≤ k ∧ k < c ∧ x = C.fresh k)

def FInv (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) (F : Facts) : Prop :=
  ∀ o x, (o, Atom.var x) ∈ F → Prot C c0 Γ c x

def GoodΓ (C : Ctx) (c0 : Nat) (Γ : List Name) : Prop := ∀ x ∈ Γ, ¬ Bad C c0 x

def SitesOK (E : Name → Facts) (sites : Sites) : Prop := ∀ g G, (g, G) ∈ sites → ∀ x ∈ E g, x ∈ G

theorem sitesOK_app {E : Name → Facts} {a b : Sites} (h : SitesOK E (a ++ b)) : SitesOK E a ∧ SitesOK E b :=
  ⟨fun g G hm => h g G (List.mem_append_left _ hm), fun g G hm => h g G (List.mem_append_right _ hm)⟩

mutual
def varsE : Expr → List Name
  | .lit _ => []
  | .var x => [x]
  | .call _ args => varsEs args
def varsEs : List Expr → List Name
  | [] => []
  | a :: as => varsE a ++ varsEs as
end

def Rd (Γ : List Name) (e : Expr) : Prop := ∀ x ∈ varsE e, x ∈ Γ

/-- What the simulation needs of the two oracles: `O1` runs the original
program, `O2` the rewritten one; builtins are `B` on both sides, and a user
call of the original is matched when the callee's entry facts hold. -/
structure Orc (M : Mem St) (B O1 O2 : Oracle St H) (fs : Name → Option FunDef) (C : Ctx)
    (E : Name → Facts) : Prop where
  user : ∀ f, C.user f = (fs f).isSome
  b1 : ∀ f vs st r, fs f = none → O1 f vs st r → B f vs st r
  b2 : ∀ f vs st r, fs f = none → B f vs st r → O2 f vs st r
  b2' : ∀ f vs st r, fs f = none → O2 f vs st r → B f vs st r
  call : ∀ f vs st r, (fs f).isSome = true → O1 f vs st r → HoldsL M st (E f) → O2 f vs st r
  uframe : ∀ f vs st st' outs ws, (fs f).isSome = true → C.S f = some ws → O1 f vs st (.val st' outs) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt M st off v → FactAt M st' off v
  entryNU : ∀ f, (fs f).isSome = true → C.uniq f = false → E f = []
  reservedNone : ∀ f ∈ reserved, fs f = none

theorem Orc.frame {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (R : Orc M B O1 O2 fs C E) : FrameHyp M B O1 fs C.user C.S :=
  ⟨R.user, R.b1, R.uframe, R.reservedNone⟩

theorem not_user_of_reserved {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (R : Orc M B O1 O2 fs C E) {f : Name} (hf : f ∈ reserved) : C.user f = false := by
  rw [R.user, R.reservedNone f hf]; rfl

theorem lits2_eval {O : Oracle St H} {y : Name → Word} {st : St} {p l : Word} {r : Res St H}
    (h : Ev O y st (.args [.lit p, .lit l]) r) : r = .val st [p, l] :=
  PassesProof.lits_eval_det O y st [p, l] r h

theorem lit1_eval {O : Oracle St H} {y : Name → Word} {st : St} {o : Word} {r : Res St H}
    (h : Ev O y st (.args [.lit o]) r) : r = .val st [o] :=
  PassesProof.lits_eval_det O y st [o] r h

theorem atoms2_eval {O : Oracle St H} (y : Name → Word) (st : St) (a b : Atom) :
    Ev O y st (.args [a.expr, b.expr]) (.val st [aval y a, aval y b]) :=
  .cons (.cons .nil (aval_expr O y st b)) (aval_expr O y st a)

theorem slotHash_shape {F : Facts} {f : Name} {args : List Expr} {e : Expr} (h : slotHash F f args = some e) :
    f = "hd.slot_hash" ∧ ∃ p l, args = [.lit p, .lit l] ∧
      ((l = 64 ∧ p + 32 < W ∧ ∃ a b, F.lookup p = some a ∧ F.lookup (p + 32) = some b ∧
          e = .call "hd.slot_hash_words" [a.expr, b.expr]) ∨
       (l = 32 ∧ ∃ a, F.lookup p = some a ∧ e = .call "hd.slot_hash_word" [a.expr])) := by
  unfold slotHash at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    split at h
    · rename_i p0 l0
      cases p0 with
      | lit p =>
        cases l0 with
        | lit l =>
          simp only [litE] at h
          refine ⟨p, l, rfl, ?_⟩
          split at h
          · rename_i hl
            split at h
            · rename_i hw
              split at h
              · rename_i a b ha hb
                cases h; exact Or.inl ⟨hl, hw, a, b, ha, hb, rfl⟩
              · cases h
            · cases h
          · split at h
            · rename_i hl
              split at h
              · rename_i a ha
                cases h; exact Or.inr ⟨hl, a, ha, rfl⟩
              · cases h
            · cases h
        | var => simp [litE] at h
        | call => simp [litE] at h
      | var => simp [litE] at h
      | call => simp [litE] at h
    · cases h
  · cases h

theorem mloadFwd_shape {F : Facts} {f : Name} {args : List Expr} {e : Expr} (h : mloadFwd F f args = some e) :
    f = "mload" ∧ ∃ o a, args = [.lit o] ∧ F.lookup o = some a ∧ e = a.expr := by
  unfold mloadFwd at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    split at h
    · rename_i a0
      cases a0 with
      | lit o =>
        simp only [litE, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        exact ⟨o, a, rfl, ha, rfl⟩
      | var => simp [litE] at h
      | call => simp [litE] at h
    · cases h
  · cases h

theorem prot_rdb {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {x : Name} (h : Prot C c0 Γ c x) :
    Rdb C c0 Γ c x := by
  rcases h with ⟨h1, _, h3⟩ | h
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr h

theorem finv_sub {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {F G : Facts} (h : FInv C c0 Γ c F)
    (hs : ∀ x ∈ G, x ∈ F) : FInv C c0 Γ c G := fun o x hm => h o x (hs _ hm)

theorem vars_atom {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {F : Facts} (hF : FInv C c0 Γ c F)
    {o : Word} {a : Atom} (hm : (o, a) ∈ F) : ∀ x ∈ varsE a.expr, Rdb C c0 Γ c x := by
  cases a with
  | lit v => simp [Atom.expr, varsE]
  | var z =>
    intro x hx
    simp only [Atom.expr, varsE, List.mem_singleton] at hx
    subst hx
    exact prot_rdb (hF o _ hm)

/-- The value a store's atom records. -/
theorem storedAtom_val {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {y' : Name → Word} {st st' : St}
    {a1 : Expr} {v1 : Word} {a : Atom} (hs : storedAtom C.A a1 = some a)
    (he : Ev O2 y' st (.one a1) (.val st' [v1])) : v1 = aval y' a := by
  unfold storedAtom at hs
  split at hs
  · cases hs
    cases he with
    | call ha ho =>
      have := lits_eval_det' ha
      cases this
      obtain h := L.mguard _ _ _ _ (R.b2' _ _ _ _ (R.reservedNone _ (by simp [reserved])) ho)
      cases h; rfl
  · cases hs; cases he; rfl
  · split at hs
    · cases hs
    · cases hs; cases he; rfl
  · cases hs
where
  lits_eval_det' {st st1 : St} {x : Word} {vs : List Word} (h : Ev O2 y' st (.args [.lit x]) (.val st1 vs)) :
      vs = [x] := by
    have := lit1_eval h
    cases this; rfl

/-- Values of `mstore(a0, a1)`'s arguments. -/
theorem args2_eval {O : Oracle St H} {y : Name → Word} {st st1 : St} {a0 a1 : Expr} {o : Word} {vs : List Word}
    (h : Ev O y st (.args [a0, a1]) (.val st1 vs)) (ho : litE a0 = some o) :
    ∃ v1, vs = [o, v1] ∧ Ev O y st (.one a1) (.val st1 [v1]) := by
  cases a0 with
  | lit o' =>
    simp only [litE, Option.some.injEq] at ho
    subst ho
    cases h with
    | cons ht hh =>
      cases hh
      cases ht with
      | cons ht2 hh2 => cases ht2; exact ⟨_, rfl, hh2⟩
  | var => simp [litE] at ho
  | call => simp [litE] at ho

/-- The facts after a store. -/
theorem mstoreFact_holds {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {y' : Name → Word} {st0 st st' : St}
    {f : Name} {args : List Expr} {vs : List Word} {outs : List Word} {F2 : Facts}
    (hargs : Ev O2 y' st0 (.args args) (.val st vs)) (hb : B f vs st (.val st' outs))
    (hH : Holds M y' st' F2) : Holds M y' st' (mstoreFact C F2 f args) := by
  unfold mstoreFact
  split
  · rename_i hf
    subst hf
    split
    · rename_i a0 a1
      split
      · rename_i o ho
        split
        · rename_i a ha
          obtain ⟨v1, rfl, hv1⟩ := args2_eval hargs ho
          have hfa := L.mstore o v1 st st' outs hb
          intro o' a' hm
          rcases mem_ins hm with h | h
          · cases h
            rw [← storedAtom_val L R ha hv1]
            exact hfa
          · exact hH o' a' h
        · exact hH
      · exact hH
    · exact hH
  · exact hH

theorem mstoreFact_sub (C : Ctx) (F : Facts) (f : Name) (args : List Expr) :
    ∀ x ∈ mstoreFact C F f args, x ∈ F ∨ ∃ o a, x = (o, a) ∧ storedAtom C.A (args.getD 1 (.lit 0)) = some a := by
  intro x hx
  unfold mstoreFact at hx
  split at hx
  · split at hx
    · rename_i a0 a1
      split at hx
      · split at hx
        · rename_i a ha
          rcases mem_ins hx with h | h
          · exact Or.inr ⟨_, _, h, by simpa using ha⟩
          · exact Or.inl h
        · exact Or.inl hx
      · exact Or.inl hx
    · exact Or.inl hx
  · exact Or.inl hx

theorem storedAtom_prot {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {a1 : Expr} {x : Name}
    (ha : storedAtom C.A a1 = some (.var x)) (hr : ∀ z ∈ varsE a1, Rdb C c0 Γ c z) : Prot C c0 Γ c x := by
  unfold storedAtom at ha
  split at ha
  · cases ha
  · cases ha
  · rename_i z
    split at ha
    · cases ha
    · rename_i hz
      cases ha
      rcases hr x (by simp [varsE]) with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, by simpa using hz, h2⟩
      · exact Or.inr h
  · cases ha

theorem varsEs_getD {es : List Expr} {x : Name} (h : x ∈ varsE (es.getD 1 (.lit 0))) : x ∈ varsEs es := by
  match es, h with
  | [_], h => simp [varsE] at h
  | [], h => simp [varsE] at h
  | _ :: b :: rest, h =>
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h
    simp only [varsEs, List.mem_append]
    right; left; exact h

/-- Goal of the expression simulation. -/
def EGoal (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts) (y' : Name → Word)
    (Γ : List Name) (c : Nat) (st : St) : Code → Res St H → Prop
  | .one e, r => ∀ F, Rd Γ e → FInv C c0 Γ c F → Holds M y' st F → SitesOK E (fwE C F e).sites →
      Ev O2 y' st (.one (fwE C F e).e) r ∧ FInv C c0 Γ c (fwE C F e).F ∧
      (∀ x ∈ varsE (fwE C F e).e, Rdb C c0 Γ c x) ∧
      (∀ st' vs, r = .val st' vs → Holds M y' st' (fwE C F e).F)
  | .args es, r => ∀ F, (∀ x ∈ varsEs es, x ∈ Γ) → FInv C c0 Γ c F → Holds M y' st F →
      SitesOK E (fwArgs C F es).sites →
      Ev O2 y' st (.args (fwArgs C F es).es) r ∧ FInv C c0 Γ c (fwArgs C F es).F ∧
      (∀ x ∈ varsEs (fwArgs C F es).es, Rdb C c0 Γ c x) ∧
      (∀ st' vs, r = .val st' vs → Holds M y' st' (fwArgs C F es).F)

/-- A call whose arguments are rewritten. -/
theorem fwCall_sim {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat} {y' : Name → Word}
    {Γ : List Name} {c : Nat} {st st1 : St} {f : Name} {args : List Expr} {F1 : Facts} {s : Sites}
    {vs : List Word} {r : Res St H}
    (hargs : Ev O2 y' st (.args args) (.val st1 vs)) (horig : O1 f vs st1 r)
    (hH : Holds M y' st1 F1) (hFI : FInv C c0 Γ c F1) (hrd : ∀ x ∈ varsEs args, Rdb C c0 Γ c x)
    (hS : SitesOK E (fwCall C F1 f args s).sites) :
    Ev O2 y' st (.one (fwCall C F1 f args s).e) r ∧ FInv C c0 Γ c (fwCall C F1 f args s).F ∧
      (∀ x ∈ varsE (fwCall C F1 f args s).e, Rdb C c0 Γ c x) ∧
      (∀ st' vs', r = .val st' vs' → Holds M y' st' (fwCall C F1 f args s).F) := by
  unfold fwCall at hS ⊢
  by_cases hu : C.user f = true
  · simp only [hu, ite_true] at hS ⊢
    have hfs : (fs f).isSome = true := by rw [← R.user]; exact hu
    refine ⟨.call hargs (R.call f vs st1 r hfs horig ?_), finv_sub hFI (fun x hx => mem_kill hx),
      by simpa [varsE] using hrd, ?_⟩
    · intro o v hm
      cases hq : C.uniq f
      · rw [R.entryNU f hfs hq] at hm; simp at hm
      · rw [hq] at hS
        have := (sitesOK_app hS).2 f (lits F1) (by simp) _ hm
        exact hH o _ (mem_lits this).1
    · intro st' vs' hr o a hm
      subst hr
      cases hw : C.S f with
      | none => rw [hw] at hm; simp [kill] at hm
      | some ws =>
        rw [hw] at hm
        exact R.uframe f vs st1 st' vs' ws hfs hw horig o _ (mem_kill_safe hm) (hH o a (mem_kill hm))
  · have hu' : C.user f = false := by simpa using hu
    have hfs : fs f = none := by
      have := R.user f; rw [hu'] at this
      cases h : fs f with
      | none => rfl
      | some _ => rw [h] at this; cases this
    simp only [hu', Bool.false_eq_true, ite_false] at hS ⊢
    cases hsh : slotHash F1 f args with
    | some e =>
      simp only []
      obtain ⟨rfl, p, l, rfl, hc⟩ := slotHash_shape hsh
      have hst := lits2_eval hargs
      injection hst with h1 h2; subst h2; subst h1
      have hb := R.b1 _ _ _ _ hfs horig
      refine ⟨?_, hFI, ?_, ?_⟩
      · rcases hc with ⟨rfl, _, a, b, ha, hb', rfl⟩ | ⟨rfl, a, ha, rfl⟩
        · have h1 := L.slot64 p (aval y' a) (aval y' b) st1 r (hH _ _ (lookup_mem ha)) (hH _ _ (lookup_mem hb')) hb
          exact .call (atoms2_eval y' st1 a b) (R.b2 _ _ _ _ (R.reservedNone _ (by simp [reserved])) h1)
        · have h1 := L.slot32 p (aval y' a) st1 r (hH _ _ (lookup_mem ha)) hb
          exact .call (.cons .nil (aval_expr O2 y' st1 a))
            (R.b2 _ _ _ _ (R.reservedNone _ (by simp [reserved])) h1)
      · rcases hc with ⟨rfl, _, a, b, ha, hb', rfl⟩ | ⟨rfl, a, ha, rfl⟩
        · intro x hx
          simp only [varsE, varsEs, List.append_nil, List.mem_append] at hx
          rcases hx with hx | hx
          · exact vars_atom hFI (lookup_mem ha) x hx
          · exact vars_atom hFI (lookup_mem hb') x hx
        · intro x hx
          simp only [varsE, varsEs, List.append_nil] at hx
          exact vars_atom hFI (lookup_mem ha) x hx
      · intro st' vs' hr o a hm
        subst hr
        exact L.frame _ [some p, some l] [p, l] st1 st' vs' [] (.cons (Or.inr rfl) (.cons (Or.inr rfl) .nil))
          (by simp [bwrites, noMemWrite]) hb o _ (by simp) (hH o a hm)
    | none =>
      simp only []
      cases hml : mloadFwd F1 f args with
      | some e =>
        simp only []
        obtain ⟨rfl, o, a, rfl, ha, rfl⟩ := mloadFwd_shape hml
        have hst := lit1_eval hargs
        injection hst with h1 h2; subst h2; subst h1
        obtain ⟨st'', v, hr, hfa, hcov⟩ := L.mload o st1 r (R.b1 _ _ _ _ hfs horig)
        have hf0 := hH _ _ (lookup_mem ha)
        have := (hcov hf0.1).symm
        subst this
        have hv : v = aval y' a := by rw [← hfa.2, hf0.2]
        subst hv hr
        refine ⟨aval_expr O2 y' st1 a, hFI, vars_atom hFI (lookup_mem ha), ?_⟩
        intro st' vs' hr
        cases hr
        exact hH
      | none =>
        simp only []
        refine ⟨.call hargs (R.b2 _ _ _ _ hfs (R.b1 _ _ _ _ hfs horig)), ?_, by simpa [varsE] using hrd, ?_⟩
        · intro o x hm
          rcases mstoreFact_sub C _ f args _ hm with h | ⟨o', a', he, ha⟩
          · exact hFI o x (mem_kill h)
          · cases he
            exact storedAtom_prot ha (fun z hz => hrd z (varsEs_getD hz))
        · intro st' vs' hr
          subst hr
          have hb := R.b1 _ _ _ _ hfs horig
          apply mstoreFact_holds L R hargs hb
          intro o a hm
          cases hw : bwrites f (args.map litE) with
          | none => rw [hw] at hm; simp [kill] at hm
          | some ws =>
            rw [hw] at hm
            exact L.frame f _ vs st1 st' vs' ws (consistent_args hargs) hw hb o _ (mem_kill_safe hm)
              (hH o a (mem_kill hm))

end Main

section Syn

variable {St H : Type}

theorem fwCall_sites (C : Ctx) (F : Facts) (f : Name) (args : List Expr) (s : Sites) :
    ∃ t, (fwCall C F f args s).sites = s ++ t := by
  unfold fwCall
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨[], by simp⟩
    · split
      · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩

theorem sitesOK_app_call {E : Name → Facts} {C : Ctx} {F : Facts} {f : Name} {args : List Expr} {s : Sites}
    (h : SitesOK E (fwCall C F f args s).sites) : SitesOK E s := by
  obtain ⟨t, ht⟩ := fwCall_sites C F f args s
  rw [ht] at h
  exact (sitesOK_app h).1

/-- The facts and variables of a rewritten call are well formed. -/
theorem fwCall_syn {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {F1 : Facts} {f : Name}
    {args : List Expr} {s : Sites} (hFI : FInv C c0 Γ c F1) (hrd : ∀ x ∈ varsEs args, Rdb C c0 Γ c x) :
    FInv C c0 Γ c (fwCall C F1 f args s).F ∧ ∀ x ∈ varsE (fwCall C F1 f args s).e, Rdb C c0 Γ c x := by
  unfold fwCall
  split
  · exact ⟨finv_sub hFI (fun x hx => mem_kill hx), by simpa [varsE] using hrd⟩
  · split
    · rename_i e hsh
      obtain ⟨_, p, l, rfl, hc⟩ := slotHash_shape hsh
      refine ⟨hFI, ?_⟩
      rcases hc with ⟨rfl, _, a, b, ha, hb', rfl⟩ | ⟨rfl, a, ha, rfl⟩
      · intro x hx
        simp only [varsE, varsEs, List.append_nil, List.mem_append] at hx
        rcases hx with hx | hx
        · exact vars_atom hFI (lookup_mem ha) x hx
        · exact vars_atom hFI (lookup_mem hb') x hx
      · intro x hx
        simp only [varsE, varsEs, List.append_nil] at hx
        exact vars_atom hFI (lookup_mem ha) x hx
    · split
      · rename_i e hml
        obtain ⟨_, o, a, rfl, ha, rfl⟩ := mloadFwd_shape hml
        exact ⟨hFI, vars_atom hFI (lookup_mem ha)⟩
      · refine ⟨?_, by simpa [varsE] using hrd⟩
        intro o x hm
        rcases mstoreFact_sub C _ f args _ hm with h | ⟨o', a', he, ha⟩
        · exact hFI o x (mem_kill h)
        · cases he
          exact storedAtom_prot ha (fun z hz => hrd z (varsEs_getD hz))

mutual
theorem fwE_syn (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) :
    ∀ (e : Expr) (F : Facts), FInv C c0 Γ c F → (∀ x ∈ varsE e, Rdb C c0 Γ c x) →
      FInv C c0 Γ c (fwE C F e).F ∧ ∀ x ∈ varsE (fwE C F e).e, Rdb C c0 Γ c x
  | .lit _, F, hF, _ => ⟨hF, by simp [fwE, varsE]⟩
  | .var _, F, hF, hv => ⟨hF, by simpa [fwE] using hv⟩
  | .call f args, F, hF, hv => by
    simp only [fwE]
    obtain ⟨h1, h2⟩ := fwArgs_syn C c0 Γ c args F hF (by simpa [varsE] using hv)
    exact fwCall_syn h1 h2
theorem fwArgs_syn (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) :
    ∀ (es : List Expr) (F : Facts), FInv C c0 Γ c F → (∀ x ∈ varsEs es, Rdb C c0 Γ c x) →
      FInv C c0 Γ c (fwArgs C F es).F ∧ ∀ x ∈ varsEs (fwArgs C F es).es, Rdb C c0 Γ c x
  | [], F, hF, _ => ⟨hF, by simp [fwArgs, varsEs]⟩
  | a :: as, F, hF, hv => by
    simp only [fwArgs]
    obtain ⟨h1, h2⟩ := fwArgs_syn C c0 Γ c as F hF (fun x hx => hv x (by simp [varsEs, hx]))
    obtain ⟨h3, h4⟩ := fwE_syn C c0 Γ c a _ h1 (fun x hx => hv x (by simp [varsEs, hx]))
    refine ⟨h3, ?_⟩
    intro x hx
    simp only [varsEs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h4 x hx
    · exact h2 x hx
end

/-- A call whose rewritten arguments halt halts the same way. -/
theorem fwCall_halt {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (R : Orc M B O1 O2 fs C E) {c0 : Nat} {y' : Name → Word}
    {Γ : List Name} {c : Nat} {st st1 : St} {f : Name} {args : List Expr} {F1 : Facts} {s : Sites}
    {hh : H} (hargs : Ev O2 y' st (.args args) (.halt st1 hh))
    (hFI : FInv C c0 Γ c F1) (hrd : ∀ x ∈ varsEs args, Rdb C c0 Γ c x) :
    Ev O2 y' st (.one (fwCall C F1 f args s).e) (.halt st1 hh) ∧ FInv C c0 Γ c (fwCall C F1 f args s).F ∧
      (∀ x ∈ varsE (fwCall C F1 f args s).e, Rdb C c0 Γ c x) ∧
      (∀ st' vs', (Res.halt st1 hh : Res St H) = .val st' vs' → Holds M y' st' (fwCall C F1 f args s).F) := by
  obtain ⟨h1, h2⟩ := fwCall_syn (s := s) (f := f) hFI hrd
  refine ⟨?_, h1, h2, fun _ _ hr => by cases hr⟩
  unfold fwCall
  split
  · exact .callHalt hargs
  · split
    · rename_i e hsh
      obtain ⟨_, p, l, rfl, _⟩ := slotHash_shape hsh
      cases lits2_eval hargs
    · split
      · rename_i e hml
        obtain ⟨_, o, a, rfl, _, _⟩ := mloadFwd_shape hml
        cases lit1_eval hargs
      · exact .callHalt hargs

theorem fwE_finv {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} (F : Facts) (e : Expr)
    (hF : FInv C c0 Γ c F) (hv : ∀ x ∈ varsE e, Rdb C c0 Γ c x) : FInv C c0 Γ c (fwE C F e).F :=
  (fwE_syn C c0 Γ c e F hF hv).1

theorem fwE_vars {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} (F : Facts) (e : Expr)
    (hF : FInv C c0 Γ c F) (hv : ∀ x ∈ varsE e, Rdb C c0 Γ c x) :
    ∀ x ∈ varsE (fwE C F e).e, Rdb C c0 Γ c x :=
  (fwE_syn C c0 Γ c e F hF hv).2

end Syn

section Main2

variable {St H : Type}

theorem fwE_sim {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat} {y y' : Name → Word}
    (hy : EnvR C c0 y y') {Γ : List Name} (hΓ : GoodΓ C c0 Γ) {c : Nat}
    {st : St} {k : Code} {r : Res St H} (h : Ev O1 y st k r) : EGoal M O2 C c0 E y' Γ c st k r := by
  induction h with
  | @lit st v =>
    intro F _ hFI hH _
    exact ⟨.lit, hFI, by simp [fwE, varsE], fun st' vs hr => by cases hr; exact hH⟩
  | @var st x =>
    intro F hrd hFI hH _
    have hx : x ∈ Γ := hrd x (by simp [varsE])
    have hb := hΓ x hx
    refine ⟨?_, hFI, ?_, fun st' vs hr => by cases hr; exact hH⟩
    · simp only [fwE]; rw [← hy x hb]; exact .var
    · intro z hz; simp only [fwE, varsE, List.mem_singleton] at hz; subst hz; exact Or.inl ⟨hx, hb⟩
  | @call st st1 f args vs r ha ho iha =>
    intro F hrd hFI hH hS
    simp only [fwE] at hS ⊢
    have hS' := sitesOK_app_call hS
    obtain ⟨ea, fa, va, ha'⟩ := iha F (by simpa [Rd, varsE] using hrd) hFI hH hS'
    exact fwCall_sim L R ea ho (ha' st1 vs rfl) fa va hS
  | @callHalt st st1 f args hh ha iha =>
    intro F hrd hFI hH hS
    simp only [fwE] at hS ⊢
    have hS' := sitesOK_app_call hS
    obtain ⟨ea, fa, va, _⟩ := iha F (by simpa [Rd, varsE] using hrd) hFI hH hS'
    exact fwCall_halt R ea fa va
  | @nil st =>
    intro F _ hFI hH _
    exact ⟨.nil, hFI, by simp [fwArgs, varsEs], fun st' vs hr => by cases hr; exact hH⟩
  | @cons st st1 st2 e es vs v ht hh iht ihh =>
    intro F hrd hFI hH hS
    simp only [fwArgs] at hS ⊢
    obtain ⟨s1, s2⟩ := sitesOK_app hS
    have hrd' : ∀ x ∈ varsEs es, x ∈ Γ := fun x hx => hrd x (by simp [varsEs, hx])
    obtain ⟨et, ft, vt, ht'⟩ := iht F hrd' hFI hH s1
    obtain ⟨eh, fh, vh, hh'⟩ := ihh _ (fun x hx => hrd x (by simp [varsEs, hx])) ft (ht' st1 vs rfl) s2
    refine ⟨.cons et eh, fh, ?_, fun st' vs' hr => by cases hr; exact hh' st2 [v] rfl⟩
    intro x hx
    simp only [varsEs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact vh x hx
    · exact vt x hx
  | @haltTail st st1 e es hh ht iht =>
    intro F hrd hFI hH hS
    simp only [fwArgs] at hS ⊢
    obtain ⟨s1, s2⟩ := sitesOK_app hS
    obtain ⟨et, ft, vt, _⟩ := iht F (fun x hx => hrd x (by simp [varsEs, hx])) hFI hH s1
    refine ⟨.haltTail et, ?_, ?_, fun st' vs hr => by cases hr⟩
    · exact fwE_finv _ e ft (fun z hz => Or.inl ⟨hrd z (by simp [varsEs, hz]), hΓ z (hrd z (by simp [varsEs, hz]))⟩)
    · intro x hx
      simp only [varsEs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact fwE_vars (fwArgs C F es).F e ft (fun z hz => Or.inl ⟨hrd z (by simp [varsEs, hz]),
          hΓ z (hrd z (by simp [varsEs, hz]))⟩) x hx
      · exact vt x hx
  | @haltHead st st1 st2 e es vs hh ht hhd iht ihh =>
    intro F hrd hFI hH hS
    simp only [fwArgs] at hS ⊢
    obtain ⟨s1, s2⟩ := sitesOK_app hS
    obtain ⟨et, ft, vt, ht'⟩ := iht F (fun x hx => hrd x (by simp [varsEs, hx])) hFI hH s1
    obtain ⟨eh, fh, vh, _⟩ := ihh _ (fun x hx => hrd x (by simp [varsEs, hx])) ft (ht' st1 vs rfl) s2
    refine ⟨.haltHead et eh, fh, ?_, fun st' vs hr => by cases hr⟩
    intro x hx
    simp only [varsEs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact vh x hx
    · exact vt x hx

end Main2

/-! ## Simulation: statements, helpers -/

section Helpers

variable {St H : Type}

mutual
/-- Yul scoping: reads are of variables in scope, `let` declares names not
in scope (no shadowing) and not reserved for the pass (`bad`), assignments
are to variables in scope. -/
def ScS (bad : Name → Prop) (Γ : List Name) : Stmt → Prop
  | .block ss => ScL bad Γ ss
  | .letv xs e => (∀ x ∈ xs, x ∉ Γ ∧ ¬ bad x) ∧ (match e with | some e => Rd Γ e | none => True)
  | .assign xs e => (∀ x ∈ xs, x ∈ Γ) ∧ Rd Γ e
  | .expr e => Rd Γ e
  | .if_ c b => Rd Γ c ∧ ScL bad Γ b
  | .switch e cs d => Rd Γ e ∧ ScCases bad Γ cs ∧ ScOpt bad Γ d
  | .for_ i c p b => ScL bad Γ i ∧ Rd (Γ ++ declsOf i) c ∧ ScL bad (Γ ++ declsOf i) p ∧
      ScL bad (Γ ++ declsOf i) b
  | .loop_ c p b => Rd Γ c ∧ ScL bad Γ p ∧ ScL bad Γ b
  | _ => True
def ScL (bad : Name → Prop) (Γ : List Name) : List Stmt → Prop
  | [] => True
  | s :: ss => ScS bad Γ s ∧ ScL bad (Γ ++ letsOf s) ss
def ScCases (bad : Name → Prop) (Γ : List Name) : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => ScL bad Γ b ∧ ScCases bad Γ cs
def ScOpt (bad : Name → Prop) (Γ : List Name) : Option (List Stmt) → Prop
  | none => True
  | some b => ScL bad Γ b
end

theorem scL_decls {bad : Name → Prop} : ∀ {Γ : List Name} {ss : List Stmt}, ScL bad Γ ss →
    ∀ x ∈ declsOf ss, x ∉ Γ ∧ ¬ bad x
  | _, [], _, x, hx => by simp [declsOf] at hx
  | Γ, s :: ss, h, x, hx => by
    simp only [declsOf, List.mem_append] at hx
    rcases hx with hx | hx
    · cases s with
      | letv xs e => exact h.1.1 x hx
      | _ => simp [letsOf] at hx
    · have := scL_decls h.2 x hx
      exact ⟨fun hm => this.1 (List.mem_append_left _ hm), this.2⟩

theorem select_sc {bad : Name → Prop} {Γ : List Name} {v : Word} :
    ∀ {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {b : List Stmt},
      select v cs d = some b → ScCases bad Γ cs → ScOpt bad Γ d → ScL bad Γ b
  | [], d, b, h, _, hd => by simp only [select] at h; subst h; exact hd
  | (u, b') :: cs, d, b, h, hc, hd => by
    simp only [select] at h
    split at h
    · cases h; exact hc.1
    · exact select_sc h hc.2 hd

def AsgSub (A : List Name) (s : Stmt) : Prop := ∀ x ∈ asgS s, x ∈ A

theorem asg_block_cons {A : List Name} {s : Stmt} {ss : List Stmt} (h : AsgSub A (.block (s :: ss))) :
    AsgSub A s ∧ AsgSub A (.block ss) :=
  ⟨fun x hx => h x (by simp [asgS, asgL, hx]), fun x hx => h x (by simp only [asgS, asgL] at hx ⊢; simp [hx])⟩

theorem select_asg {A : List Name} {v : Word} :
    ∀ {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {b : List Stmt},
      select v cs d = some b → (∀ x ∈ asgCases cs, x ∈ A) → (∀ x ∈ asgOpt d, x ∈ A) → AsgSub A (.block b)
  | [], d, b, h, _, hd => by
    simp only [select] at h; subst h
    intro x hx; exact hd x (by simpa [asgOpt, asgS] using hx)
  | (u, b') :: cs, d, b, h, hc, hd => by
    simp only [select] at h
    split at h
    · cases h; intro x hx; exact hc x (by simp only [asgS] at hx; simp [asgCases, hx])
    · exact select_asg h (fun x hx => hc x (by simp [asgCases, hx])) hd

/-! ### Outcomes -/

/-- Outcomes correspond: same kind and state, environments agree on every
name of the original program. -/
def OutR (C : Ctx) (c0 : Nat) : OutY St H → OutY St H → Prop
  | .normal y s, .normal y' s' => EnvR C c0 y y' ∧ s' = s
  | .brk y s, .brk y' s' => EnvR C c0 y y' ∧ s' = s
  | .cont y s, .cont y' s' => EnvR C c0 y y' ∧ s' = s
  | .leave y s, .leave y' s' => EnvR C c0 y y' ∧ s' = s
  | .halt s h, .halt s' h' => s' = s ∧ h' = h
  | _, _ => False

/-- The rewritten code keeps every protected variable. -/
def Kept (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) (y' : Name → Word) : OutY St H → Prop
  | .normal y2 _ | .brk y2 _ | .cont y2 _ | .leave y2 _ => ∀ x, Prot C c0 Γ c x → y2 x = y' x
  | .halt _ _ => True

/-- The simulation's conclusion for one piece of code. -/
def Out (M : Mem St) (C : Ctx) (c0 : Nat) (Γ : List Name) (c : Nat) (y' : Name → Word) (o o' : OutY St H)
    (F' : Facts) (Γ' : List Name) (c' : Nat) : Prop :=
  OutR C c0 o o' ∧ Kept C c0 Γ c y' o' ∧
    ∀ y1 st1, o = .normal y1 st1 → ∃ y1', o' = .normal y1' st1 ∧ Holds M y1' st1 F' ∧ FInv C c0 Γ' c' F'

theorem outR_abrupt {C : Ctx} {c0 : Nat} {o o' : OutY St H} (h : OutR C c0 o o') (ha : o.abrupt) : o'.abrupt := by
  cases o <;> cases o' <;> simp [OutR, OutY.abrupt] at h ha ⊢

theorem outR_exit {C : Ctx} {c0 : Nat} {o o' : OutY St H} (h : OutR C c0 o o') (ha : o.exit) : o'.exit := by
  cases o <;> cases o' <;> simp [OutR, OutY.exit] at h ha ⊢

theorem outR_next {C : Ctx} {c0 : Nat} {o o' : OutY St H} (h : OutR C c0 o o') {y2 : Name → Word} {st2 : St}
    (hn : o.next y2 st2) : ∃ y2', o'.next y2' st2 ∧ EnvR C c0 y2 y2' := by
  cases o <;> cases o' <;> simp only [OutR, OutY.next] at h hn ⊢
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := hn; obtain ⟨h1, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, h1⟩)
    | exact hn.elim
    | exact h.elim

theorem outR_normal {C : Ctx} {c0 : Nat} {y : Name → Word} {st : St} {o' : OutY St H}
    (h : OutR C c0 (.normal y st) o') : ∃ y', o' = .normal y' st ∧ EnvR C c0 y y' := by
  cases o' <;> simp only [OutR] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨_, rfl, h1⟩

theorem outR_brk {C : Ctx} {c0 : Nat} {y : Name → Word} {st : St} {o' : OutY St H}
    (h : OutR C c0 (.brk y st) o') : ∃ y', o' = .brk y' st ∧ EnvR C c0 y y' := by
  cases o' <;> simp only [OutR] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨_, rfl, h1⟩

/-- The state of an outcome `o'` related to a non-halting `o`. -/
theorem outR_st {C : Ctx} {c0 : Nat} {o o' : OutY St H} (h : OutR C c0 o o') : stOf o' = stOf o := by
  cases o <;> cases o' <;> simp only [OutR, stOf] at h ⊢
  all_goals first
    | (obtain ⟨_, rfl⟩ := h; rfl)
    | (obtain ⟨rfl, _⟩ := h; rfl)
    | exact h.elim

/-- The environment of a non-halting outcome. -/
def envOf : OutY St H → Option (Name → Word)
  | .normal y _ | .brk y _ | .cont y _ | .leave y _ => some y
  | .halt _ _ => none

theorem prot_mono {C : Ctx} {c0 : Nat} {Γ Γ' : List Name} {c c' : Nat} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hc : c ≤ c')
    {x : Name} (h : Prot C c0 Γ c x) : Prot C c0 Γ' c' x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
  · exact Or.inl ⟨hΓ x h1, h2, h3⟩
  · exact Or.inr ⟨k, h1, by omega, h3⟩

theorem finv_mono {C : Ctx} {c0 : Nat} {Γ Γ' : List Name} {c c' : Nat} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hc : c ≤ c')
    {F : Facts} (h : FInv C c0 Γ c F) : FInv C c0 Γ' c' F := fun o x hm => prot_mono hΓ hc (h o x hm)

theorem kept_trans {C : Ctx} {c0 : Nat} {Γ Γ1 : List Name} {c c1 : Nat} {y' y1' : Name → Word}
    {o' : OutY St H} (hΓ : ∀ x ∈ Γ, x ∈ Γ1) (hc : c ≤ c1) (h1 : ∀ x, Prot C c0 Γ c x → y1' x = y' x)
    (h2 : Kept C c0 Γ1 c1 y1' o') : Kept C c0 Γ c y' o' := by
  cases o' <;> simp only [Kept] at h2 ⊢
  all_goals first
    | trivial
    | exact fun x hx => (h2 x (prot_mono hΓ hc hx)).trans (h1 x hx)

theorem kept_normal {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {y' y1 : Name → Word} {st : St}
    (h : Kept C c0 Γ c y' (.normal y1 st : OutY St H)) : ∀ x, Prot C c0 Γ c x → y1 x = y' x := h

/-- Facts read the same in environments that agree on their variables. -/
theorem holds_env {M : Mem St} {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {F : Facts}
    (hF : FInv C c0 Γ c F) {y1 y2 : Name → Word} {st : St} (he : ∀ x, Prot C c0 Γ c x → y2 x = y1 x)
    (h : Holds M y1 st F) : Holds M y2 st F := by
  intro o a hm
  cases a with
  | lit v => exact h o _ hm
  | var x =>
    have := h o _ hm
    simp only [aval] at this ⊢
    rw [he x (hF o x hm)]
    exact this

theorem envR_upd {C : Ctx} {c0 : Nat} {y y' : Name → Word} (h : EnvR C c0 y y') (xs : List Name)
    (vs : List Word) : EnvR C c0 (upd y xs vs) (upd y' xs vs) := by
  induction xs generalizing vs with
  | nil => cases vs <;> exact h
  | cons x xs ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      intro z hz
      simp only [upd]
      split
      · rfl
      · exact ih vs z hz

theorem upd_other {y : Name → Word} {xs : List Name} {vs : List Word} {z : Name} (hz : z ∉ xs) :
    upd y xs vs z = y z := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [upd]
      have : z ≠ x := fun h => hz (by simp [h])
      rw [ite_eq_right this]
      exact ih (fun h => hz (List.mem_cons_of_mem _ h)) (vs := vs)

theorem envR_fresh {C : Ctx} {c0 : Nat} {y y' : Name → Word} (h : EnvR C c0 y y') {t : Name} (ht : Bad C c0 t)
    (vs : List Word) : EnvR C c0 y (upd y' [t] vs) := by
  intro z hz
  have : z ≠ t := fun e => hz (e ▸ ht)
  rw [upd_other (by simpa using this)]
  exact h z hz

/-- A protected variable is not declared by a `let` of the original program. -/
theorem prot_not_let {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {xs : List Name}
    (hxs : ∀ x ∈ xs, x ∉ Γ ∧ ¬ Bad C c0 x) {z : Name} (hz : Prot C c0 Γ c z) : z ∉ xs := by
  intro hm
  obtain ⟨h1, h2⟩ := hxs z hm
  rcases hz with ⟨h3, _, _⟩ | ⟨k, hk, _, rfl⟩
  · exact h1 h3
  · exact h2 ⟨k, hk, rfl⟩

/-- A protected variable is not the next fresh name. -/
theorem prot_not_fresh {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat}
    (hinj : ∀ k k', c0 ≤ k → c0 ≤ k' → C.fresh k = C.fresh k' → k = k') (hc : c0 ≤ c)
    {z : Name} (hz : Prot C c0 Γ c z) : z ≠ C.fresh c := by
  rintro rfl
  rcases hz with ⟨_, _, h3⟩ | ⟨k, hk, hlt, he⟩
  · exact h3 ⟨c, hc, rfl⟩
  · have := hinj k c hk hc he.symm; omega

/-- The facts after `let xs := e'` (`letFact`). -/
theorem letFact_holds {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat} {Γ : List Name} {c : Nat}
    {y' : Name → Word} {st st1 : St} {xs : List Name} {e' : Expr} {vs : List Word} {F1 : Facts}
    (he : Ev O2 y' st (.one e') (.val st1 vs)) (hF : FInv C c0 Γ c F1) (hH : Holds M y' st1 F1)
    (hnot : ∀ z, Prot C c0 Γ c z → z ∉ xs) :
    Holds M (upd y' xs vs) st1 (letFact C F1 xs e') := by
  have hH' : Holds M (upd y' xs vs) st1 F1 :=
    holds_env hF (fun z hz => upd_other (hnot z hz)) hH
  unfold letFact
  split
  · rename_i x a
    split
    · rename_i o ho
      split
      · exact hH'
      · intro o' a' hm
        rcases mem_ins hm with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases a with
          | lit o0 =>
            simp only [litE, Option.some.injEq] at ho
            subst ho
            cases he with
            | call ha ho2 =>
              have hv := lit1_eval ha
              injection hv with h1 h2
              subst h2
              obtain ⟨st'', v, hr, hfa, _⟩ := L.mload _ _ _ (R.b2' _ _ _ _ (R.reservedNone _ (by simp [reserved])) (h1 ▸ ho2))
              injection hr with h3 h4
              subst h4
              subst h3
              simpa [aval, upd] using hfa
          | var => simp [litE] at ho
          | call => simp [litE] at ho
        · exact hH' o' a' h
    · exact hH'
  · exact hH'

theorem letFact_finv {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {F1 : Facts} {xs : List Name} {e' : Expr}
    (hF : FInv C c0 Γ c F1) (hxs : ∀ x ∈ xs, ¬ Bad C c0 x ∨ ∃ k, c0 ≤ k ∧ k < c ∧ x = C.fresh k) :
    FInv C c0 (Γ ++ xs) c (letFact C F1 xs e') := by
  have hF' : FInv C c0 (Γ ++ xs) c F1 := finv_mono (fun x hx => List.mem_append_left _ hx) (Nat.le_refl _) hF
  unfold letFact
  split
  · rename_i x a
    split
    · split
      · exact hF'
      · rename_i hA
        intro o' z hm
        rcases mem_ins hm with h | h
        · simp only [Prod.mk.injEq, Atom.var.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases hxs _ (List.mem_singleton_self _) with h1 | h1
          · exact Or.inl ⟨by simp, by simpa using hA, h1⟩
          · exact Or.inr h1
        · exact hF' o' z h
    · exact hF'
  · exact hF'

/-! ### Divergence -/

theorem noHaltVal2 {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) : NoHaltVal O2 :=
  noHaltVal_of L R.reservedNone R.b2'

mutual
theorem div_not_normal {O : Oracle St H} (hn : NoHaltVal O) :
    ∀ (s : Stmt) {y : Name → Word} {st : St} {y' : Name → Word} {st' : St},
      diverges s = true → ¬ ExecY O y st s (.normal y' st')
  | .brk, _, _, _, _, _, h => by cases h
  | .cont, _, _, _, _, _, h => by cases h
  | .leave, _, _, _, _, _, h => by cases h
  | .expr e, _, _, _, _, hd, h => expr_halt_not_normal hn (by simpa [diverges] using hd) h
  | .block ss, _, _, _, _, hd, h => divL_not_normal hn ss (by simpa [diverges] using hd) h
  | .letv _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
  | .assign _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
  | .if_ _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
  | .switch _ _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
  | .for_ _ _ _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
  | .loop_ _ _ _, _, _, _, _, hd, _ => by simp [diverges] at hd
theorem divL_not_normal {O : Oracle St H} (hn : NoHaltVal O) :
    ∀ (ss : List Stmt) {y : Name → Word} {st : St} {y' : Name → Word} {st' : St},
      divergesL ss = true → ¬ ExecY O y st (.block ss) (.normal y' st')
  | [], _, _, _, _, hd, _ => by simp [divergesL] at hd
  | s :: ss, _, _, _, _, hd, h => by
    simp only [divergesL, Bool.or_eq_true] at hd
    cases h with
    | blockCons h1 h2 =>
      rcases hd with hd | hd
      · exact div_not_normal hn s hd h1
      · exact divL_not_normal hn ss hd h2
    | blockAbrupt _ hab => simp [OutY.abrupt] at hab
end

theorem fwL_none_div (C : Ctx) : ∀ (F : Facts) (c : Nat) (ss : List Stmt),
    (fwL C F c ss).oF = none → divergesL (fwL C F c ss).ss = true
  | F, c, [], h => by simp [fwL] at h
  | F, c, s :: ss, h => by
    simp only [fwL] at h ⊢
    split at h
    · simp only [divergesL, Bool.or_eq_true]
      exact Or.inr (Or.inr (fwL_none_div C _ _ ss h))
    · split at h
      · rename_i hd
        rw [ite_eq_left hd]
        simp [divergesL, hd]
      · rename_i hd
        rw [ite_eq_right hd]
        simp only [divergesL, Bool.or_eq_true]
        exact Or.inr (fwL_none_div C _ _ ss h)

theorem block_normal_some {O : Oracle St H} (hn : NoHaltVal O) {C : Ctx} {F : Facts} {c : Nat}
    {ss : List Stmt} {y : Name → Word} {st : St} {y' : Name → Word} {st' : St}
    (h : ExecY O y st (.block (fwL C F c ss).ss) (.normal y' st')) : ∃ G, (fwL C F c ss).oF = some G := by
  cases hf : (fwL C F c ss).oF with
  | some G => exact ⟨G, rfl⟩
  | none => exact absurd h (divL_not_normal hn _ (fwL_none_div C F c ss hf))

/-! ### Counters and declarations -/

mutual
theorem fwS_c (C : Ctx) : ∀ (F : Facts) (c : Nat) (s : Stmt), c ≤ (fwS C F c s).c
  | F, c, .block ss => by simp only [fwS, blockOut]; exact fwL_c C F c ss
  | F, c, .letv xs e => by cases e <;> simp [fwS, fwLet]
  | F, c, .assign xs e => by simp [fwS]
  | F, c, .expr e => by simp [fwS]
  | F, c, .if_ cnd b => by simp only [fwS, blockOut]; exact fwL_c C _ c b
  | F, c, .switch e cs d => by
    simp only [fwS]
    exact Nat.le_trans (fwCases_c C _ c cs _) (fwDef_c C _ _ d _)
  | F, c, .for_ i cnd p b => by
    simp only [fwS, blockOut]
    exact Nat.le_trans (fwInit_c C F c i) (Nat.le_trans (fwL_c C _ _ b) (fwL_c C _ _ p))
  | F, c, .loop_ cnd p b => by
    simp only [fwS, blockOut]
    exact Nat.le_trans (fwL_c C _ _ b) (fwL_c C _ _ p)
  | F, c, .brk => by simp [fwS]
  | F, c, .cont => by simp [fwS]
  | F, c, .leave => by simp [fwS]
theorem fwL_c (C : Ctx) : ∀ (F : Facts) (c : Nat) (ss : List Stmt), c ≤ (fwL C F c ss).c
  | F, c, [] => by simp [fwL]
  | F, c, s :: ss => by
    simp only [fwL]
    split
    · simp only []; exact Nat.le_trans (Nat.le_succ c) (fwL_c C _ (c + 1) ss)
    · split
      · simp only []; exact fwS_c C F c s
      · simp only []; exact Nat.le_trans (fwS_c C F c s) (fwL_c C _ _ ss)
theorem fwInit_c (C : Ctx) : ∀ (F : Facts) (c : Nat) (ss : List Stmt), c ≤ (fwInit C F c ss).c
  | F, c, [] => by simp [fwInit]
  | F, c, s :: ss => by
    simp only [fwInit]
    exact Nat.le_trans (fwS_c C F c s) (fwInit_c C _ _ ss)
theorem fwCases_c (C : Ctx) : ∀ (F : Facts) (c : Nat) (cs : List (Word × List Stmt)) (acc : Option Facts),
    c ≤ (fwCases C F c cs acc).c
  | F, c, [], acc => by simp [fwCases]
  | F, c, (u, b) :: cs, acc => by
    simp only [fwCases, blockOut]
    exact Nat.le_trans (fwL_c C F c b) (fwCases_c C F _ cs _)
theorem fwDef_c (C : Ctx) : ∀ (F : Facts) (c : Nat) (d : Option (List Stmt)) (acc : Option Facts),
    c ≤ (fwDef C F c d acc).c
  | F, c, none, acc => by simp [fwDef]
  | F, c, some b, acc => by simp only [fwDef, blockOut]; exact fwL_c C F c b
end

theorem letsOf_fwS (C : Ctx) (F : Facts) (c : Nat) (s : Stmt) : letsOf (fwS C F c s).s = letsOf s := by
  cases s with
  | letv xs e => cases e <;> rfl
  | _ => rfl

theorem decls_fwL (C : Ctx) : ∀ (F : Facts) (c : Nat) (ss : List Stmt),
    ∀ x ∈ declsOf ss, x ∈ declsOf (fwL C F c ss).ss
  | F, c, [], x, hx => by simp [declsOf] at hx
  | F, c, s :: ss, x, hx => by
    simp only [declsOf, List.mem_append] at hx
    simp only [fwL]
    split
    · rename_i a0 a1 hm
      rcases hx with hx | hx
      · cases s with
        | expr e => simp [letsOf] at hx
        | _ => simp [m7] at hm
      · simp only [declsOf, List.mem_append]
        exact Or.inr (Or.inr (by simpa [letsOf, declsOf] using decls_fwL C _ _ ss x hx))
    · split
      · simp only [declsOf, List.mem_append, letsOf_fwS]
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr hx
      · simp only [declsOf, List.mem_append, letsOf_fwS]
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (decls_fwL C _ _ ss x hx)

theorem decls_fwInit (C : Ctx) : ∀ (F : Facts) (c : Nat) (ss : List Stmt),
    ∀ x ∈ declsOf ss, x ∈ declsOf (fwInit C F c ss).ss
  | F, c, [], x, hx => by simp [declsOf] at hx
  | F, c, s :: ss, x, hx => by
    simp only [declsOf, List.mem_append] at hx
    simp only [fwInit, declsOf, List.mem_append, letsOf_fwS]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (decls_fwInit C _ _ ss x hx)

/-- Dropping the facts about a block's variables. -/
theorem dropVars_holds {M : Mem St} {y : Name → Word} {st : St} {ds : List Name} {F : Facts}
    (h : Holds M y st F) : Holds M y st (dropVars ds F) := holds_sub h (fun x hx => (mem_dropVars hx).1)

theorem dropVars_finv {C : Ctx} {c0 : Nat} {Γ ds : List Name} {c : Nat} {F : Facts}
    (h : FInv C c0 (Γ ++ ds) c F) {ds' : List Name} (hds : ∀ x ∈ ds, x ∈ ds') :
    FInv C c0 Γ c (dropVars ds' F) := by
  intro o x hm
  obtain ⟨h1, h2⟩ := mem_dropVars hm
  rcases h o x h1 with ⟨ha, hb, hc⟩ | h
  · rcases List.mem_append.1 ha with ha | ha
    · exact Or.inl ⟨ha, hb, hc⟩
    · exact absurd (hds x ha) (h2 x rfl)
  · exact Or.inr h

/-! ### Switch -/

theorem meetOpt_some_sub {a o : Option Facts} {G : Facts} (h : meetOpt a o = some G) :
    (∀ a', a = some a' → ∀ z ∈ G, z ∈ a') ∧ (∀ o', o = some o' → ∀ z ∈ G, z ∈ o') := by
  cases a with
  | none =>
    cases o with
    | none => simp [meetOpt] at h
    | some o => simp only [meetOpt, Option.some.injEq] at h; subst h; simp
  | some a =>
    cases o with
    | none => simp only [meetOpt, Option.some.injEq] at h; subst h; simp
    | some o =>
      simp only [meetOpt, Option.some.injEq] at h; subst h
      exact ⟨fun a' ha z hz => by cases ha; exact (mem_meet hz).1,
        fun o' ho z hz => by cases ho; exact (mem_meet hz).2⟩

theorem meetOpt_keep {a : Facts} (o : Option Facts) : ∃ G, meetOpt (some a) o = some G ∧ ∀ z ∈ G, z ∈ a := by
  cases o with
  | none => exact ⟨a, rfl, fun z hz => hz⟩
  | some o => exact ⟨meet a o, rfl, fun z hz => (mem_meet hz).1⟩

theorem fwCases_shrink (C : Ctx) (F : Facts) : ∀ (c : Nat) (cs : List (Word × List Stmt)) (a : Facts),
    ∃ G, (fwCases C F c cs (some a)).acc = some G ∧ ∀ z ∈ G, z ∈ a
  | c, [], a => ⟨a, rfl, fun z hz => hz⟩
  | c, (u, b) :: cs, a => by
    simp only [fwCases]
    obtain ⟨G1, h1, s1⟩ := meetOpt_keep (a := a) (blockOut (fwL C F c b)).oF
    rw [h1]
    obtain ⟨G2, h2, s2⟩ := fwCases_shrink C F _ cs G1
    exact ⟨G2, h2, fun z hz => s1 z (s2 z hz)⟩

theorem fwDef_shrink (C : Ctx) (F : Facts) (c : Nat) (d : Option (List Stmt)) (a : Facts) :
    ∃ G, (fwDef C F c d (some a)).acc = some G ∧ ∀ z ∈ G, z ∈ a := by
  cases d with
  | none => exact ⟨a, rfl, fun z hz => hz⟩
  | some b => simp only [fwDef]; exact meetOpt_keep _

/-- The case a literal-free switch selects, after rewriting. -/
theorem cases_select (C : Ctx) (F : Facts) (v : Word) :
    ∀ (cs : List (Word × List Stmt)) (c : Nat) (acc : Option Facts) (d : Option (List Stmt)) (b : List Stmt),
      select v cs d = some b →
      ∃ ci, c ≤ ci ∧ (blockOut (fwL C F ci b)).c ≤ (fwDef C F (fwCases C F c cs acc).c d (fwCases C F c cs acc).acc).c ∧
        select v (fwCases C F c cs acc).cs (fwDef C F (fwCases C F c cs acc).c d (fwCases C F c cs acc).acc).d =
          some (blockOut (fwL C F ci b)).ss ∧
        (∀ x ∈ (blockOut (fwL C F ci b)).sites, x ∈ (fwCases C F c cs acc).sites ++
          (fwDef C F (fwCases C F c cs acc).c d (fwCases C F c cs acc).acc).sites) ∧
        (∀ G o, (fwDef C F (fwCases C F c cs acc).c d (fwCases C F c cs acc).acc).acc = some G →
          (blockOut (fwL C F ci b)).oF = some o → ∀ z ∈ G, z ∈ o)
  | [], c, acc, d, b, h => by
    simp only [select] at h
    subst h
    refine ⟨c, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    · simp [fwCases, fwDef]
    · simp [fwCases, fwDef, select]
    · intro x hx; simp [fwCases, fwDef, hx]
    · intro G o hG ho
      simp only [fwCases, fwDef] at hG
      exact (meetOpt_some_sub hG).2 o ho
  | (u, b0) :: cs, c, acc, d, b, h => by
    simp only [select] at h
    split at h
    · rename_i hu
      cases h
      refine ⟨c, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
      · simp only [fwCases]
        exact Nat.le_trans (fwCases_c C F _ cs _) (fwDef_c C F _ d _)
      · simp [fwCases, select, hu]
      · intro x hx; simp only [fwCases, List.mem_append]; exact Or.inl (Or.inl hx)
      · intro G o hG ho
        simp only [fwCases] at hG
        rw [ho] at hG
        cases acc with
        | none =>
          simp only [meetOpt] at hG
          obtain ⟨G1, h1, s1⟩ := fwCases_shrink C F (blockOut (fwL C F c b0)).c cs o
          rw [h1] at hG
          obtain ⟨G2, h2, s2⟩ := fwDef_shrink C F (fwCases C F (blockOut (fwL C F c b0)).c cs (some o)).c d G1
          rw [h2] at hG
          cases hG
          exact fun z hz => s1 z (s2 z hz)
        | some a =>
          simp only [meetOpt] at hG
          obtain ⟨G1, h1, s1⟩ := fwCases_shrink C F (blockOut (fwL C F c b0)).c cs (meet a o)
          rw [h1] at hG
          obtain ⟨G2, h2, s2⟩ := fwDef_shrink C F (fwCases C F (blockOut (fwL C F c b0)).c cs (some (meet a o))).c d G1
          rw [h2] at hG
          cases hG
          exact fun z hz => (mem_meet (s1 z (s2 z hz))).2
    · rename_i hu
      obtain ⟨ci, h1, h2, h3, h4, h5⟩ := cases_select C F v cs (blockOut (fwL C F c b0)).c
        (meetOpt acc (blockOut (fwL C F c b0)).oF) d b h
      refine ⟨ci, Nat.le_trans (fwL_c C F c b0) h1, ?_, ?_, ?_, ?_⟩
      · simpa [fwCases] using h2
      · simp only [fwCases, select, hu, ite_false]; exact h3
      · intro x hx
        have := h4 x hx
        simp only [fwCases, List.mem_append] at this ⊢
        rcases this with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro G o hG ho
        exact h5 G o (by simpa [fwCases] using hG) ho

theorem cases_miss (C : Ctx) (F : Facts) (v : Word) :
    ∀ (cs : List (Word × List Stmt)) (c : Nat) (acc : Option Facts) (d : Option (List Stmt)),
      select v cs d = none →
      select v (fwCases C F c cs acc).cs (fwDef C F (fwCases C F c cs acc).c d (fwCases C F c cs acc).acc).d = none
  | [], c, acc, d, h => by
    simp only [select] at h; subst h; simp [fwCases, fwDef, select]
  | (u, b0) :: cs, c, acc, d, h => by
    simp only [select] at h
    split at h
    · cases h
    · rename_i hu
      simp only [fwCases, select, hu, ite_false]
      exact cases_miss C F v cs _ _ d h

/-! ### Loops -/

theorem loopW_ok {C : Ctx} {cnd : Expr} {post body : List Stmt} {F : Facts} {o : Word} {a : Atom}
    (hm : (o, a) ∈ kill (loopW C cnd post body) F) :
    OkE C.user C.S o cnd ∧ OkS C.user C.S o (.block post) ∧ OkS C.user C.S o (.block body) := by
  cases hw : loopW C cnd post body with
  | none => rw [hw] at hm; simp [kill] at hm
  | some ws =>
    rw [hw] at hm
    have hs : Safe o (loopW C cnd post body) := ⟨ws, hw, mem_kill_safe hm⟩
    unfold loopW blockW at hs
    obtain ⟨h1, h2⟩ := ite_safe (listW_safe C.user C.S o post) hs
    obtain ⟨h3, h4⟩ := ite_safe (listW_safe C.user C.S o body) h2
    obtain ⟨h5, _⟩ := exprW_safe C.user C.S o cnd _ h4
    exact ⟨h5, h1, h3⟩

theorem fwS_loop_idem (C : Ctx) (F : Facts) (c : Nat) (cnd : Expr) (post body : List Stmt) :
    fwS C (kill (loopW C cnd post body) F) c (.loop_ cnd post body) = fwS C F c (.loop_ cnd post body) := by
  simp only [fwS, kill_idem]

end Helpers

section M7

variable {St H : Type}

theorem m7_inv {s : Stmt} {a0 a1 : Expr} (h : m7 s = some (a0, a1)) :
    s = .expr (.call "mstore" [a0, a1]) ∧ ∃ o, litE a0 = some o := by
  unfold m7 at h
  split at h
  · rename_i b0 g gs
    split at h
    · rename_i hc
      cases h
      refine ⟨rfl, ?_⟩
      rcases hc with hc | hc
      · exact ⟨0, hc⟩
      · exact ⟨32, hc⟩
    · cases h
  · cases h

theorem fwL_cons_m7 {C : Ctx} {F : Facts} {c : Nat} {s : Stmt} {ss : List Stmt} {a0 a1 : Expr}
    (hm : m7 s = some (a0, a1)) :
    fwL C F c (s :: ss) =
      ⟨(fwL C (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F
          (c + 1) ss).oF,
        (fwL C (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F
          (c + 1) ss).c,
        (fwLet C F (c + 1) [C.fresh c] (some a1)).sites ++
          (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).sites ++
          (fwL C (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F
            (c + 1) ss).sites,
        (fwLet C F (c + 1) [C.fresh c] (some a1)).s ::
          .expr (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).e ::
          (fwL C (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F
            (c + 1) ss).ss⟩ := by
  simp only [fwL, hm]

theorem fwL_cons_none {C : Ctx} {F : Facts} {c : Nat} {s : Stmt} {ss : List Stmt} (hm : m7 s = none) :
    fwL C F c (s :: ss) =
      if diverges (fwS C F c s).s then ⟨none, (fwS C F c s).c, (fwS C F c s).sites, (fwS C F c s).s :: ss⟩
      else ⟨(fwL C (fwS C F c s).F (fwS C F c s).c ss).oF, (fwL C (fwS C F c s).F (fwS C F c s).c ss).c,
        (fwS C F c s).sites ++ (fwL C (fwS C F c s).F (fwS C F c s).c ss).sites,
        (fwS C F c s).s :: (fwL C (fwS C F c s).F (fwS C F c s).c ss).ss⟩ := by
  simp only [fwL, hm]

theorem args2_halt {O : Oracle St H} {y : Name → Word} {st st1 : St} {a0 a1 : Expr} {o : Word} {h : H}
    (hx : Ev O y st (.args [a0, a1]) (.halt st1 h)) (ho : litE a0 = some o) :
    Ev O y st (.one a1) (.halt st1 h) := by
  cases a0 with
  | lit o' =>
    cases hx with
    | haltTail ht =>
      cases ht with
      | haltTail ht2 => cases ht2
      | haltHead _ hh2 => exact (by cases ‹Ev O y st (.args []) _›; exact hh2)
    | haltHead _ hh => cases hh
  | var => simp [litE] at ho
  | call => simp [litE] at ho

theorem finv_drop_fresh {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {t : Name} (ht : Bad C c0 t) {F : Facts}
    (h : FInv C c0 (Γ ++ [t]) c F) : FInv C c0 Γ c F := by
  intro o x hm
  rcases h o x hm with ⟨h1, h2, h3⟩ | h
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact Or.inl ⟨h1, h2, h3⟩
    · simp only [List.mem_singleton] at h1; subst h1; exact absurd ht h3
  · exact Or.inr h

/-- M7: `mstore(o, e)` and `let t := e  mstore(o, t)`. -/
theorem m7_step {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat}
    (hinj : ∀ k k', c0 ≤ k → c0 ≤ k' → C.fresh k = C.fresh k' → k = k') {c : Nat} (hc : c0 ≤ c)
    {Γ : List Name} (hΓ : GoodΓ C c0 Γ) {y y' : Name → Word} (hy : EnvR C c0 y y') {st : St}
    {a0 a1 : Expr} {o : Word} (ho : litE a0 = some o) (hrd : Rd Γ (.call "mstore" [a0, a1]))
    {F : Facts} (hFI : FInv C c0 Γ c F) (hH : Holds M y' st F)
    (hS : SitesOK E ((fwLet C F (c + 1) [C.fresh c] (some a1)).sites ++
      (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).sites))
    {o1 : OutY St H} (hex : ExecY O1 y st (.expr (.call "mstore" [a0, a1])) o1) :
    (∀ y1 st1, o1 = .normal y1 st1 → ∃ y1',
      (∀ (rest : List Stmt) (o' : OutY St H), ExecY O2 y1' st1 (.block rest) o' →
        ExecY O2 y' st (.block ((fwLet C F (c + 1) [C.fresh c] (some a1)).s ::
          .expr (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).e ::
          rest)) o') ∧
      Holds M y1' st1 (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F ∧
      FInv C c0 Γ (c + 1) (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).F ∧
      EnvR C c0 y1 y1' ∧ (∀ x, Prot C c0 Γ c x → y1' x = y' x)) ∧
    (∀ st1 h, o1 = .halt st1 h → ∀ (rest : List Stmt),
      ExecY O2 y' st (.block ((fwLet C F (c + 1) [C.fresh c] (some a1)).s ::
          .expr (fwE C (fwLet C F (c + 1) [C.fresh c] (some a1)).F (.call "mstore" [a0, .var (C.fresh c)])).e ::
          rest)) (.halt st1 h)) ∧
    ((∃ y1 st1, o1 = .normal y1 st1) ∨ ∃ st1 h, o1 = .halt st1 h) := by
  have hb : Bad C c0 (C.fresh c) := ⟨c, hc, rfl⟩
  have hrd1 : Rd Γ a1 := fun x hx => hrd x (by simp [varsE, varsEs, hx])
  have hrd0 : Rd Γ a0 := fun x hx => hrd x (by simp [varsE, varsEs, hx])
  have hS1 := (sitesOK_app hS).1
  have hS2 := (sitesOK_app hS).2
  simp only [fwLet] at hS1 hS2 ⊢
  cases a0 with
  | var => simp [litE] at ho
  | call => simp [litE] at ho
  | lit o' =>
  simp only [litE, Option.some.injEq] at ho
  subst ho
  have hfa : ∀ G : Facts, fwArgs C G [.lit o', .var (C.fresh c)] = ⟨G, [.lit o', .var (C.fresh c)], []⟩ := by
    intro G; simp [fwArgs, fwE]
  have hE2 : ∀ G : Facts, fwE C G (.call "mstore" [.lit o', .var (C.fresh c)]) =
      fwCall C G "mstore" [.lit o', .var (C.fresh c)] [] := by
    intro G; simp only [fwE, hfa]
  rw [hE2] at hS2 ⊢
  -- the shared first half: `let t := e'`
  have first : ∀ {st_a : St} {v1 : Word}, Ev O1 y st (.one a1) (.val st_a [v1]) →
      ExecY O2 y' st (.letv [C.fresh c] (some (fwE C F a1).e)) (.normal (upd y' [C.fresh c] [v1]) st_a) ∧
      Holds M (upd y' [C.fresh c] [v1]) st_a (letFact C (fwE C F a1).F [C.fresh c] (fwE C F a1).e) ∧
      FInv C c0 Γ (c + 1) (letFact C (fwE C F a1).F [C.fresh c] (fwE C F a1).e) := by
    intro st_a v1 ha1
    obtain ⟨e1, f1, _, h1⟩ := (fwE_sim L R hy hΓ (c := c) ha1) F hrd1 hFI hH hS1
    refine ⟨.letSome e1 rfl, letFact_holds L R e1 f1 (h1 _ _ rfl)
      (fun z hz => by simpa using prot_not_fresh hinj hc hz), ?_⟩
    exact finv_drop_fresh hb (letFact_finv (finv_mono (fun x hx => hx) (Nat.le_succ c) f1)
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Or.inr ⟨c, hc, Nat.lt_succ_self c, rfl⟩))
  have hargs : ∀ {st_a : St} {v1 : Word}, Ev O2 (upd y' [C.fresh c] [v1]) st_a
      (.args [.lit o', .var (C.fresh c)]) (.val st_a [o', v1]) := by
    intro st_a v1
    have hv1 : upd y' [C.fresh c] [v1] (C.fresh c) = v1 := by simp [upd]
    have hv : Ev O2 (upd y' [C.fresh c] [v1]) st_a (.one (.var (C.fresh c)))
        (.val st_a [upd y' [C.fresh c] [v1] (C.fresh c)]) := .var
    rw [hv1] at hv
    exact .cons (.cons .nil hv) .lit
  have hrdt : ∀ x ∈ varsEs [Expr.lit o', .var (C.fresh c)], Rdb C c0 Γ (c + 1) x := by
    intro x hx
    simp only [varsEs, varsE, List.nil_append, List.append_nil, List.mem_singleton] at hx
    subst hx
    exact Or.inr ⟨c, hc, Nat.lt_succ_self c, rfl⟩
  have kept : ∀ {v1 : Word} x, Prot C c0 Γ c x → upd y' [C.fresh c] [v1] x = y' x := by
    intro v1 x hx
    exact upd_other (by simpa using prot_not_fresh hinj hc hx)
  cases hex with
  | expr he =>
    cases he with
    | call ha hmst =>
      obtain ⟨v1, rfl, ha1⟩ := args2_eval ha rfl
      obtain ⟨xl, hl1, hl2⟩ := first ha1
      obtain ⟨e2, f2, _, h2⟩ := fwCall_sim L R hargs hmst hl1 hl2 hrdt hS2
      refine ⟨?_, ?_, Or.inl ⟨_, _, rfl⟩⟩
      case refine_2 => intro _ _ hc; cases hc
      intro y1 st1 hy1
      cases hy1
      exact ⟨_, fun rest o' hr => .blockCons xl (.blockCons (.expr e2) hr), h2 _ _ rfl, f2,
        envR_fresh hy hb _, kept⟩
  | exprHalt he =>
    refine ⟨?_, ?_, Or.inr ⟨_, _, rfl⟩⟩
    · intro _ _ hc; cases hc
    intro st1 hh hh1 rest
    cases hh1
    cases he with
    | call ha hmst =>
      obtain ⟨v1, rfl, ha1⟩ := args2_eval ha rfl
      obtain ⟨xl, hl1, hl2⟩ := first ha1
      obtain ⟨e2, _, _, _⟩ := fwCall_sim L R hargs hmst hl1 hl2 hrdt hS2
      exact .blockCons xl (.blockAbrupt (.exprHalt e2) (by simp [OutY.abrupt]))
    | callHalt ha =>
      have ha1 := args2_halt ha rfl
      obtain ⟨e1, _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) ha1) F hrd1 hFI hH hS1
      exact .blockAbrupt (.letHalt e1) (by simp [OutY.abrupt])

end M7

/-! ## Simulation: statements -/

section Stmts

variable {St H : Type}

theorem goodΓ_app {C : Ctx} {c0 : Nat} {Γ xs : List Name} (h : GoodΓ C c0 Γ) (hx : ∀ x ∈ xs, ¬ Bad C c0 x) :
    GoodΓ C c0 (Γ ++ xs) := by
  intro x hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h x hm
  · exact hx x hm

theorem lets_ok {bad : Name → Prop} {Γ : List Name} {s : Stmt} (h : ScS bad Γ s) :
    ∀ x ∈ letsOf s, x ∉ Γ ∧ ¬ bad x := by
  intro x hx
  cases s with
  | letv xs e => exact h.1 x hx
  | _ => simp [letsOf] at hx

theorem sitesOK_sub {E : Name → Facts} {a b : Sites} (h : SitesOK E b) (hs : ∀ x ∈ a, x ∈ b) : SitesOK E a :=
  fun g G hm => h g G (hs _ hm)

theorem kept_next {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat} {y' y2 : Name → Word} {st2 : St}
    {o : OutY St H} (h : Kept C c0 Γ c y' o) (hn : o.next y2 st2) : ∀ x, Prot C c0 Γ c x → y2 x = y' x := by
  cases o <;> simp only [OutY.next] at hn
  all_goals (obtain ⟨rfl, rfl⟩ := hn; exact h)

theorem stOf_next {o : OutY St H} {y2 : Name → Word} {st2 : St} (hn : o.next y2 st2) : stOf o = some st2 := by
  cases o <;> simp only [OutY.next] at hn
  all_goals (obtain ⟨rfl, rfl⟩ := hn; rfl)

/-- Facts whose offsets a piece of code does not write survive it, when the
variables they mention are kept. -/
theorem holds_after {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat} {Γ : List Name} {c : Nat}
    {G : Facts} (hF : FInv C c0 Γ c G) {y y' y2' : Name → Word} {st st2 : St} {s : Stmt} {o : OutY St H}
    (hx : ExecY O1 y st s o) (hst : stOf o = some st2) (hok : ∀ off a, (off, a) ∈ G → OkS C.user C.S off s)
    (hk : ∀ x, Prot C c0 Γ c x → y2' x = y' x) (hH : Holds M y' st G) : Holds M y2' st2 G := by
  intro off a hm
  have h1 := exec_frame L R.frame hx st2 hst (hok off a hm) _ (hH off a hm)
  cases a with
  | lit v => exact h1
  | var x => simp only [aval] at h1 ⊢; rw [hk x (hF off x hm)]; exact h1

theorem holds_after_ev {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {G : Facts} {y y' : Name → Word}
    {st st2 : St} {e : Expr} {vs : List Word}
    (hx : Ev O1 y st (.one e) (.val st2 vs)) (hok : ∀ off a, (off, a) ∈ G → OkE C.user C.S off e)
    (hH : Holds M y' st G) : Holds M y' st2 G :=
  fun off a hm => ev_frame1 L R.frame hx (hok off a hm) (hH off a hm)

/-- The goal of the statement simulation, for any facts and counter the
pass may be in when it reaches `s`. For a block it covers both how
`Fw::block` (`fwL`) and how a `for` init (`fwInit`) rewrite it. -/
def SGoal (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts)
    (y : Name → Word) (st : St) (s : Stmt) (o : OutY St H) : Prop :=
  ∀ (Γ : List Name) (c : Nat) (F : Facts) (y' : Name → Word), c0 ≤ c → GoodΓ C c0 Γ → EnvR C c0 y y' →
    ScS (Bad C c0) Γ s → AsgSub C.A s → FInv C c0 Γ c F → Holds M y' st F →
    (SitesOK E (fwS C F c s).sites → ∃ o', ExecY O2 y' st (fwS C F c s).s o' ∧
        Out M C c0 Γ c y' o o' (fwS C F c s).F (Γ ++ letsOf s) (fwS C F c s).c) ∧
    (∀ ss, s = .block ss → SitesOK E (fwL C F c ss).sites →
      ∃ o', ExecY O2 y' st (.block (fwL C F c ss).ss) o' ∧ OutR C c0 o o' ∧ Kept C c0 Γ c y' o' ∧
        ∀ y1 st1, o = .normal y1 st1 → ∃ y1' G, o' = .normal y1' st1 ∧ (fwL C F c ss).oF = some G ∧
          Holds M y1' st1 G ∧ FInv C c0 (Γ ++ declsOf ss) (fwL C F c ss).c G) ∧
    (∀ ss, s = .block ss → SitesOK E (fwInit C F c ss).sites →
      ∃ o', ExecY O2 y' st (.block (fwInit C F c ss).ss) o' ∧
        Out M C c0 Γ c y' o o' (fwInit C F c ss).F (Γ ++ declsOf ss) (fwInit C F c ss).c)

/-- `Fw::stmt` on a block from `Fw::block`. -/
theorem block_of_fwL {M : Mem St} {O2 : Oracle St H} {C : Ctx} {c0 : Nat} {Γ : List Name} {c : Nat}
    {F : Facts} {ss : List Stmt} {y' : Name → Word} {st : St} {o : OutY St H}
    (h : ∃ o', ExecY O2 y' st (.block (fwL C F c ss).ss) o' ∧ OutR C c0 o o' ∧ Kept C c0 Γ c y' o' ∧
        ∀ y1 st1, o = .normal y1 st1 → ∃ y1' G, o' = .normal y1' st1 ∧ (fwL C F c ss).oF = some G ∧
          Holds M y1' st1 G ∧ FInv C c0 (Γ ++ declsOf ss) (fwL C F c ss).c G) :
    ∃ o', ExecY O2 y' st (fwS C F c (.block ss)).s o' ∧
      Out M C c0 Γ c y' o o' (fwS C F c (.block ss)).F (Γ ++ letsOf (.block ss)) (fwS C F c (.block ss)).c := by
  obtain ⟨o', hx, hr, hk, hn⟩ := h
  refine ⟨o', by simpa [fwS, blockOut] using hx, hr, hk, ?_⟩
  intro y1 st1 ho
  obtain ⟨y1', G, h1, h2, h3, h4⟩ := hn y1 st1 ho
  refine ⟨y1', h1, ?_, ?_⟩
  · simp only [fwS, blockOut, h2, Option.map_some, Option.getD_some]
    exact dropVars_holds h3
  · simp only [fwS, blockOut, h2, Option.map_some, Option.getD_some, letsOf, List.append_nil]
    exact dropVars_finv h4 (decls_fwL C F c ss)

end Stmts

section MainSim

variable {St H : Type}

def LGoal (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts) (Γ : List Name) (c : Nat)
    (F : Facts) (y' : Name → Word) (st : St) (o : OutY St H) (ss : List Stmt) : Prop :=
  SitesOK E (fwL C F c ss).sites →
    ∃ o', ExecY O2 y' st (.block (fwL C F c ss).ss) o' ∧ OutR C c0 o o' ∧ Kept C c0 Γ c y' o' ∧
      ∀ y1 st1, o = .normal y1 st1 → ∃ y1' G, o' = .normal y1' st1 ∧ (fwL C F c ss).oF = some G ∧
        Holds M y1' st1 G ∧ FInv C c0 (Γ ++ declsOf ss) (fwL C F c ss).c G

def IGoal (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts) (Γ : List Name) (c : Nat)
    (F : Facts) (y' : Name → Word) (st : St) (o : OutY St H) (ss : List Stmt) : Prop :=
  SitesOK E (fwInit C F c ss).sites →
    ∃ o', ExecY O2 y' st (.block (fwInit C F c ss).ss) o' ∧
      Out M C c0 Γ c y' o o' (fwInit C F c ss).F (Γ ++ declsOf ss) (fwInit C F c ss).c

def AGoal (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts) (Γ : List Name) (c : Nat)
    (F : Facts) (y' : Name → Word) (st : St) (o : OutY St H) (s : Stmt) : Prop :=
  SitesOK E (fwS C F c s).sites →
    ∃ o', ExecY O2 y' st (fwS C F c s).s o' ∧ Out M C c0 Γ c y' o o' (fwS C F c s).F (Γ ++ letsOf s) (fwS C F c s).c

def SG (M : Mem St) (O2 : Oracle St H) (C : Ctx) (c0 : Nat) (E : Name → Facts)
    (y : Name → Word) (st : St) (s : Stmt) (o : OutY St H) : Prop :=
  ∀ (Γ : List Name) (c : Nat) (F : Facts) (y' : Name → Word), c0 ≤ c → GoodΓ C c0 Γ → EnvR C c0 y y' →
    ScS (Bad C c0) Γ s → AsgSub C.A s → FInv C c0 Γ c F → Holds M y' st F →
    AGoal M O2 C c0 E Γ c F y' st o s ∧ (∀ ss, s = .block ss → LGoal M O2 C c0 E Γ c F y' st o ss) ∧
      (∀ ss, s = .block ss → IGoal M O2 C c0 E Γ c F y' st o ss)

theorem aGoal_block {M : Mem St} {O2 : Oracle St H} {C : Ctx} {c0 : Nat} {E : Name → Facts} {Γ : List Name}
    {c : Nat} {F : Facts} {y' : Name → Word} {st : St} {o : OutY St H} {ss : List Stmt}
    (h : LGoal M O2 C c0 E Γ c F y' st o ss) : AGoal M O2 C c0 E Γ c F y' st o (.block ss) := by
  intro hS
  exact block_of_fwL (h (by simpa [fwS, blockOut] using hS))

theorem finv_app {C : Ctx} {c0 : Nat} {Γ : List Name} {c c' : Nat} {F : Facts} (xs : List Name)
    (hc : c ≤ c') (h : FInv C c0 Γ c F) : FInv C c0 (Γ ++ xs) c' F :=
  finv_mono (fun x hx => List.mem_append_left _ hx) hc h

theorem nonblock {M : Mem St} {O2 : Oracle St H} {C : Ctx} {c0 : Nat} {E : Name → Facts} {Γ : List Name}
    {c : Nat} {F : Facts} {y' : Name → Word} {st : St} {o : OutY St H} {s : Stmt}
    (hs : ∀ ss, s ≠ .block ss) (h : AGoal M O2 C c0 E Γ c F y' st o s) :
    AGoal M O2 C c0 E Γ c F y' st o s ∧ (∀ ss, s = .block ss → LGoal M O2 C c0 E Γ c F y' st o ss) ∧
      (∀ ss, s = .block ss → IGoal M O2 C c0 E Γ c F y' st o ss) :=
  ⟨h, fun ss e => absurd e (hs ss), fun ss e => absurd e (hs ss)⟩

theorem not_normal_of_abrupt {o : OutY St H} (h : o.abrupt) {y1 : Name → Word} {st1 : St} : o ≠ .normal y1 st1 := by
  rintro rfl; exact h

theorem ifF_sub (F : Facts) (oo : Option Facts) :
    ∀ x ∈ (match oo with | some o => meet F o | none => F), x ∈ F := by
  intro x hx
  cases oo with
  | none => exact hx
  | some o => exact (mem_meet hx).1

theorem fwS_loop_s (C : Ctx) (F : Facts) (c : Nat) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.loop_ cnd post body)).s =
      .loop_ (fwE C (kill (loopW C cnd post body) F) cnd).e
        (fwL C (kill (loopW C cnd post body) F) (fwL C (kill (loopW C cnd post body) F) c body).c post).ss
        (fwL C (kill (loopW C cnd post body) F) c body).ss := by
  simp only [fwS, blockOut]

theorem fwS_loop_F (C : Ctx) (F : Facts) (c : Nat) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.loop_ cnd post body)).F = kill (loopW C cnd post body) F := by
  simp only [fwS]

theorem fwS_loop_c (C : Ctx) (F : Facts) (c : Nat) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.loop_ cnd post body)).c =
      (fwL C (kill (loopW C cnd post body) F) (fwL C (kill (loopW C cnd post body) F) c body).c post).c := by
  simp only [fwS, blockOut]

theorem fwS_loop_sites (C : Ctx) (F : Facts) (c : Nat) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.loop_ cnd post body)).sites =
      (fwE C (kill (loopW C cnd post body) F) cnd).sites ++ (fwL C (kill (loopW C cnd post body) F) c body).sites ++
        (fwL C (kill (loopW C cnd post body) F) (fwL C (kill (loopW C cnd post body) F) c body).c post).sites := by
  simp only [fwS, blockOut]

theorem fwS_for_s (C : Ctx) (F : Facts) (c : Nat) (i : List Stmt) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.for_ i cnd post body)).s =
      .for_ (fwInit C F c i).ss (fwE C (kill (loopW C cnd post body) (fwInit C F c i).F) cnd).e
        (fwL C (kill (loopW C cnd post body) (fwInit C F c i).F)
          (fwL C (kill (loopW C cnd post body) (fwInit C F c i).F) (fwInit C F c i).c body).c post).ss
        (fwL C (kill (loopW C cnd post body) (fwInit C F c i).F) (fwInit C F c i).c body).ss := by
  simp only [fwS, blockOut]

theorem fwS_for_F (C : Ctx) (F : Facts) (c : Nat) (i : List Stmt) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.for_ i cnd post body)).F =
      dropVars (declsOf (fwInit C F c i).ss) (fwS C (fwInit C F c i).F (fwInit C F c i).c (.loop_ cnd post body)).F := by
  simp only [fwS]

theorem fwS_for_c (C : Ctx) (F : Facts) (c : Nat) (i : List Stmt) (cnd : Expr) (post body : List Stmt) :
    (fwS C F c (.for_ i cnd post body)).c = (fwS C (fwInit C F c i).F (fwInit C F c i).c (.loop_ cnd post body)).c := by
  simp only [fwS, blockOut]

theorem fwS_for_sites {E : Name → Facts} (C : Ctx) (F : Facts) (c : Nat) (i : List Stmt) (cnd : Expr)
    (post body : List Stmt) (h : SitesOK E (fwS C F c (.for_ i cnd post body)).sites) :
    SitesOK E (fwInit C F c i).sites ∧
      SitesOK E (fwS C (fwInit C F c i).F (fwInit C F c i).c (.loop_ cnd post body)).sites := by
  simp only [fwS, blockOut, List.append_assoc] at h ⊢
  exact sitesOK_app h

theorem select_none {v : Word} : ∀ {cs : List (Word × List Stmt)} {d : Option (List Stmt)},
    select v cs d = none → d = none
  | [], d, h => by simpa [select] using h
  | (u, b) :: cs, d, h => by
    simp only [select] at h
    split at h
    · cases h
    · exact select_none h

theorem stmt_sim {M : Mem St} {B O1 O2 : Oracle St H} {fs : Name → Option FunDef} {C : Ctx}
    {E : Name → Facts} (L : Laws M B) (R : Orc M B O1 O2 fs C E) {c0 : Nat}
    (hinj : ∀ k k', c0 ≤ k → c0 ≤ k' → C.fresh k = C.fresh k' → k = k')
    {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O1 y st s o) :
    SG M O2 C c0 E y st s o := by
  have hn2 : NoHaltVal O2 := noHaltVal2 L R
  induction h with
  | @blockNil y st =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    have hB : LGoal M O2 C c0 E Γ c F y' st (.normal y st) [] := by
      intro _
      refine ⟨_, .blockNil, ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
      intro y1 st1 ho; cases ho
      exact ⟨y', F, rfl, rfl, hH, finv_app _ (Nat.le_refl _) hFI⟩
    refine ⟨aGoal_block hB, fun ss hs => by cases hs; exact hB, fun ss hs => ?_⟩
    cases hs
    intro _
    refine ⟨_, .blockNil, ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
    intro y1 st1 ho; cases ho
    exact ⟨y', rfl, hH, finv_app _ (Nat.le_refl _) hFI⟩
  | @blockCons y st y1 st1 s ss o h1 h2 ih1 ih2 =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    simp only [ScS, ScL] at hsc
    obtain ⟨ha1, ha2⟩ := asg_block_cons ha
    have hΓ2 : GoodΓ C c0 (Γ ++ letsOf s) := goodΓ_app hΓ (fun x hx => (lets_ok hsc.1 x hx).2)
    have hsc2 : ScS (Bad C c0) (Γ ++ letsOf s) (.block ss) := hsc.2
    have hsub : ∀ x ∈ Γ, x ∈ Γ ++ letsOf s := fun x hx => List.mem_append_left _ hx
    have hB : LGoal M O2 C c0 E Γ c F y' st o (s :: ss) := by
      intro hS
      cases hm : m7 s with
      | some p =>
        obtain ⟨a0, a1⟩ := p
        rw [fwL_cons_m7 hm] at hS ⊢
        obtain ⟨rfl, o0, ho0⟩ := m7_inv hm
        have hS' := sitesOK_app hS
        obtain ⟨hn, -, -⟩ := m7_step L R hinj hc hΓ hy ho0 hsc.1 hFI hH hS'.1 h1
        obtain ⟨y1', hcont, hH1, hF1, hy1, hk1⟩ := hn y1 st1 rfl
        obtain ⟨-, hL2, -⟩ := ih2 (Γ ++ letsOf (.expr (.call "mstore" [a0, a1]))) (c + 1) _ y1' (by omega)
          hΓ2 hy1 hsc2 ha2 (finv_app _ (Nat.le_refl _) hF1) hH1
        obtain ⟨o', hx2, hr2, hk2, hn2'⟩ := hL2 ss rfl hS'.2
        refine ⟨o', hcont _ _ hx2, hr2, kept_trans hsub (Nat.le_succ c) hk1 hk2, ?_⟩
        intro y2 st2 ho
        obtain ⟨y2', G, e1, e2, e3, e4⟩ := hn2' y2 st2 ho
        exact ⟨y2', G, e1, e2, e3, by simpa [declsOf, letsOf, List.append_assoc] using e4⟩
      | none =>
        rw [fwL_cons_none hm] at hS ⊢
        obtain ⟨hA1, -, -⟩ := ih1 Γ c F y' hc hΓ hy hsc.1 ha1 hFI hH
        by_cases hd : diverges (fwS C F c s).s = true
        · exfalso
          rw [ite_eq_left hd] at hS
          obtain ⟨o1', hx1, hr1, _, _⟩ := hA1 hS
          obtain ⟨y1', rfl, _⟩ := outR_normal hr1
          exact div_not_normal hn2 _ hd hx1
        · rw [ite_eq_right hd] at hS ⊢
          have hS' := sitesOK_app hS
          obtain ⟨o1', hx1, hr1, hk1, hn1⟩ := hA1 hS'.1
          obtain ⟨y1', rfl, hH1, hF1⟩ := hn1 y1 st1 rfl
          obtain ⟨-, hL2, -⟩ := ih2 (Γ ++ letsOf s) _ _ y1' (Nat.le_trans hc (fwS_c C F c s))
            hΓ2 hr1.1 hsc2 ha2 hF1 hH1
          obtain ⟨o', hx2, hr2, hk2, hn2'⟩ := hL2 ss rfl hS'.2
          refine ⟨o', .blockCons hx1 hx2, hr2, kept_trans hsub (fwS_c C F c s) hk1 hk2, ?_⟩
          intro y2 st2 ho
          obtain ⟨y2', G, e1, e2, e3, e4⟩ := hn2' y2 st2 ho
          exact ⟨y2', G, e1, e2, e3, by simpa [declsOf, List.append_assoc] using e4⟩
    refine ⟨aGoal_block hB, fun ss' hs => by cases hs; exact hB, fun ss' hs => ?_⟩
    cases hs
    intro hS
    simp only [fwInit] at hS ⊢
    have hS' := sitesOK_app hS
    obtain ⟨hA1, -, -⟩ := ih1 Γ c F y' hc hΓ hy hsc.1 ha1 hFI hH
    obtain ⟨o1', hx1, hr1, hk1, hn1⟩ := hA1 hS'.1
    obtain ⟨y1', rfl, hH1, hF1⟩ := hn1 y1 st1 rfl
    obtain ⟨-, -, hI2⟩ := ih2 (Γ ++ letsOf s) _ _ y1' (Nat.le_trans hc (fwS_c C F c s))
      hΓ2 hr1.1 hsc2 ha2 hF1 hH1
    obtain ⟨o', hx2, hr2, hk2, hn2'⟩ := hI2 ss rfl hS'.2
    refine ⟨o', .blockCons hx1 hx2, hr2, kept_trans hsub (fwS_c C F c s) hk1 hk2, ?_⟩
    intro y2 st2 ho
    obtain ⟨y2', e1, e3, e4⟩ := hn2' y2 st2 ho
    exact ⟨y2', e1, e3, by simpa [declsOf, List.append_assoc] using e4⟩
  | @blockAbrupt y st s ss o h1 hab ih =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    simp only [ScS, ScL] at hsc
    obtain ⟨ha1, _⟩ := asg_block_cons ha
    have hB : LGoal M O2 C c0 E Γ c F y' st o (s :: ss) := by
      intro hS
      cases hm : m7 s with
      | some p =>
        obtain ⟨a0, a1⟩ := p
        rw [fwL_cons_m7 hm] at hS ⊢
        obtain ⟨rfl, o0, ho0⟩ := m7_inv hm
        have hS' := sitesOK_app hS
        obtain ⟨_, hh, hk⟩ := m7_step L R hinj hc hΓ hy ho0 hsc.1 hFI hH hS'.1 h1
        rcases hk with ⟨y1, st1, rfl⟩ | ⟨st1, hh1, rfl⟩
        · exact absurd hab id
        · exact ⟨_, hh st1 hh1 rfl _, ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
      | none =>
        rw [fwL_cons_none hm] at hS ⊢
        obtain ⟨hA1, -, -⟩ := ih Γ c F y' hc hΓ hy hsc.1 ha1 hFI hH
        by_cases hd : diverges (fwS C F c s).s = true
        · rw [ite_eq_left hd] at hS ⊢
          obtain ⟨o1', hx1, hr1, hk1, _⟩ := hA1 hS
          exact ⟨o1', .blockAbrupt hx1 (outR_abrupt hr1 hab), hr1, hk1,
            fun y1 st1 ho => absurd ho (not_normal_of_abrupt hab)⟩
        · rw [ite_eq_right hd] at hS ⊢
          obtain ⟨o1', hx1, hr1, hk1, _⟩ := hA1 (sitesOK_app hS).1
          exact ⟨o1', .blockAbrupt hx1 (outR_abrupt hr1 hab), hr1, hk1,
            fun y1 st1 ho => absurd ho (not_normal_of_abrupt hab)⟩
    refine ⟨aGoal_block hB, fun ss' hs => by cases hs; exact hB, fun ss' hs => ?_⟩
    cases hs
    intro hS
    simp only [fwInit] at hS ⊢
    obtain ⟨hA1, -, -⟩ := ih Γ c F y' hc hΓ hy hsc.1 ha1 hFI hH
    obtain ⟨o1', hx1, hr1, hk1, _⟩ := hA1 (sitesOK_app hS).1
    exact ⟨o1', .blockAbrupt hx1 (outR_abrupt hr1 hab), hr1, hk1,
      fun y1 st1 ho => absurd ho (not_normal_of_abrupt hab)⟩
  | @letSome y st st1 xs e vs he hlen =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS, fwLet] at hS ⊢
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.2 hFI hH hS
    have hnot : ∀ z, Prot C c0 Γ c z → z ∉ xs := fun z hz => prot_not_let hsc.1 hz
    refine ⟨_, .letSome e' hlen, ⟨envR_upd hy xs vs, rfl⟩, fun x hx => upd_other (hnot x hx), ?_⟩
    intro y1 st2 ho; cases ho
    exact ⟨_, rfl, letFact_holds L R e' f' (h' _ _ rfl) hnot,
      letFact_finv f' (fun x hx => Or.inl (hsc.1 x hx).2)⟩
  | @letNone y st xs =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro _
    simp only [ScS] at hsc
    simp only [fwS, fwLet]
    have hnot : ∀ z, Prot C c0 Γ c z → z ∉ xs := fun z hz => prot_not_let hsc.1 hz
    refine ⟨_, .letNone, ⟨envR_upd hy xs _, rfl⟩, fun x hx => upd_other (hnot x hx), ?_⟩
    intro y1 st2 ho; cases ho
    exact ⟨_, rfl, holds_env hFI (fun z hz => upd_other (hnot z hz)) hH, finv_app _ (Nat.le_refl _) hFI⟩
  | @letHalt y st st1 xs e hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS, fwLet] at hS ⊢
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.2 hFI hH hS
    exact ⟨_, .letHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | @assign y st st1 xs e vs he hlen =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS] at hS ⊢
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.2 hFI hH hS
    have hnot : ∀ z, Prot C c0 Γ c z → z ∉ xs := by
      intro z hz hm
      rcases hz with ⟨_, hA, _⟩ | ⟨k, hk, _, rfl⟩
      · exact hA (ha z (by simpa [asgS] using hm))
      · exact hΓ _ (hsc.1 _ hm) ⟨k, hk, rfl⟩
    refine ⟨_, .assign e' hlen, ⟨envR_upd hy xs vs, rfl⟩, fun x hx => upd_other (hnot x hx), ?_⟩
    intro y1 st2 ho; cases ho
    exact ⟨_, rfl, holds_env f' (fun z hz => upd_other (hnot z hz)) (h' _ _ rfl),
      by simpa [letsOf] using f'⟩
  | @assignHalt y st st1 xs e hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS] at hS ⊢
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.2 hFI hH hS
    exact ⟨_, .assignHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | @expr y st st1 e he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS] at hS ⊢
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc hFI hH hS
    refine ⟨_, .expr e', ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
    intro y1 st2 ho; cases ho
    exact ⟨_, rfl, h' _ _ rfl, by simpa [letsOf] using f'⟩
  | @exprHalt y st st1 e hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS] at hS ⊢
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc hFI hH hS
    exact ⟨_, .exprHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | brk =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro _
    exact ⟨_, .brk, ⟨hy, rfl⟩, fun x _ => rfl, fun y1 st2 ho => by cases ho⟩
  | cont =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro _
    exact ⟨_, .cont, ⟨hy, rfl⟩, fun x _ => rfl, fun y1 st2 ho => by cases ho⟩
  | leave =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro _
    exact ⟨_, .leave, ⟨hy, rfl⟩, fun x _ => rfl, fun y1 st2 ho => by cases ho⟩
  | @ifFalse y st st1 cnd b he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS, blockOut] at hS ⊢
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH (sitesOK_app hS).1
    refine ⟨_, .ifFalse e', ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
    intro y1 st2 ho; cases ho
    refine ⟨_, rfl, holds_sub (h' _ _ rfl) (ifF_sub _ _), ?_⟩
    exact finv_sub (finv_app _ (fwL_c C _ c b) f') (ifF_sub _ _)
  | @ifTrue y st st1 cnd b v o he hv hb ih =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS, blockOut] at hS ⊢
    have hS' := sitesOK_app hS
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH hS'.1
    obtain ⟨-, hL, -⟩ := ih Γ c _ y' hc hΓ hy hsc.2 (fun x hx => ha x (by simpa [asgS] using hx)) f' (h' _ _ rfl)
    obtain ⟨o', hx, hr, hk, hn⟩ := hL b rfl hS'.2
    refine ⟨o', .ifTrue e' hv hx, hr, hk, ?_⟩
    intro y1 st2 ho
    obtain ⟨y1', G, e1, e2, e3, e4⟩ := hn y1 st2 ho
    refine ⟨y1', e1, ?_, ?_⟩
    · simp only [e2, Option.map_some]
      exact holds_sub (dropVars_holds e3) (fun x hx => (mem_meet hx).2)
    · simp only [e2, Option.map_some, letsOf, List.append_nil]
      exact finv_sub (dropVars_finv e4 (decls_fwL C _ c b)) (fun x hx => (mem_meet hx).2)
  | @ifHalt y st st1 cnd b hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS, blockOut] at hS ⊢
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH (sitesOK_app hS).1
    exact ⟨_, .ifHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | @switchHit y st st1 e cs d v b o he hsel hb ih =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    obtain ⟨ci, hci, hcle, hsel', hsites, hsub⟩ := cases_select C (fwE C F e).F v cs c
      (if d.isNone then some (fwE C F e).F else none) d b hsel
    simp only [fwS] at hS ⊢
    have hS' := sitesOK_app hS
    have hS1 := sitesOK_app hS'.1
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH hS1.1
    have hSb : SitesOK E (fwL C (fwE C F e).F ci b).sites := by
      intro g G hm
      rcases List.mem_append.1 (hsites _ hm) with h1 | h1
      · exact hS1.2 g G h1
      · exact hS'.2 g G h1
    have hab : AsgSub C.A (.block b) := select_asg hsel (fun x hx => ha x (by simp [asgS, hx]))
      (fun x hx => ha x (by simp [asgS, hx]))
    obtain ⟨-, hL, -⟩ := ih Γ ci _ y' (Nat.le_trans hc hci) hΓ hy (select_sc hsel hsc.2.1 hsc.2.2) hab
      (finv_mono (fun x hx => hx) hci f') (h' _ _ rfl)
    obtain ⟨o', hx, hr, hk, hn⟩ := hL b rfl hSb
    refine ⟨o', .switchHit e' hsel' hx, hr, kept_trans (fun x hx => hx) hci (fun _ _ => rfl) hk, ?_⟩
    intro y1 st2 ho
    obtain ⟨y1', G, e1, e2, e3, e4⟩ := hn y1 st2 ho
    refine ⟨y1', e1, ?_⟩
    have hob : (blockOut (fwL C (fwE C F e).F ci b)).oF = some (dropVars (declsOf (fwL C (fwE C F e).F ci b).ss) G) := by
      simp [blockOut, e2]
    revert hsub hcle
    generalize (fwDef C (fwE C F e).F (fwCases C (fwE C F e).F c cs (if d.isNone = true then some (fwE C F e).F else none)).c d
      (fwCases C (fwE C F e).F c cs (if d.isNone = true then some (fwE C F e).F else none)).acc) = rd
    intro hcle hsub
    cases hacc : rd.acc with
    | none =>
      simp only [Option.getD_none]
      exact ⟨fun o a hm => by simp at hm, fun o x hm => by simp at hm⟩
    | some G0 =>
      simp only [Option.getD_some]
      have hs := hsub G0 _ hacc hob
      refine ⟨holds_sub (dropVars_holds e3) hs, ?_⟩
      exact finv_sub (finv_app _ (by simpa [blockOut] using hcle) (dropVars_finv e4 (decls_fwL C _ ci b))) hs
  | @switchMiss y st st1 e cs d v he hsel =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    have hsel' := cases_miss C (fwE C F e).F v cs c (if d.isNone then some (fwE C F e).F else none) d hsel
    have hd : d = none := select_none hsel
    subst hd
    obtain ⟨G1, h1, s1⟩ := fwCases_shrink C (fwE C F e).F c cs (fwE C F e).F
    simp only [fwS] at hS ⊢
    have hS' := sitesOK_app hS
    obtain ⟨e', f', _, h'⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH (sitesOK_app hS'.1).1
    simp only [Option.isNone_none, ite_true] at hsel' ⊢
    refine ⟨_, .switchMiss e' hsel', ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
    intro y1 st2 ho; cases ho
    refine ⟨_, rfl, ?_⟩
    simp only [fwDef, h1, Option.getD_some]
    exact ⟨holds_sub (h' _ _ rfl) s1, finv_sub (finv_app _ (fwCases_c C _ c cs _) f') s1⟩
  | @switchHalt y st st1 e cs d hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    simp only [fwS] at hS ⊢
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) F hsc.1 hFI hH
      (sitesOK_app (sitesOK_app hS).1).1
    exact ⟨_, .switchHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | @loopDone y st st1 cnd post body he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    rw [fwS_loop_sites] at hS
    rw [fwS_loop_s, fwS_loop_F, fwS_loop_c]
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH
      (sitesOK_app (sitesOK_app hS).1).1
    refine ⟨_, .loopDone e', ⟨hy, rfl⟩, fun x _ => rfl, ?_⟩
    intro y1 st2 ho; cases ho
    exact ⟨_, rfl, holds_after_ev L R he (fun off a hm => (loopW_ok hm).1) hHH,
      finv_app _ (Nat.le_trans (fwL_c C _ c body) (fwL_c C _ _ post)) hFH⟩
  | @loopHalt y st st1 cnd post body hh he =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    rw [fwS_loop_sites] at hS
    rw [fwS_loop_s]
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH
      (sitesOK_app (sitesOK_app hS).1).1
    exact ⟨_, .loopHalt e', ⟨rfl, rfl⟩, trivial, fun y1 st2 ho => by cases ho⟩
  | @loopNext y st st1 y2 st2 y3 st3 cnd post body v ob o he hv hb hnx hp hl ihb ihp ihl =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    have hsc0 := hsc
    simp only [ScS] at hsc
    have hS0 := hS
    rw [fwS_loop_sites] at hS
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    have hS1 := sitesOK_app hS
    have hS2 := sitesOK_app hS1.1
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH hS2.1
    have hH1 := holds_after_ev L R he (fun off a hm => (loopW_ok hm).1) hHH
    have haB : AsgSub C.A (.block body) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    have haP : AsgSub C.A (.block post) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    obtain ⟨-, hLb, -⟩ := ihb Γ c _ y' hc hΓ hy hsc.2.2 haB hFH hH1
    obtain ⟨ob', hxb, hrb, hkb, _⟩ := hLb body rfl hS2.2
    obtain ⟨y2', hnx', hy2⟩ := outR_next hrb hnx
    have hk2 := kept_next hkb hnx'
    have hH2 := holds_after L R hFH hb (stOf_next hnx) (fun off a hm => (loopW_ok hm).2.2) hk2 hH1
    have hcb := fwL_c C (kill (loopW C cnd post body) F) c body
    obtain ⟨-, hLp, -⟩ := ihp Γ _ _ y2' (Nat.le_trans hc hcb) hΓ hy2 hsc.2.1 haP
      (finv_mono (fun x hx => hx) hcb hFH) hH2
    obtain ⟨op', hxp, hrp, hkp, _⟩ := hLp post rfl hS1.2
    obtain ⟨y3', rfl, hy3⟩ := outR_normal hrp
    have hk3 : ∀ x, Prot C c0 Γ c x → y3' x = y' x := fun x hx =>
      (hkp x (prot_mono (fun z hz => hz) hcb hx)).trans (hk2 x hx)
    have hH3 := holds_after L R hFH hp rfl (fun off a hm => (loopW_ok hm).2.1)
      (fun x hx => hkp x (prot_mono (fun z hz => hz) hcb hx)) hH2
    obtain ⟨hAl, -, -⟩ := ihl Γ c (kill (loopW C cnd post body) F) y3' hc hΓ hy3 hsc0 ha hFH hH3
    unfold AGoal at hAl
    rw [fwS_loop_idem] at hAl
    obtain ⟨o', hxl, hrl, hkl, hnl⟩ := hAl hS0
    rw [fwS_loop_s] at hxl
    refine ⟨o', ?_, hrl, kept_trans (fun x hx => hx) (Nat.le_refl _) hk3 hkl, hnl⟩
    rw [fwS_loop_s]
    exact .loopNext e' hv hxb hnx' hxp hxl
  | @loopBreak y st st1 y2 st2 cnd post body v he hv hb ihb =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    rw [fwS_loop_sites] at hS
    rw [fwS_loop_s, fwS_loop_F, fwS_loop_c]
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    have hS1 := sitesOK_app hS
    have hS2 := sitesOK_app hS1.1
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH hS2.1
    have hH1 := holds_after_ev L R he (fun off a hm => (loopW_ok hm).1) hHH
    have haB : AsgSub C.A (.block body) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    obtain ⟨-, hLb, -⟩ := ihb Γ c _ y' hc hΓ hy hsc.2.2 haB hFH hH1
    obtain ⟨ob', hxb, hrb, hkb, _⟩ := hLb body rfl hS2.2
    obtain ⟨y2', rfl, hy2⟩ := outR_brk hrb
    refine ⟨_, .loopBreak e' hv hxb, ⟨hy2, rfl⟩, hkb, ?_⟩
    intro y1 st3 ho; cases ho
    exact ⟨_, rfl, holds_after L R hFH hb rfl (fun off a hm => (loopW_ok hm).2.2) hkb hH1,
      finv_app _ (Nat.le_trans (fwL_c C _ c body) (fwL_c C _ _ post)) hFH⟩
  | @loopBodyExit y st st1 cnd post body v o he hv hb hx ihb =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    rw [fwS_loop_sites] at hS
    rw [fwS_loop_s]
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    have hS1 := sitesOK_app hS
    have hS2 := sitesOK_app hS1.1
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH hS2.1
    have hH1 := holds_after_ev L R he (fun off a hm => (loopW_ok hm).1) hHH
    have haB : AsgSub C.A (.block body) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    obtain ⟨-, hLb, -⟩ := ihb Γ c _ y' hc hΓ hy hsc.2.2 haB hFH hH1
    obtain ⟨ob', hxb, hrb, hkb, _⟩ := hLb body rfl hS2.2
    refine ⟨ob', .loopBodyExit e' hv hxb (outR_exit hrb hx), hrb, hkb, ?_⟩
    intro y1 st3 ho; subst ho; exact absurd hx id
  | @loopPostExit y st st1 y2 st2 cnd post body v ob o he hv hb hnx hp hx ihb ihp =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    rw [fwS_loop_sites] at hS
    rw [fwS_loop_s]
    have hFH : FInv C c0 Γ c (kill (loopW C cnd post body) F) := finv_sub hFI (fun x hx => mem_kill hx)
    have hHH : Holds M y' st (kill (loopW C cnd post body) F) := holds_sub hH (fun x hx => mem_kill hx)
    have hS1 := sitesOK_app hS
    have hS2 := sitesOK_app hS1.1
    obtain ⟨e', _, _, _⟩ := (fwE_sim L R hy hΓ (c := c) he) _ hsc.1 hFH hHH hS2.1
    have hH1 := holds_after_ev L R he (fun off a hm => (loopW_ok hm).1) hHH
    have haB : AsgSub C.A (.block body) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    have haP : AsgSub C.A (.block post) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    obtain ⟨-, hLb, -⟩ := ihb Γ c _ y' hc hΓ hy hsc.2.2 haB hFH hH1
    obtain ⟨ob', hxb, hrb, hkb, _⟩ := hLb body rfl hS2.2
    obtain ⟨y2', hnx', hy2⟩ := outR_next hrb hnx
    have hk2 := kept_next hkb hnx'
    have hH2 := holds_after L R hFH hb (stOf_next hnx) (fun off a hm => (loopW_ok hm).2.2) hk2 hH1
    have hcb := fwL_c C (kill (loopW C cnd post body) F) c body
    obtain ⟨-, hLp, -⟩ := ihp Γ _ _ y2' (Nat.le_trans hc hcb) hΓ hy2 hsc.2.1 haP
      (finv_mono (fun x hx => hx) hcb hFH) hH2
    obtain ⟨op', hxp, hrp, hkp, _⟩ := hLp post rfl hS1.2
    refine ⟨op', .loopPostExit e' hv hxb hnx' hxp (outR_exit hrp hx), hrp,
      kept_trans (fun x hx => hx) hcb hk2 hkp, ?_⟩
    intro y1 st3 ho; subst ho; exact absurd hx id
  | @for_ y st y1 st1 init cnd post body o hi hl ihi ihl =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    obtain ⟨hSi, hSl⟩ := fwS_for_sites C F c init cnd post body hS
    have haI : AsgSub C.A (.block init) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    have haL : AsgSub C.A (.loop_ cnd post body) := fun x hx => ha x (by
      simp only [asgS, List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
    obtain ⟨-, -, hI⟩ := ihi Γ c F y' hc hΓ hy hsc.1 haI hFI hH
    obtain ⟨oi', hxi, hri, hki, hni⟩ := hI init rfl hSi
    obtain ⟨y1', rfl, hHi, hFi⟩ := hni y1 st1 rfl
    have hΓi : GoodΓ C c0 (Γ ++ declsOf init) := goodΓ_app hΓ (fun x hx => (scL_decls hsc.1 x hx).2)
    have hci := fwInit_c C F c init
    obtain ⟨hAl, -, -⟩ := ihl (Γ ++ declsOf init) _ _ y1' (Nat.le_trans hc hci) hΓi hri.1
      ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2⟩ haL hFi hHi
    obtain ⟨o', hxl, hrl, hkl, hnl⟩ := hAl hSl
    refine ⟨o', ?_, hrl, kept_trans (fun x hx => List.mem_append_left _ hx) hci hki hkl, ?_⟩
    · rw [fwS_for_s]
      rw [fwS_loop_s] at hxl
      exact .for_ hxi hxl
    · intro y2 st2 ho
      obtain ⟨y2', e1, e3, e4⟩ := hnl y2 st2 ho
      refine ⟨y2', e1, ?_, ?_⟩
      · rw [fwS_for_F]; exact dropVars_holds e3
      · rw [fwS_for_F, fwS_for_c]
        simp only [letsOf, List.append_nil] at e4 ⊢
        exact dropVars_finv e4 (decls_fwInit C F c init)
  | @forExit y st init cnd post body o hi hx ihi =>
    intro Γ c F y' hc hΓ hy hsc ha hFI hH
    refine nonblock (fun _ h => by cases h) ?_
    intro hS
    simp only [ScS] at hsc
    obtain ⟨hSi, _⟩ := fwS_for_sites C F c init cnd post body hS
    have haI : AsgSub C.A (.block init) := fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])
    obtain ⟨-, -, hI⟩ := ihi Γ c F y' hc hΓ hy hsc.1 haI hFI hH
    obtain ⟨oi', hxi, hri, hki, _⟩ := hI init rfl hSi
    refine ⟨oi', ?_, hri, hki, fun y1 st1 ho => by subst ho; exact absurd hx id⟩
    rw [fwS_for_s]
    exact .forExit hxi (outR_exit hri hx)

end MainSim

/-! ## The whole program -/

section Prog

variable {St H : Type}

/-! ### Scoping with names avoiding the pass's fresh names -/

mutual
theorem scS_bad {bad : Name → Prop} : ∀ {Γ : List Name} (s : Stmt), ScS (fun _ => False) Γ s →
    (∀ x ∈ namesS s, ¬ bad x) → ScS bad Γ s
  | Γ, .block ss, h, hn => by
    simp only [ScS, namesS] at h hn ⊢; exact scL_bad ss h hn
  | Γ, .letv xs (some e), h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨fun x hx => ⟨(h.1 x hx).1, hn x (List.mem_append_left _ hx)⟩, h.2⟩
  | Γ, .letv xs none, h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨fun x hx => ⟨(h.1 x hx).1, hn x hx⟩, h.2⟩
  | Γ, .assign xs e, h, _ => by simpa only [ScS] using h
  | Γ, .expr e, h, _ => by simpa only [ScS] using h
  | Γ, .if_ c b, h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨h.1, scL_bad b h.2 (fun x hx => hn x (List.mem_append_right _ hx))⟩
  | Γ, .switch e cs d, h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨h.1, scCases_bad cs h.2.1 (fun x hx => hn x (by simp [hx])),
      scOpt_bad d h.2.2 (fun x hx => hn x (by simp [hx]))⟩
  | Γ, .for_ i c p b, h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨scL_bad i h.1 (fun x hx => hn x (by simp [hx])), h.2.1,
      scL_bad p h.2.2.1 (fun x hx => hn x (by simp [hx])), scL_bad b h.2.2.2 (fun x hx => hn x (by simp [hx]))⟩
  | Γ, .loop_ c p b, h, hn => by
    simp only [ScS, namesS] at h hn ⊢
    exact ⟨h.1, scL_bad p h.2.1 (fun x hx => hn x (by simp [hx])), scL_bad b h.2.2 (fun x hx => hn x (by simp [hx]))⟩
  | Γ, .brk, _, _ => by simp only [ScS]
  | Γ, .cont, _, _ => by simp only [ScS]
  | Γ, .leave, _, _ => by simp only [ScS]
theorem scL_bad {bad : Name → Prop} : ∀ {Γ : List Name} (ss : List Stmt), ScL (fun _ => False) Γ ss →
    (∀ x ∈ namesL ss, ¬ bad x) → ScL bad Γ ss
  | Γ, [], _, _ => by simp only [ScL]
  | Γ, s :: ss, h, hn => by
    simp only [ScL, namesL] at h hn ⊢
    exact ⟨scS_bad s h.1 (fun x hx => hn x (List.mem_append_left _ hx)),
      scL_bad ss h.2 (fun x hx => hn x (List.mem_append_right _ hx))⟩
theorem scCases_bad {bad : Name → Prop} : ∀ {Γ : List Name} (cs : List (Word × List Stmt)),
    ScCases (fun _ => False) Γ cs → (∀ x ∈ namesCases cs, ¬ bad x) → ScCases bad Γ cs
  | Γ, [], _, _ => by simp only [ScCases]
  | Γ, (u, b) :: cs, h, hn => by
    simp only [ScCases, namesCases] at h hn ⊢
    exact ⟨scL_bad b h.1 (fun x hx => hn x (List.mem_append_left _ hx)),
      scCases_bad cs h.2 (fun x hx => hn x (List.mem_append_right _ hx))⟩
theorem scOpt_bad {bad : Name → Prop} : ∀ {Γ : List Name} (d : Option (List Stmt)),
    ScOpt (fun _ => False) Γ d → (∀ x ∈ namesOpt d, ¬ bad x) → ScOpt bad Γ d
  | Γ, none, _, _ => by simp only [ScOpt]
  | Γ, some b, h, hn => by
    simp only [ScOpt, namesOpt] at h hn ⊢
    exact scL_bad b h hn
end

/-! ### Function lookup -/

theorem lookup_some_mem {β : Type} : ∀ {l : List (Name × β)} {a : Name} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], a, b, h => by simp at h
  | (k, v) :: l, a, b, h => by
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (a == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_some_mem h)

theorem fwFns_none (p : Program) (S : Name → Writes) (U : Name → Bool) (E : Name → Facts) (fresh : Nat → Name) :
    ∀ (c : Nat) (fns : List (Name × FunDef)) (f : Name), fns.lookup f = none →
      (fwFns p S U E fresh c fns).2.2.lookup f = none
  | c, [], f, _ => by simp [fwFns]
  | c, (g, fd) :: rest, f, h => by
    by_cases hk : f = g
    · subst hk; simp [List.lookup] at h
    · have : (f == g) = false := by simpa using hk
      simp only [List.lookup, this] at h
      simp only [fwFns, List.lookup, this]
      exact fwFns_none p S U E fresh _ rest f h

theorem fwFns_some (p : Program) (S : Name → Writes) (U : Name → Bool) (E : Name → Facts) (fresh : Nat → Name) :
    ∀ (c : Nat) (fns : List (Name × FunDef)) (f : Name) (fd : FunDef), fns.lookup f = some fd →
      ∃ c', c ≤ c' ∧ (fwFns p S U E fresh c fns).2.2.lookup f =
          some { fd with body := (fwL (ctxOf p S U (asgL fd.body) fresh) (E f) c' fd.body).ss } ∧
        ∀ x ∈ (fwL (ctxOf p S U (asgL fd.body) fresh) (E f) c' fd.body).sites, x ∈ (fwFns p S U E fresh c fns).2.1
  | c, [], f, fd, h => by simp at h
  | c, (g, gd) :: rest, f, fd, h => by
    by_cases hk : f = g
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      refine ⟨c, Nat.le_refl _, ?_, ?_⟩
      · simp [fwFns, List.lookup, blockOut]
      · intro x hx; simp only [fwFns, blockOut]; exact List.mem_append_left _ hx
    · have : (f == g) = false := by simpa using hk
      simp only [List.lookup, this] at h
      obtain ⟨c', h1, h2, h3⟩ := fwFns_some p S U E fresh
        (fwL (ctxOf p S U (asgL gd.body) fresh) (E g) c gd.body).c rest f fd h
      refine ⟨c', Nat.le_trans (fwL_c _ _ _ _) h1, ?_, ?_⟩
      · simp only [fwFns, List.lookup, this]; exact h2
      · intro x hx; simp only [fwFns]; exact List.mem_append_right _ (h3 x hx)

theorem fwFns_c_le (p : Program) (S : Name → Writes) (U : Name → Bool) (E : Name → Facts) (fresh : Nat → Name) :
    ∀ (c : Nat) (fns : List (Name × FunDef)), c ≤ (fwFns p S U E fresh c fns).1
  | c, [] => by simp [fwFns]
  | c, (g, gd) :: rest => by
    simp only [fwFns]
    exact Nat.le_trans (fwL_c _ _ _ _) (fwFns_c_le p S U E fresh _ rest)

/-! ### Oracles of the program -/

theorem progY_builtin {B : Oracle St H} {fs : Name → Option FunDef} {f : Name} (hf : fs f = none) :
    ∀ {n : Nat} {vs : List Word} {st : St} {r : Res St H}, ProgY B fs n f vs st r → B f vs st r
  | 0, _, _, _, h => h.2
  | _ + 1, _, _, _, h => by
    rcases h with ⟨_, hb⟩ | ⟨fd, hfd, _⟩
    · exact hb
    · rw [hf] at hfd; cases hfd

theorem progY_of_builtin {B : Oracle St H} {fs : Name → Option FunDef} {f : Name} (hf : fs f = none) :
    ∀ {n : Nat} {vs : List Word} {st : St} {r : Res St H}, B f vs st r → ProgY B fs n f vs st r
  | 0, _, _, _, h => ⟨hf, h⟩
  | _ + 1, _, _, _, h => Or.inl ⟨hf, h⟩

/-- Summary soundness: a call returns having written only within its
summary, when the summaries pass the post-fixed-point check. -/
theorem summ_sound {M : Mem St} {B : Oracle St H} (L : Laws M B) (p : Program) (S : Name → Writes)
    (hres : ∀ f ∈ reserved, p.fs f = none) (hS : summOK p S = true) :
    ∀ n f vs st st' outs ws, (p.fs f).isSome = true → S f = some ws → ProgY B p.fs n f vs st (.val st' outs) →
      ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt M st off v → FactAt M st' off v
  | 0, f, vs, st, st', outs, ws, hf, _, h, _, _, _, _ => by
    rw [h.1] at hf; cases hf
  | n + 1, f, vs, st, st', outs, ws, hf, hw, h, off, v, hs, hv => by
    rcases h with ⟨hn, _⟩ | ⟨fd, hfd, hc⟩
    · rw [hn] at hf; cases hf
    · have FH : FrameHyp M B (ProgY B p.fs n) p.fs (userOf p) S :=
        ⟨fun _ => rfl, fun f vs st r hf h => progY_builtin hf h, summ_sound L p S hres hS n, hres⟩
      have hm := lookup_some_mem hfd
      have hall := List.all_eq_true.1 hS (f, fd) hm
      have hok : OkS (userOf p) S off (.block fd.body) := by
        simp only [hw] at hall
        cases hb : blockW (userOf p) S fd.body (some []) with
        | none => rw [hb] at hall; simp [wle] at hall
        | some x =>
          rw [hb] at hall
          simp only [wle, List.all_eq_true] at hall
          have hsafe : Safe off (stmtW (userOf p) S (.block fd.body) (some [])) := by
            refine ⟨x, ?_, fun r hr => hs r ?_⟩
            · simpa [stmtW, blockW] using hb
            · simpa using hall r hr
          exact (stmtW_safe _ _ _ _ _ hsafe).1
      cases hc with
      | done he => exact exec_frame L FH he st' rfl hok v hv
      | leave he => exact exec_frame L FH he st' rfl hok v hv

theorem summaries_sound {M : Mem St} {B : Oracle St H} (L : Laws M B) (p : Program)
    (hres : ∀ f ∈ reserved, p.fs f = none) :
    ∀ n f vs st st' outs ws, (p.fs f).isSome = true → summaries p f = some ws →
      ProgY B p.fs n f vs st (.val st' outs) →
      ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt M st off v → FactAt M st' off v := by
  intro n f vs st st' outs ws hf hw
  unfold summaries at hw
  split at hw
  · rename_i hok
    exact summ_sound L p _ hres hok n f vs st st' outs ws hf hw
  · cases hw

end Prog

/-! ## A concrete byte model satisfies the memory laws

Memory is a byte array with `msize`; `mload`/`mstore` read and write 32
bytes big-endian (`MemoryProof.Spec`) and expand memory to the next word
boundary when the bytes touched are not yet covered. -/

section Concrete

variable {H : Type}

structure BSt where
  mem : Nat → Nat
  msize : Nat

/-- The abstract view: covered means below msize. -/
def bmem : Mem BSt := ⟨BSt.mem, fun st o => o + 32 ≤ st.msize⟩

/-- Memory expansion for an access of 32 bytes at `o`. -/
def expand (st : BSt) (o : Nat) : BSt :=
  if o + 32 ≤ st.msize then st else ⟨st.mem, 32 * ((o + 63) / 32)⟩

/-- `mload` and `mstore` in the byte model. -/
def BMem : Oracle BSt H := fun f vs st r =>
  if f = "mload" then
    match vs with
    | [o] => r = .val (expand st o) [MemoryProof.Spec.mload st.mem o]
    | _ => False
  else if f = "mstore" then
    match vs with
    | [o, v] => v < 2 ^ 256 ∧ r = .val ⟨MemoryProof.Spec.mstore st.mem o v, (expand st o).msize⟩ []
    | _ => False
  else False

theorem expand_mem (st : BSt) (o : Nat) : (expand st o).mem = st.mem := by
  unfold expand; split <;> rfl

theorem expand_cov (st : BSt) (o : Nat) : o + 32 ≤ (expand st o).msize := by
  unfold expand; split
  · assumption
  · show o + 32 ≤ 32 * ((o + 63) / 32); omega

theorem expand_grows (st : BSt) (o : Nat) : st.msize ≤ (expand st o).msize := by
  unfold expand; split
  · exact Nat.le_refl _
  · rename_i h; show st.msize ≤ 32 * ((o + 63) / 32); omega

/-- The `mload` law holds in the byte model. -/
theorem concrete_mload : ∀ o st (r : Res BSt H), BMem "mload" [o] st r →
    ∃ st' v, r = .val st' [v] ∧ FactAt bmem st' o v ∧ (bmem.cov st o → st' = st) := by
  intro o st r h
  simp only [BMem, ite_true] at h
  subst h
  refine ⟨_, _, rfl, ⟨expand_cov st o, by simp [bmem, expand_mem]⟩, ?_⟩
  intro hc
  unfold expand
  exact ite_eq_left hc

/-- The `mstore` law holds in the byte model. -/
theorem concrete_mstore : ∀ o v st st' outs, (BMem (H := H) "mstore" [o, v] st (.val st' outs) : Prop) →
    FactAt bmem st' o v := by
  intro o v st st' outs h
  have hne : ("mstore" : String) ≠ "mload" := by decide
  simp only [BMem, hne, ite_false, ite_true] at h
  obtain ⟨hv, hr⟩ := h
  injection hr with h1 h2
  subst h1
  exact ⟨expand_cov st o, PassesProof.mload_mstore _ _ _ hv⟩

theorem disj_aux (off o w : Nat) (hlt : o + 32 < w) (ho : ¬(off < o + 32 ∧ o < min (off + 32) (w - 1))) :
    off + 32 ≤ o ∨ o + 32 ≤ off := by
  rw [Nat.min_def] at ho
  split at ho <;> omega

/-- The frame law for `mstore` holds in the byte model: a fact at an offset
the stored range does not overlap survives. -/
theorem concrete_frame_mstore : ∀ la vs st st' outs ws, Consistent la vs → bwrites "mstore" la = some ws →
    (BMem (H := H) "mstore" vs st (.val st' outs) : Prop) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt bmem st off v → FactAt bmem st' off v := by
  intro la vs st st' outs ws hc hw h off v hs hf
  have hne : ("mstore" : String) ≠ "mload" := by decide
  simp only [BMem, hne, ite_false, ite_true] at h
  match vs, h with
  | [o, x], ⟨_, hr⟩ =>
    injection hr with h1 h2
    subst h1
    cases hc with
    | cons ha hc2 =>
      cases hc2 with
      | cons _ hc3 =>
        cases hc3
        rcases ha with rfl | rfl
        · simp [bwrites] at hw
        · simp only [bwrites] at hw
          split at hw
          · rename_i hlt
            injection hw with hw
            subst hw
            have ho := hs _ List.mem_cons_self
            simp only [overlaps, decide_eq_false_iff_not] at ho
            have hd : off + 32 ≤ o ∨ o + 32 ≤ off := disj_aux off o W hlt ho
            refine ⟨Nat.le_trans hf.1 (expand_grows st o), ?_⟩
            show MemoryProof.Spec.mload (MemoryProof.Spec.mstore st.mem o x) off = v
            rw [PassesProof.mload_mstore_disjoint _ _ _ _ hd]
            exact hf.2
          · cases hw

/-- The frame law for `mload` holds in the byte model: it writes nothing. -/
theorem concrete_frame_mload : ∀ o st st' outs, (BMem (H := H) "mload" [o] st (.val st' outs) : Prop) →
    ∀ off v, FactAt bmem st off v → FactAt bmem st' off v := by
  intro o st st' outs h off v hf
  simp only [BMem, ite_true] at h
  injection h with h1 h2
  subst h1
  exact ⟨Nat.le_trans hf.1 (expand_grows st o), by simp only [bmem, expand_mem]; exact hf.2⟩

end Concrete

/-! ## Main theorem -/

section Final

variable {St H : Type}

/-- Well-formed input: the names the pass treats as builtins are not
defined by the program, and every block obeys Yul's scoping (reads and
assignments of variables in scope, `let` of a name not in scope: Yul
forbids shadowing). Function bodies start with their parameters and return
variables in scope. -/
structure WF (p : Program) : Prop where
  reservedNone : ∀ f ∈ reserved, p.fs f = none
  code : ScL (fun _ => False) [] p.code
  bodies : ∀ g fd, (g, fd) ∈ p.fns → ScL (fun _ => False) (fd.params ++ fd.rets) fd.body

/-- The fresh names of M7 (H-fresh): distinct for distinct indices from
`c0` on, and none of them already a name of the program. -/
def FreshOK (fresh : Nat → Name) (c0 : Nat) (p : Program) : Prop :=
  (∀ k k', c0 ≤ k → c0 ≤ k' → fresh k = fresh k' → k = k') ∧ ∀ k, c0 ≤ k → fresh k ∉ namesP p

theorem names_code {p : Program} {x : Name} (h : x ∈ namesL p.code) : x ∈ namesP p := by
  simp [namesP, h]

theorem names_fn {p : Program} {g : Name} {fd : FunDef} (hm : (g, fd) ∈ p.fns) {x : Name}
    (h : x ∈ fd.params ∨ x ∈ fd.rets ∨ x ∈ namesL fd.body) : x ∈ namesP p := by
  simp only [namesP, List.mem_append, List.mem_flatten, List.mem_map]
  refine Or.inr ⟨_, ⟨(g, fd), hm, rfl⟩, ?_⟩
  simp only [List.cons_append, List.mem_cons, List.mem_append]
  rcases h with h | h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

/-! ### Entry facts at a fixed point

memfwd.rs iterates `entryStep` from no facts until a round changes nothing,
at most `|fns| + 1` times, as `entries` does (`entryIter_fix`: at a fixed
point every later round repeats it). `entryOK_of_fix`: at a fixed point the
check `entryOK` passes, so `entries` is the fixed point whenever the
iteration reaches one within its bound. -/

theorem entryIter_fix (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program)
    {E : Name → Facts} (h : entryStep fresh c0 S p E = E) : ∀ k, entryIter fresh c0 S p k E = E
  | 0 => rfl
  | k + 1 => by simp only [entryIter, h]; exact entryIter_fix fresh c0 S p h k

theorem foldl_meet_mem : ∀ (fs : List Facts) (f : Facts) (x : Word × Atom),
    x ∈ fs.foldl meet f → x ∈ f ∧ ∀ g ∈ fs, x ∈ g
  | [], _, _, h => ⟨h, fun _ hg => absurd hg List.not_mem_nil⟩
  | g :: fs, f, x, h => by
    simp only [List.foldl] at h
    obtain ⟨h1, h2⟩ := foldl_meet_mem fs (meet f g) x h
    obtain ⟨h3, h4⟩ := mem_meet h1
    refine ⟨h3, fun g' hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h4
    · exact h2 g' hg

theorem meetAll_mem {l : List Facts} {x : Word × Atom} (h : x ∈ meetAll l) : ∀ g ∈ l, x ∈ g := by
  cases l with
  | nil => intro _ hg; exact absurd hg List.not_mem_nil
  | cons f fs =>
    obtain ⟨h1, h2⟩ := foldl_meet_mem fs f x h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h1
    · exact h2 g hg

/-- **At a fixed point the entry check passes.** -/
theorem entryOK_of_fix (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program)
    {E : Name → Facts} (h : entryStep fresh c0 S p E = E) : entryOK fresh c0 S p E = true := by
  have hE : ∀ g, E g = entryStep fresh c0 S p E g := fun g => by rw [h]
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun q hq x hx => ?_, fun q _ => ⟨fun x hx => ?_, ?_⟩⟩
  · rw [hE] at hx
    simp only [entryStep] at hx
    split at hx
    · have hm := (mem_lits hx).1
      have := meetAll_mem hm q.2 (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simp⟩, rfl⟩)
      simpa using this
    · exact absurd hx List.not_mem_nil
  · rw [hE] at hx
    simp only [entryStep] at hx
    split at hx
    · exact (mem_lits hx).2
    · exact absurd hx List.not_mem_nil
  · rw [hE]
    simp only [entryStep]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp [hc.1.1]
    · simp

/-- `entries` is the iteration's fixed point whenever one is reached within
the bound. -/
theorem entries_fix (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) {k : Nat}
    (hk : k ≤ p.fns.length + 1)
    (h : entryStep fresh c0 S p (entryIter fresh c0 S p k (fun _ => [])) = entryIter fresh c0 S p k (fun _ => [])) :
    entries fresh c0 S p = entryIter fresh c0 S p k (fun _ => []) := by
  have hsplit : ∀ m, entryIter fresh c0 S p (k + m) (fun _ => []) =
      entryIter fresh c0 S p m (entryIter fresh c0 S p k (fun _ => [])) := by
    intro m
    have gen : ∀ k (E : Name → Facts), entryIter fresh c0 S p (k + m) E =
        entryIter fresh c0 S p m (entryIter fresh c0 S p k E) := by
      intro k
      induction k with
      | zero => intro E; simp [entryIter]
      | succ k ih =>
        intro E
        rw [show k + 1 + m = (k + m) + 1 by omega]
        simp only [entryIter]
        exact ih _
    exact gen k _
  have he : entryIter fresh c0 S p (p.fns.length + 1) (fun _ => []) = entryIter fresh c0 S p k (fun _ => []) := by
    obtain ⟨m, hm⟩ : ∃ m, p.fns.length + 1 = k + m := ⟨p.fns.length + 1 - k, by omega⟩
    rw [hm, hsplit, entryIter_fix fresh c0 S p h]
  unfold entries
  simp only [he, entryOK_of_fix fresh c0 S p h, ↓reduceIte]

theorem entries_ok (fresh : Nat → Name) (c0 : Nat) (S : Name → Writes) (p : Program) :
    SitesOK (entries fresh c0 S p) (memfwdWith fresh c0 S (uniqOf p) (entries fresh c0 S p) p).2 ∧
    (∀ q ∈ p.fns, ∀ x ∈ entries fresh c0 S p q.1, isLitAtom x.2 = true) ∧
    (∀ q ∈ p.fns, uniqOf p q.1 = false → entries fresh c0 S p q.1 = []) := by
  by_cases h : entryOK fresh c0 S p (entryIter fresh c0 S p (p.fns.length + 1) (fun _ => [])) = true
  · have he : entries fresh c0 S p = entryIter fresh c0 S p (p.fns.length + 1) (fun _ => []) := by
      unfold entries; simp only [h, ite_true]
    rw [he]
    simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨?_, ?_, ?_⟩
    · intro g G hm x hx
      have := h.1 (g, G) hm x hx
      simpa using this
    · intro q hq x hx
      have := (h.2 q hq).1
      exact this x hx
    · intro q hq hu
      have := (h.2 q hq).2
      simp only [hu, Bool.false_or, List.isEmpty_iff] at this
      exact this
  · have he : entries fresh c0 S p = fun _ => [] := by
      unfold entries; simp only [h, ite_false]; rfl
    rw [he]
    exact ⟨fun g G _ x hx => by simp at hx, fun q _ x hx => by simp at hx, fun _ _ _ => rfl⟩

/-- What a call needs before it: the same state, and the callee's entry
facts. -/
def Pre (M : Mem St) (p : Program) (E : Name → Facts) : Name → List Word → St → St → Prop :=
  fun f _ st st' => st = st' ∧ ((p.fs f).isSome = true → HoldsL M st (E f))

theorem outR_leave {C : Ctx} {c0 : Nat} {y : Name → Word} {st : St} {o' : OutY St H}
    (h : OutR C c0 (.leave y st) o') : ∃ y', o' = .leave y' st ∧ EnvR C c0 y y' := by
  cases o' <;> simp only [OutR] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨_, rfl, h1⟩

theorem outR_halt {C : Ctx} {c0 : Nat} {st : St} {hh : H} {o' : OutY St H}
    (h : OutR C c0 (.halt st hh) o') : o' = .halt st hh := by
  cases o' <;> simp only [OutR] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem outObs_of_outR {C : Ctx} {c0 : Nat} {o o' : OutY St H} (h : OutR C c0 o o') : OutObs Eq o o' := by
  cases o <;> cases o' <;> simp only [OutR, OutObs] at h ⊢
  all_goals first
    | exact h.2.symm
    | exact ⟨h.1.symm, h.2⟩
    | exact h.elim

/-- **memfwd is correct**, for any fresh-name supply meeting H-fresh: from
the same state, every run of the program at call depth `n` is matched by a
run of the rewritten program at the same depth ending in the same kind of
outcome and the same state. -/
theorem memfwdWith_sim {M : Mem St} {B : Oracle St H} (L : Laws M B) (p : Program) (fresh : Nat → Name)
    (c0 : Nat) (hfr : FreshOK fresh c0 p) (hwf : WF p) :
    Simulates B Eq Eq p (memfwdWith fresh c0 (summaries p) (uniqOf p) (entries fresh c0 (summaries p) p) p).1 := by
  obtain ⟨hsites, hlit, hnu⟩ := entries_ok fresh c0 (summaries p) p
  generalize hE : entries fresh c0 (summaries p) p = E at hsites hlit hnu
  generalize hS : summaries p = S at hsites hlit hnu hE
  subst hE
  have hfs' : ∀ f, (memfwdWith fresh c0 S (uniqOf p) (entries fresh c0 S p) p).1.fs f =
      (fwFns p S (uniqOf p) (entries fresh c0 S p) fresh
        (fwL (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code).c p.fns).2.2.lookup f := fun f => rfl
  generalize entries fresh c0 S p = E at hsites hlit hnu hfs' ⊢
  have hsplit : SitesOK E (fwL (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code).sites ∧
      SitesOK E (fwFns p S (uniqOf p) E fresh
        (fwL (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code).c p.fns).2.1 := by
    have := sitesOK_app hsites
    exact this
  generalize hp' : (memfwdWith fresh c0 S (uniqOf p) E p).1 = p' at hfs'
  have hcode' : p'.code = (fwL (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code).ss := by
    rw [← hp']; rfl
  have hnot : ∀ (A : List Name) x, x ∈ namesP p → ¬ Bad (ctxOf p S (uniqOf p) A fresh) c0 x := by
    rintro A x hx ⟨k, hk, he⟩
    exact hfr.2 k hk (by simp only [ctxOf] at he; rw [he]; exact hx)
  have hnone : ∀ f, p.fs f = none → p'.fs f = none := by
    intro f hf; rw [hfs']; exact fwFns_none _ _ _ _ _ _ _ f hf
  have hres := hwf.reservedNone
  have mkOrc : ∀ (A : List Name) (n : Nat), OSim (ProgY B p.fs n) (ProgY B p'.fs n) (Pre M p E) Eq →
      Orc M B (ProgY B p.fs n) (ProgY B p'.fs n) p.fs (ctxOf p S (uniqOf p) A fresh) E := by
    intro A n hsim
    refine ⟨fun _ => rfl, fun f vs st r hf h => progY_builtin hf h,
      fun f vs st r hf h => progY_of_builtin (hnone f hf) h,
      fun f vs st r hf h => progY_builtin (hnone f hf) h, ?_, ?_, ?_, hres⟩
    · intro f vs st r _ ho hl
      obtain ⟨r', h', rfl⟩ := hsim f vs st st r ho ⟨rfl, fun _ => hl⟩
      exact h'
    · intro f vs st st' outs ws hf hw ho
      rw [← hS] at hw
      exact summaries_sound L p hres n f vs st st' outs ws hf hw ho
    · intro f hf hu
      cases hfd : p.fs f with
      | none => rw [hfd] at hf; cases hf
      | some fd => exact hnu (f, fd) (lookup_some_mem hfd) hu
  have hosim : ∀ n, OSim (ProgY B p.fs n) (ProgY B p'.fs n) (Pre M p E) Eq := by
    refine prog_osim hnone (fun f vs st st' r _ hb hp => ⟨r, hp.1 ▸ hb, rfl⟩) ?_
    intro n ih f fd vs st st' r hf hc hp
    obtain ⟨rfl, hpre⟩ := hp
    obtain ⟨c', hc', hlk, hsub⟩ := fwFns_some p S (uniqOf p) E fresh
      (fwL (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code).c p.fns f fd hf
    have R := mkOrc (asgL fd.body) n ih
    have hm := lookup_some_mem hf
    have hHL : HoldsL M st (E f) := hpre (by rw [hf]; rfl)
    have hlitf := hlit (f, fd) hm
    have hH : Holds M (frameY fd vs) st (E f) := by
      intro o a hma
      cases a with
      | lit v => exact hHL o v hma
      | var x => exact absurd (hlitf _ hma) (by simp [isLitAtom])
    have hFI : FInv (ctxOf p S (uniqOf p) (asgL fd.body) fresh) c0 (fd.params ++ fd.rets) c' (E f) :=
      fun o x hma => absurd (hlitf _ hma) (by simp [isLitAtom])
    have hc0 : c0 ≤ c' := Nat.le_trans (fwL_c (ctxOf p S (uniqOf p) (asgL p.code) fresh) [] c0 p.code) hc'
    have hΓ : GoodΓ (ctxOf p S (uniqOf p) (asgL fd.body) fresh) c0 (fd.params ++ fd.rets) := by
      intro x hx
      apply hnot _ x
      rcases List.mem_append.1 hx with h | h
      · exact names_fn hm (Or.inl h)
      · exact names_fn hm (Or.inr (Or.inl h))
    have hsc : ScS (Bad (ctxOf p S (uniqOf p) (asgL fd.body) fresh) c0) (fd.params ++ fd.rets) (.block fd.body) :=
      scL_bad fd.body (hwf.bodies f fd hm) (fun x hx => hnot _ x (names_fn hm (Or.inr (Or.inr hx))))
    have hasg : AsgSub (ctxOf p S (uniqOf p) (asgL fd.body) fresh).A (.block fd.body) :=
      fun x hx => by simpa [asgS, ctxOf] using hx
    have hSb : SitesOK E (fwL (ctxOf p S (uniqOf p) (asgL fd.body) fresh) (E f) c' fd.body).sites :=
      sitesOK_sub hsplit.2 hsub
    have hrets : ∀ (y y' : Name → Word), EnvR (ctxOf p S (uniqOf p) (asgL fd.body) fresh) c0 y y' →
        fd.rets.map y' = fd.rets.map y := by
      intro y y' hy
      apply List.map_congr_left
      intro x hx
      exact hy x (hnot _ x (names_fn hm (Or.inr (Or.inl hx))))
    rw [hfs']
    cases hc with
    | done he =>
      obtain ⟨-, hL, -⟩ := stmt_sim L R hfr.1 he (fd.params ++ fd.rets) c' (E f) (frameY fd vs) hc0 hΓ
        (fun _ _ => rfl) hsc hasg hFI hH
      obtain ⟨o', hx, hr, _, _⟩ := hL fd.body rfl hSb
      obtain ⟨y', rfl, hy⟩ := outR_normal hr
      refine ⟨_, _, hlk, CallY.done hx, ?_⟩
      simp only [hrets _ _ hy]
    | leave he =>
      obtain ⟨-, hL, -⟩ := stmt_sim L R hfr.1 he (fd.params ++ fd.rets) c' (E f) (frameY fd vs) hc0 hΓ
        (fun _ _ => rfl) hsc hasg hFI hH
      obtain ⟨o', hx, hr, _, _⟩ := hL fd.body rfl hSb
      obtain ⟨y', rfl, hy⟩ := outR_leave hr
      refine ⟨_, _, hlk, CallY.leave hx, ?_⟩
      simp only [hrets _ _ hy]
    | halt he =>
      obtain ⟨-, hL, -⟩ := stmt_sim L R hfr.1 he (fd.params ++ fd.rets) c' (E f) (frameY fd vs) hc0 hΓ
        (fun _ _ => rfl) hsc hasg hFI hH
      obtain ⟨o', hx, hr, _, _⟩ := hL fd.body rfl hSb
      rw [outR_halt hr] at hx
      exact ⟨_, _, hlk, CallY.halt hx, rfl⟩
  intro n y st st' o hst hx
  subst hst
  have R := mkOrc (asgL p.code) n (hosim n)
  obtain ⟨-, hL, -⟩ := stmt_sim L R hfr.1 hx [] c0 [] y (Nat.le_refl _) (fun x hx => by simp at hx)
    (fun _ _ => rfl) (scL_bad p.code hwf.code (fun x hx => hnot _ x (names_code hx)))
    (fun x hx => by simpa [asgS, ctxOf] using hx) (fun o x hm => by simp at hm) (fun o a hm => by simp at hm)
  obtain ⟨o', hx', hr, _, _⟩ := hL p.code rfl hsplit.1
  refine ⟨o', ?_, outObs_of_outR hr⟩
  rw [hcode']
  exact hx'

/-- **memfwd is correct** (`PipelineProof.memfwd_correct`). -/
theorem memfwd_correct' {M : Mem St} {B : Oracle St H} (L : Laws M B) (p : Program)
    (hfresh : FreshOK freshName (freshStart p) p) (hwf : WF p) : Simulates B Eq Eq p (memfwdProg p) :=
  memfwdWith_sim L p freshName (freshStart p) hfresh hwf

end Final

/-! ## H-fresh holds for `freshName` from `freshStart` -/

section Fresh

theorem freshName_toList (k : Nat) : (freshName k).toList = "_hd_w".toList ++ Nat.toDigits 10 k := by
  simp [freshName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr]

theorem takeWhile_all {p : Char → Bool} : ∀ (l : List Char), (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons_of_pos (h a List.mem_cons_self),
      takeWhile_all l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem parseFresh_freshName (k : Nat) : parseFresh (freshName k) = some k := by
  have hl : ("_hd_w".toList).length = 5 := by decide
  unfold parseFresh
  simp only [freshName_toList]
  rw [ite_eq_left (by rw [List.take_left' hl])]
  rw [List.drop_left' hl]
  have hd : (Nat.toDigits 10 k).takeWhile Char.isDigit = Nat.toDigits 10 k := by
    exact takeWhile_all _ (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  simp only [hd]
  rw [ite_eq_right (by simp [Nat.toDigits_ne_nil])]
  simp

theorem freshName_inj {k k' : Nat} (h : freshName k = freshName k') : k = k' := by
  have := parseFresh_freshName k
  rw [h, parseFresh_freshName k'] at this
  exact (Option.some.inj this).symm

theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl _, fun x hx => by simp at hx⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
    refine ⟨Nat.le_trans (Nat.le_max_left a b) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right a x) h1
    · exact h2 x hx

theorem lt_freshStart {p : Program} {k : Nat} (h : freshName k ∈ namesP p) : k < freshStart p := by
  have hm : k ∈ (namesP p).filterMap parseFresh :=
    List.mem_filterMap.2 ⟨_, h, parseFresh_freshName k⟩
  unfold freshStart
  split
  · rename_i he; rw [he] at hm; simp at hm
  · rename_i k0 ks he
    rw [he] at hm
    obtain ⟨h1, h2⟩ := le_foldl_max ks k0
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Nat.lt_succ_of_le h1
    · exact Nat.lt_succ_of_le (h2 k hm)

/-- H-fresh holds for the pass's own fresh names. -/
theorem freshOK_freshName (p : Program) : FreshOK freshName (freshStart p) p :=
  ⟨fun k k' _ _ h => freshName_inj h, fun k hk hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (lt_freshStart hm) hk)⟩

end Fresh

end Hyperdrive.PipelineProof.MemFwd

namespace Hyperdrive.PipelineProof

open MemFwd

/-- **memfwd is correct.** Under the named memory laws of the builtins
(`Laws`: mload, mstore, frame, halt, mguard, and H-M6 as slot64/slot32) and
well-formed input (`WF`: reserved names not defined, Yul scoping), the
rewritten program simulates the original: from the same state, every run at
call depth `n` is matched by a run of `memfwdProg p` ending in the same kind
of outcome and the same state. -/
theorem memfwd_correct {St H : Type} {M : Mem St} {B : Oracle St H} (L : Laws M B) (p : Program)
    (hwf : MemFwd.WF p) : Simulates B Eq Eq p (memfwdProg p) :=
  memfwd_correct' L p (freshOK_freshName p) hwf

end Hyperdrive.PipelineProof
