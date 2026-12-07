import Hyperdrive.Render
import Hyperdrive.Word
import Hyperdrive.Memory

/-!
# `hddiff`: run the Lean models on concrete inputs

The differential check between the Lean transcriptions and the code they
transcribe (`crates/hd-lower/tests/lean_diff.rs`, `crates/hd-cairo/tests/lean_diff.rs`).

- `hddiff print`: reads Yul programs (one per line, the token form below)
  and prints, for each, the Cairo text the Lean lowering + printer +
  renderer produce, followed by a line `<<<END>>>`.
- `hddiff runtime <seed> <n>`: prints `n` random and edge inputs per
  runtime function with the outputs the Lean model gives, as records for
  the Cairo `check` function the runtime test runs on the Cairo VM.

To check another model, add a `Suite` to `suites` (runtime) or extend the
token form (lowering passes).

Token form: `P <nfuns> <fun>* <nstmts> <stmt>*`, where a function is
`<name> <np> <param>* <nr> <ret>* <nstmts> <stmt>*`; statements:
`B k s*` block, `D k x* 0` / `D k x* 1 e` let, `A k x* e` assign, `E e`,
`I e k s*` if, `S e nc (v k s*)* 0` / `.. 1 k s*` switch, `F ki s* e kp s* kb s*`
for, `K` break, `N` continue, `R` leave; expressions `L n`, `V x`, `C f k e*`.
-/

open Hyperdrive Hyperdrive.Surface

namespace Diff

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match (← get) with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of input"

def nat : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => throw s!"expected a number, got {t}"

def many {α : Type} (p : P α) : P (List α) := do
  let k ← nat
  let mut out := []
  for _ in [0:k] do
    out := out ++ [← p]
  pure out

partial def expr : P Expr := do
  match (← tok) with
  | "L" => return .lit (← nat)
  | "V" => return .var (← tok)
  | "C" => let f ← tok; return .call f (← many expr)
  | t => throw s!"bad expression token {t}"

partial def stmt : P Stmt := do
  match (← tok) with
  | "B" => return .block (← many stmt)
  | "D" =>
    let xs ← many tok
    if (← nat) = 1 then return .letv xs (some (← expr)) else return .letv xs none
  | "A" => let xs ← many tok; return .assign xs (← expr)
  | "E" => return .expr (← expr)
  | "I" => let c ← expr; return .if_ c (← many stmt)
  | "S" =>
    let e ← expr
    let cs ← many (do let v ← nat; let b ← many stmt; pure (v, b))
    if (← nat) = 1 then return .switch e cs (some (← many stmt)) else return .switch e cs none
  | "F" =>
    let i ← many stmt
    let c ← expr
    let p ← many stmt
    return .for_ i c p (← many stmt)
  | "K" => return .brk
  | "N" => return .cont
  | "R" => return .leave
  | t => throw s!"bad statement token {t}"

def fn : P (Name × FunDef) := do
  let n ← tok
  let ps ← many tok
  let rs ← many tok
  let b ← many stmt
  pure (n, { params := ps, rets := rs, body := b })

def prog : P (List (Name × FunDef) × List Stmt) := do
  match (← tok) with
  | "P" => let fs ← many fn; let code ← many stmt; pure (fs, code)
  | t => throw s!"expected P, got {t}"

def printOne (line : String) : String :=
  let toks := (line.splitOn " ").filter (· ≠ "")
  match prog.run toks with
  | .ok ((fs, code), _) => renderObject fs code
  | .error e => "<<<ERROR " ++ e ++ ">>>\n"

/-! ## Runtime suites -/

/-- A deterministic generator (64-bit LCG). -/
structure Gen where
  s : Nat

def Gen.next (g : Gen) : Nat × Gen :=
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s, ⟨s⟩)

def W : Nat := 2 ^ 256

/-- Interesting words: 0, 1, small, 2^k +- 1, the sign bit, all ones. -/
def edges : List Nat :=
  [0, 1, 2, 3, 7, 8, 31, 32, 33, 255, 256, 2 ^ 127, 2 ^ 128 - 1, 2 ^ 128, 2 ^ 128 + 1,
   2 ^ 255 - 1, 2 ^ 255, 2 ^ 255 + 1, W - 2, W - 1, 2 ^ 251 + 17 * 2 ^ 192 + 1, 2 ^ 64]

/-- A random word: random bits of a random width, or an edge, or a small shift. -/
def Gen.word (g : Gen) : Nat × Gen := Id.run do
  let (a, g) := g.next
  let mode := a % 5
  if mode = 0 then return (edges.getD (a / 8 % edges.length) 0, g)
  if mode = 1 then return (a / 8 % 300, g)
  let mut v := 0
  let mut g := g
  for _ in [0:4] do
    let (b, g') := g.next
    v := v * 2 ^ 64 + b
    g := g'
  let width := a / 8 % 257
  return (v % 2 ^ width, g)

def boolW (b : Bool) : Nat := if b then 1 else 0

/-- Word functions of `rt::word` against `WordProof.Rt`; the index is the
opcode `check` in `crates/hd-cairo/tests/lean_diff.rs` dispatches on. -/
def wordOps : List (String × (Nat → Nat → Nat → Nat)) :=
  [("sdiv", fun x y _ => WordProof.Rt.sdiv x y),
   ("smod", fun x y _ => WordProof.Rt.smod x y),
   ("slt", fun x y _ => boolW (WordProof.Rt.slt x y)),
   ("shl", fun x y _ => WordProof.Rt.shl x y),
   ("shr", fun x y _ => WordProof.Rt.shr x y),
   ("sar", fun x y _ => WordProof.Rt.sar x y),
   ("byte", fun x y _ => WordProof.Rt.byte x y),
   ("addmod", fun x y z => WordProof.Rt.addmod x y z),
   ("exp", fun x y _ => WordProof.Rt.exp x y),
   ("signextend", fun x y _ => WordProof.Rt.signextend x y),
   ("not", fun x _ _ => WordProof.Rt.not x),
   ("iszero", fun x _ _ => boolW (WordProof.Rt.is_zero x)),
   ("sub", fun x y _ => WordProof.Rt.wsub x y)]

/-- A word as two felts (low, high). -/
def wf (v : Nat) : List Nat := [v % 2 ^ 128, v / 2 ^ 128]

/-- One runtime suite: emits records (felts) for `check`; returns the next
case id. Record tags: 0 word, 1 memory. -/
structure Suite where
  name : String
  run : Gen → Nat → Nat → List Nat × Gen × Nat

/-- Record `[0, op, x, y, z, expected, id]` (words as two felts). -/
def wordSuite : Suite where
  name := "word"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    let mut op := 0
    for (name, f) in wordOps do
      for _ in [0:n] do
        let (x, g1) := g.word
        let (y, g2) := g1.word
        let (z, g3) := g2.word
        g := g3
        -- Shift amounts and byte indices are mostly small, to hit every branch.
        let x := if name ∈ ["shl", "shr", "sar", "byte", "signextend"] ∧ x ≥ 300 ∧ id % 4 ≠ 0 then x % 300 else x
        out := out ++ ([0, op] ++ wf x ++ wf y ++ wf z ++ wf (f x y z) ++ [id]).toArray
        id := id + 1
      op := op + 1
    return (out.toList, g, id)

/-- `rt::memory` against `Rt.load` / `Rt.store` / `Rt.storeByte`: a random
store sequence, then loads at random offsets. Record
`[1, k, (kind, off, v)^k, l, (off, expected, id)^l]`; kind 0 is `store`,
1 `store_byte`. -/
def memorySuite : Suite where
  name := "memory"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    for _ in [0:n] do
      let mut c : Nat → Nat := fun _ => 0
      out := out ++ #[1, 6]
      for _ in [0:6] do
        let (a, g1) := g.next
        let (v, g2) := g1.word
        g := g2
        let off := a / 4 % 160
        if a % 4 = 0 then
          out := out ++ ([1, off] ++ wf (v % 256)).toArray
          c := MemoryProof.Rt.storeByte c off (v % 256)
        else
          out := out ++ ([0, off] ++ wf v).toArray
          c := MemoryProof.Rt.store c off v
      out := out.push 4
      for _ in [0:4] do
        let (a, g1) := g.next
        g := g1
        let off := a / 4 % 170
        out := out ++ ([off] ++ wf (MemoryProof.Rt.load c off) ++ [id]).toArray
        id := id + 1
    return (out.toList, g, id)

/-- The suites `hddiff runtime` runs. Keccak cache, storage addressing,
boundary decoding, registry and create addresses have Lean models too; their
Cairo entry points need a contract context, so a suite for them needs a
record kind and a branch in `check` (crates/hd-cairo/tests/lean_diff.rs). -/
def suites : List Suite := [wordSuite, memorySuite]

/-- Line 1: the number of cases; line 2: the records, as decimal felts. -/
def runtimeData (seed n : Nat) : String := Id.run do
  let mut g : Gen := ⟨seed⟩
  let mut id := 0
  let mut data : List Nat := []
  for s in suites do
    let (d, g', id') := s.run g n id
    data := data ++ d
    g := g'
    id := id'
  return s!"{id}\n" ++ " ".intercalate (data.map toString) ++ "\n"

end Diff

def main (args : List String) : IO UInt32 := do
  match args with
  | ["print"] =>
    let stdin ← IO.getStdin
    let out ← IO.getStdout
    let mut line ← stdin.getLine
    while line ≠ "" do
      let l := line.trimAsciiEnd.toString
      if l ≠ "" then
        out.putStr (Diff.printOne l)
        out.putStrLn "<<<END>>>"
      line ← stdin.getLine
    return 0
  | ["runtime", seed, n] =>
    IO.print (Diff.runtimeData seed.toNat! n.toNat!)
    return 0
  | _ =>
    IO.eprintln "usage: hddiff print | hddiff runtime <seed> <n>"
    return 2
