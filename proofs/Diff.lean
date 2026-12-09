import Hyperdrive.Render
import Hyperdrive.Word
import Hyperdrive.Memory
import Hyperdrive.Keccak
import Hyperdrive.Storage
import Hyperdrive.Boundary
import Hyperdrive.Registry
import Hyperdrive.Create
import Hyperdrive.LibCall
import Hyperdrive.OutlineEnv
import Hyperdrive.SplitSel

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
- `hddiff builtins`: the Yul names of the builtins OutlineEnv.lean
  transcribes, which the lowering test compares with what lower.rs accepts.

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
case id. Record tags: 0 word, 1 memory, 2 keccak, 3 storage, 4 boundary, 5 registry, 6 create,
7 pure, 8 frame. -/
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

/-! ## Keccak-256, for expected digests

The Keccak permutation is Starknet's syscall in the runtime (trusted); the
suites below compute it here only to check what the transcriptions feed it
and make of its digest. Keccak-f[1600] with the original Keccak padding
(0x01 ... 0x80), rate 136 bytes, 32 bytes out. -/

def keccakRC : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets r[x, y] at index x + 5y. -/
def keccakRot : Array Nat := #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

def rotl (v : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then v else (v <<< n.toUInt64) ||| (v >>> (64 - n).toUInt64)

def keccakF (a0 : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a0
  for r in [0:24] do
    let c := (List.range 5).toArray.map fun x => a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!
    let d := (List.range 5).toArray.map fun x => c[(x + 4) % 5]! ^^^ rotl c[(x + 1) % 5]! 1
    a := (List.range 25).toArray.map fun i => a[i]! ^^^ d[i % 5]!
    let mut b : Array UInt64 := Array.replicate 25 0
    for x in [0:5] do
      for y in [0:5] do
        b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl a[x + 5 * y]! keccakRot[x + 5 * y]!)
    a := (List.range 25).toArray.map fun i =>
      let x := i % 5
      let y := i / 5
      b[i]! ^^^ ((~~~ b[(x + 1) % 5 + 5 * y]!) &&& b[(x + 2) % 5 + 5 * y]!)
    a := a.set! 0 (a[0]! ^^^ keccakRC[r]!)
  return a

/-- keccak256 of a byte list: the 32 digest bytes, in output order. -/
def keccak256 (msg : List Nat) : List Nat := Id.run do
  let p0 := msg ++ [1] ++ List.replicate ((136 - (msg.length + 1) % 136) % 136) 0
  let padded := p0.set (p0.length - 1) (p0.getD (p0.length - 1) 0 ||| 0x80)
  let mut a : Array UInt64 := Array.replicate 25 0
  for blk in [0:padded.length / 136] do
    for j in [0:17] do
      let mut lane : Nat := 0
      for k in [0:8] do
        lane := lane + padded.getD (136 * blk + 8 * j + k) 0 * 256 ^ k
      a := a.set! j (a[j]! ^^^ lane.toUInt64)
    a := keccakF a
  let mut out : List Nat := []
  for j in [0:4] do
    for k in [0:8] do
      out := out ++ [(a[j]!.toNat / 256 ^ k) % 256]
  return out

/-- corelib's `u128_byte_reverse` (spec of KeccakProof: byte i of R x is
byte 15 - i of x). -/
def rev16 (x : Nat) : Nat := (List.range 16).foldl (fun acc i => acc + (x / 256 ^ i % 256) * 256 ^ (15 - i)) 0

/-- Little-endian value of a byte list. -/
def leVal (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 256 * acc) 0

/-- The runtime's word from a digest: `u256 { high: rev(h.low), low:
rev(h.high) }` of the little-endian digest h (`keccak_bytes`, registry
`create_address`; KeccakProof.digest_eq). -/
def digestWord (d : List Nat) : Nat :=
  let h := leVal d
  rev16 (h % 2 ^ 128) * 2 ^ 128 + rev16 (h / 2 ^ 128)

/-- What `cairo_keccak(words, last, rem)` hashes: each word as 8
little-endian bytes, then `rem` bytes of `last` (Starknet's syscall). -/
def syscallBytes (words : List Nat) (last rem : Nat) : List Nat :=
  words.flatMap (fun w => (List.range 8).map fun k => w / 256 ^ k % 256) ++ (List.range rem).map fun k => last / 256 ^ k % 256

/-- Record `[2, k, op^k]`, one fresh frame per case: op `[0, off, v]`
mstore, `[1, off, b]` mstore8, `[2, off, len, expected, id]` keccak256.
Expected: `memory::read` (MemoryProof.Rt.read), `keccak_input`
(KeccakProof.Rt.keccakIn), the digest word (`digestWord`), and the
frame's cache (KeccakProof.cacheStep, keyed by the input's length and
chunks). Hashes often repeat the previous range, so the cache is hit. -/
def keccakSuite : Suite where
  name := "keccak"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    for _ in [0:n] do
      let mut c : Nat → Nat := fun _ => 0
      let mut kc : Nat → Option Nat := fun _ => none
      let mut prev : Nat × Nat := (0, 0)
      let k := 7
      out := out ++ #[2, k]
      for _ in [0:k] do
        let (a, g1) := g.next
        let (v, g2) := g1.word
        let (b, g3) := g2.next
        g := g3
        let kind := a % 8
        if kind < 2 then
          let off := a / 8 % 170
          out := out ++ ([0, off] ++ wf v).toArray
          c := MemoryProof.Rt.store c off v
        else if kind < 3 then
          let off := a / 8 % 200
          out := out ++ #[1, off, v % 256]
          c := MemoryProof.Rt.storeByte c off (v % 256)
        else
          let lens := [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 135, 136, 137]
          let (off, len) :=
            if kind < 5 ∧ id % 3 ≠ 0 then prev
            else if b % 2 = 0 then (b / 2 % 140, lens.getD (b / 64 % lens.length) 0)
            else (b / 2 % 140, b / 512 % 160)
          prev := (off, len)
          let sc := MemoryProof.Rt.read c off len
          let (words, last, rem) := KeccakProof.Rt.keccakIn rev16 (fun j => sc.getD j 0) len
          let d := digestWord (keccak256 (syscallBytes words last rem))
          let key := len + 2 ^ 32 * (sc.foldr (fun x acc => x + 2 ^ 128 * acc) 0)
          let (r, kc') := KeccakProof.cacheStep kc key d
          kc := kc'
          out := out ++ ([2, off, len] ++ wf r ++ [id]).toArray
          id := id + 1
    return (out.toList, g, id)

/-! ## Storage (StorageProof.read / write) -/

/-- An injective slot addressing for the model (the runtime's is Poseidon). -/
def stA (ns s p : Nat) : Nat := (ns * 2 ^ 256 + s) * 2 + p

/-- Record `[3, k, op^k]`, a fresh contract per case: op `[0, ns, s, v]`
writes (`sstore` for namespace 0, `write_slot` otherwise); `[1, ns, s,
expected, raw0, raw1, id]` reads (`sload` / `read_slot`) and compares the
word and the two raw Starknet felts at offsets 0 and 1 of the slot's base
with StorageProof's model (`write`, `read`, the cells `S (A ns s p)`). -/
def storageSuite : Suite where
  name := "storage"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    let nss := [0, 0, 7, 0x68642e64656c6567617465]
    for _ in [0:n] do
      let mut S : Nat → Nat := fun _ => 0
      let mut slots : List Nat := []
      let k := 8
      out := out ++ #[3, k]
      for _ in [0:k] do
        let (a, g1) := g.next
        let (v, g2) := g1.word
        let (s0, g3) := g2.word
        g := g3
        let ns := nss.getD (a / 4 % nss.length) 0
        let s := if a / 16 % 3 = 0 ∨ slots.isEmpty then s0 % 2 ^ (8 * (a / 64 % 33)) else slots.getD (a / 64 % slots.length) 0
        slots := slots ++ [s]
        let v := if a / 1024 % 4 = 0 then [2 ^ 251 - 1, 2 ^ 251, 2 ^ 256 - 1, 2 ^ 251 + 2 ^ 128].getD (a / 4096 % 4) 0 else v
        if a % 3 = 0 then
          out := out ++ ([1, ns] ++ wf s ++ wf (StorageProof.read stA S ns s) ++ [S (stA ns s 0), S (stA ns s 1), id]).toArray
          id := id + 1
        else
          out := out ++ ([0, ns] ++ wf s ++ wf v).toArray
          S := StorageProof.write stA S ns s v
    return (out.toList, g, id)

/-! ## Call boundaries (BoundaryProof.decode / byteAt, LibCallProof.fromFeltsPrefix) -/

/-- Record `[4, nd, d^nd, L, byte^L, nc, chunk^nc, len, id]`: Cairo runs
`from_felts_prefix(d)` and compares every `byte_at(i)`, i < L (past the
length too), with BoundaryProof's `byteAt (decode d)`, and the chunks and
length with LibCallProof.fromFeltsPrefix. The last chunk carries random
bytes past the length, and random felts follow the encoding. -/
def boundarySuite : Suite where
  name := "boundary"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    let lens := [0, 1, 2, 15, 16, 17, 31, 32, 33, 47, 48, 64, 65]
    for _ in [0:n] do
      let (a, g1) := g.next
      g := g1
      let len := if a % 2 = 0 then lens.getD (a / 2 % lens.length) 0 else a / 2 % 100
      let nc := BoundaryProof.nChunks len
      let mut d : List Nat := [len]
      for _ in [0:nc] do
        let (x, g1) := g.next
        let (y, g2) := g1.next
        g := g2
        d := d ++ [(x * 2 ^ 64 + y) % 2 ^ 128]
      for _ in [0:a / 256 % 3] do
        let (x, g1) := g.word
        g := g1
        d := d ++ [x % 2 ^ 250]
      let df := fun k => d.getD k 0
      let L := len + 20
      let bytes := (List.range L).map (BoundaryProof.byteAt (BoundaryProof.decode df) nc)
      let (chunks, blen) := match LibCallProof.fromFeltsPrefix d with
        | some b => (b.chunks, b.len)
        | none => ([], 2 ^ 32)
      out := out ++ ([4, d.length] ++ d ++ [L] ++ bytes ++ [chunks.length] ++ chunks ++ [blen, id]).toArray
      id := id + 1
    return (out.toList, g, id)

/-! ## The alias registry (RegistryProof) -/

def LOW : Nat := RegistryProof.LOW

/-- Record `[5, k, op^k]`, a fresh HdRegistry per case. Ops:
`[0, me, a, deployer, code, id]`: the admin pins alias a for `deployer`,
then `me` registers with that deployer (code 0: the pin is refused, 1:
the registration is refused, 2: registered; the guards of
RegistryProof.register_ok); `[1, a, t, code, id]`: the admin links a to t
(`link`, `recordLow`); `[2, x, alias_of, alias_of_at, id]`: the
registry's `alias_of(x)` and rt::alias::alias_of_at (this build's mode 1)
against `byAddr` and `aliasWith`; `[3, a, addr, contract, m0, m1, m2, m3,
tx, rt, id]`: the registry's `resolve` and `resolve_with` in the four modes
(an unknown alias read as its own number, as rt::alias does) against
`resolveWith`, and rt::alias::resolve with transaction account tx against
`resolveTx`; `[4, x, code, id]`: account x calls `register_account` (code
0: refused, 1: registered or already its own; the guards of
RegistryProof.register_account_ok, and the accounts index `ac` the
registry's other guards keep free). No account claims an address here
(a claim needs a secp256k1 signature), so `cl` is false. -/
def registrySuite : Suite where
  name := "registry"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    let addrs := [0x101, 0x102, 0x103, 0x104, 0x105, 2 ^ 160 + 0x101, 2 ^ 200 + 0x102, 2 ^ 240 + 7, 0x7, 2 ^ 161 + 3]
    let aliases := [0, 1, 2, 3, 4, 5, 6, 0x101, 0x102, 7, 2 ^ 160 - 1, 2 ^ 160]
    let cl : Nat → Bool := fun _ => false
    for ci in [0:n] do
      let mut r : RegistryProof.Reg := ⟨fun _ => 0, fun _ => 0⟩
      let mut low : Nat → Nat := fun _ => 0
      let mut ac : Nat → Nat := fun _ => 0
      let k := 10
      out := out ++ #[5, 3 * k]
      for j in [0:k] do
        let (a, g1) := g.next
        let (b, g2) := g1.next
        let (c, g3) := g2.next
        g := g3
        let al := aliases.getD (b % aliases.length) 0
        if a % 5 = 4 then
          let x := addrs.getD (c % addrs.length) 1
          let l := x % LOW
          let ok := l ≠ 0 ∧ r.byAddr x = 0 ∧ (ac l = x ∨ (ac l = 0 ∧ r.byAlias l = 0 ∧ low l = 0))
          if ok then
            ac := RegistryProof.registerAccount ac x
          out := out ++ #[4, x, if ok then 1 else 0, id]
        else if a % 3 ≠ 0 then
          let me := addrs.getD (c % addrs.length) 1
          let dep := 0x9000 + ci * 16 + j
          let pinOk := al ≠ 0 ∧ al < LOW ∧ r.byAlias al = 0 ∧ ac al = 0
          let code := if ¬ pinOk then 0 else if r.byAddr me ≠ 0 ∨ ac (me % LOW) ≠ 0 then 1 else 2
          if code = 2 then
            r := RegistryProof.register r me al
            low := RegistryProof.recordLow low me
          out := out ++ #[0, me] ++ (wf al).toArray ++ #[dep, code, id]
        else
          let t := addrs.getD (c % addrs.length) 1
          let ok := al ≠ 0 ∧ al < LOW ∧ r.byAlias al = 0 ∧ ac al = 0 ∧ ac (t % LOW) = 0
          if ok then
            r := RegistryProof.link r al t
            low := RegistryProof.recordLow low t
          out := out ++ #[1] ++ (wf al).toArray ++ #[t, if ok then 1 else 0, id]
        id := id + 1
        let x := addrs.getD (c / 64 % addrs.length) 1
        out := out ++ #[2, x] ++ (wf (r.byAddr x)).toArray ++ (wf (RegistryProof.aliasWith r cl true false x)).toArray ++ #[id]
        id := id + 1
        let q := (aliases ++ [0x105, 2 ^ 160 + 3]).getD (c / 4096 % (aliases.length + 2)) 1
        let q := if q % LOW = 0 then 3 else q
        let qa := q % LOW
        let m := fun (acc st : Bool) => RegistryProof.resolveWith r cl low ac acc st qa
        -- The transaction's account: one of the addresses (Starknet-sized ones
        -- whose low bits may be a registered alias or the queried one), or 0.
        let tx := ([0] ++ addrs).getD (c / 262144 % (addrs.length + 1)) 0
        out := out ++ #[3] ++ (wf q).toArray ++
          #[if r.byAlias qa ≠ 0 then r.byAlias qa else ac qa, if r.byAlias qa ≠ 0 then 1 else 0, m false false, m true false, m false true, m true true,
            tx, RegistryProof.resolveTx r cl low ac true false tx q, id]
        id := id + 1
    return (out.toList, g, id)

/-! ## create and create2 (CreateProof) -/

/-- The CREATE alias of `sender` at `nonce`: keccak of `createPre`, as a
word, low 160 bits. -/
def createAddr (s n : Nat) : Nat := digestWord (keccak256 (CreateProof.createPre s n)) % LOW

def create2Addr (s salt ih : Nat) : Nat := digestWord (keccak256 (CreateProof.create2Pre s salt ih)) % LOW

def nonces : List Nat := [0, 1, 2, 127, 128, 129, 255, 256, 257, 65535, 65536, 2 ^ 24, 2 ^ 56 - 1, 2 ^ 56, 2 ^ 64 - 1]

/-- Records: `[6, 0, sender, nonce, expected, id]` (registry
`create_address` against `createPre`); `[6, 1, sender, salt, inithash,
expected, id]` (`create2_address` against `create2Pre`); `[6, 2, D,
contract, alias, D0, k, (kind, child, expected, id)^k]`, a fresh registry:
deployer D (an account, or a contract registered under `alias` through
D0) creates k times; a success (kind 0: `child` registers with deployer D)
gets the CREATE alias of the nonce before, a failure (kind 1:
`create_failed`) only advances the nonce (CreateProof.runCreate); and
`[6, 3, d, k, (caller, ok, id)^k]`: a two-phase deployment records d
(`defer`), then `take_deferred(caller)` succeeds exactly as
CreateProof.take says. -/
def createSuite : Suite where
  name := "create"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    for ci in [0:n] do
      let (a, g1) := g.next
      let (s, g2) := g1.word
      let (x, g3) := g2.word
      let (y, g4) := g3.word
      g := g4
      let sender := if a % 4 = 0 then s else s % 2 ^ 160
      let kind := a / 4 % 4
      if kind = 0 then
        let nonce := if a / 16 % 2 = 0 then nonces.getD (a / 32 % nonces.length) 0 else x % 2 ^ (a / 32 % 65)
        out := out ++ #[6, 0] ++ (wf sender).toArray ++ #[nonce] ++ (wf (createAddr sender nonce)).toArray ++ #[id]
        id := id + 1
      else if kind = 1 then
        out := out ++ #[6, 1] ++ (wf sender).toArray ++ (wf x).toArray ++ (wf y).toArray ++
          (wf (create2Addr sender x y)).toArray ++ #[id]
        id := id + 1
      else if kind = 2 then
        let isC := a / 16 % 2 = 1
        let D := if a / 32 % 2 = 0 then 0x2000 + ci else 2 ^ 170 + ci
        let al := s % (LOW - 1) + 1
        let D0 := 0x3000 + ci
        let mut cr : CreateProof.Creator := ⟨0, if isC then 1 else 0⟩
        let sendr := if isC then al else D % LOW
        let k := 6
        out := out ++ #[6, 2, D, if isC then 1 else 0] ++ (wf al).toArray ++ #[D0, k]
        for j in [0:k] do
          let (b, g1) := g.next
          g := g1
          let child := 0x40000 + ci * 16 + j
          let step := if b % 3 = 0 then CreateProof.Ctor.revert [] else CreateProof.Ctor.ok
          let (cr', addr, _) := CreateProof.runCreate cr sendr createAddr step
          cr := cr'
          let sk := match step with | .ok => 0 | .revert _ => 1
          out := out ++ #[sk, child] ++ (wf addr).toArray ++ #[id]
          id := id + 1
      else
        let d := [0, 0x51, 0x52].getD (a / 16 % 3) 0
        let mut slot := d
        let k := 4
        out := out ++ #[6, 3, d, k]
        for _ in [0:k] do
          let (b, g1) := g.next
          g := g1
          let caller := [d, d + 1, 0, 0x51].getD (b % 4) 0
          let r := CreateProof.take slot caller
          let ok := r.isSome
          slot := r.getD slot
          out := out ++ #[caller, if ok then 1 else 0, id]
          id := id + 1
    return (out.toList, g, id)

/-! ## Builtins as outlining sees them (OutlineEnvProof) -/

/-- Record `[7, idx, x, y, z, k, r^k, id]`: the word builtin `idx` of
`OutlineEnvProof.pureFns` (rt/word.cairo, and `pop`) on (x, y, z) and its
`k` results (words as two felts). -/
def pureSuite : Suite where
  name := "pure"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    let mut idx := 0
    for (name, _, f) in OutlineEnvProof.pureFns do
      for _ in [0:n] do
        let (x, g1) := g.word
        let (y, g2) := g1.word
        let (z, g3) := g2.word
        g := g3
        let x := if name ∈ ["shl", "shr", "sar", "byte", "signextend"] ∧ x ≥ 300 ∧ id % 4 ≠ 0 then x % 300 else x
        let r := f [x, y, z]
        out := out ++ ([7, idx] ++ wf x ++ wf y ++ wf z ++ [r.length] ++ r.flatMap wf ++ [id]).toArray
        id := id + 1
      idx := idx + 1
    return (out.toList, g, id)

/-- The world of the frame suite: the steps a builtin took, by name, with
their arguments (each returns no felts). -/
abbrev Steps := List (String × List Nat)

def recS : OutlineEnvProof.Sn Steps := fun k args w => (w ++ [(k, args)], .ok [])

def pan : OutlineRtProof.Panics := ⟨[1], [2]⟩

def frame0 : OutlineProof.Ctx Steps :=
  { mem := fun _ => 0, size := 0, kc := fun _ => none,
    f := LibCallProof.ctxNew LibCallProof.Bytes.empty LibCallProof.Bytes.empty false, w := [] }

/-- The arguments of the steps named `k`. -/
def stepsOf (w : Steps) (k : String) : List (List Nat) := (w.filter (·.1 == k)).map (·.2)

/-- Random canonical bytes (`masked`) or bytes whose last chunk keeps
garbage past the length, as felts `[len, chunks...]`. -/
def Gen.bytes (g : Gen) (masked : Bool) : List Nat × Gen := Id.run do
  let (a, g) := g.next
  let len := a % 75
  let n := LibCallProof.nChunks len
  let mut g := g
  let mut cs : List Nat := []
  for j in [0:n] do
    let (c, g') := g.next
    let (d, g'') := g'.next
    g := g''
    let c := (c * 2 ^ 64 + d) % 2 ^ 128
    let keep := len % 16
    let c := if masked ∧ j + 1 = n ∧ keep ≠ 0 then c / 256 ^ (16 - keep) * 256 ^ (16 - keep) else c
    cs := cs ++ [c]
  return (len :: cs, g)

/-- An offset: mostly small, sometimes chunk-aligned, rarely past 2^31. -/
def Gen.off (g : Gen) : Nat × Gen :=
  let (a, g) := g.next
  (if a % 23 = 0 then 2 ^ 31 + a / 32 % 5 else if a % 3 = 0 then 16 * (a / 32 % 12) else a / 32 % 190, g)

/-- Record `[8, k, op^k]`, one fresh frame per case, the frame and world
steps of `OutlineEnvProof` transcriptions against rt on a real `Ctx`:
`[0, off, v]` mstore; `[1, err, m, r^m, o, osz, ok, id]` call's `decode`
and `store_returndata`; `[2, name, m, code^m, t, f, s]` `create::prepare`;
`[3, p, s, nt, t^nt, m, e^m, id]` `env::log` (e: the emit_event step's
keys and data); `[4, p, n, m, a^m, l, d^l, id]` `ctx::slot_hash` (a: the
Poseidon step's felts, d: the slot trace's data after the slot);
`[5, size, m, rd^m, child, childLen, id]` msize, returndata and child;
`[6, off, v, id]` mload (words as two felts). Operations that panic in the model are left out. -/
def frameSuite : Suite where
  name := "frame"
  run := fun g n id0 => Id.run do
    let mut g := g
    let mut out : Array Nat := #[]
    let mut id := id0
    for _ in [0:n] do
      let mut st := frame0
      let mut ops : Array Nat := #[]
      let mut k := 0
      for _ in [0:9] do
        let (a, g1) := g.next
        g := g1
        let kind := a % 5
        if kind = 0 then
          let (off, g1) := g.off
          let (v, g2) := g1.word
          g := g2
          match OutlineRtProof.mstoreR pan [off, v] st with
          | some (.val s _) =>
            st := s
            ops := ops ++ ([0, off] ++ wf v).toArray
            k := k + 1
          | _ => pure ()
        else if kind = 1 then
          let (b, g1) := g.bytes (a / 8 % 2 = 0)
          let (o, g2) := g1.off
          let (z, g3) := g2.word
          g := g3
          let osz := if a / 16 % 3 = 0 then z else z % 90
          let err := a / 64 % 2
          let r : List Nat :=
            if err = 0 then (if a / 128 % 5 = 0 then 9 :: b ++ [7] else 9 :: b)
            else if a / 128 % 4 = 0 then [5, 6] else if a / 128 % 4 = 1 then [OutlineEnvProof.TAG]
            else OutlineEnvProof.TAG :: b ++ [0x454e545259504f494e545f4641494c4544]
          let res : Except LibCallProof.Felts (List Nat) := if err = 0 then .ok r else .error r
          match OutlineEnvProof.decodeStore pan res o osz st with
          | .ok (s, ok) =>
            st := s
            ops := ops ++ ([1, err, r.length] ++ r ++ [o] ++ wf osz ++ [if ok then 1 else 0, id]).toArray
            id := id + 1
            k := k + 1
          | .error _ => pure ()
        else if kind = 2 then
          let (b, g1) := g.bytes true
          let (t, g2) := g1.off
          let (f, g3) := g2.word
          let (s, g4) := g3.next
          g := g4
          let f := if a / 8 % 3 = 0 then f else f % 90
          let s := if a / 32 % 4 = 0 then 0 else s % 100
          let name := a / 128 % 1000 + 1
          let code : LibCallProof.Bytes := ⟨b.headD 0, b.drop 1⟩
          match OutlineEnvProof.prepareB pan name code [t, f, s] st with
          | .ok (s', _) =>
            st := s'
            ops := ops ++ ([2, name, b.length] ++ b ++ [t] ++ wf f ++ [s]).toArray
            k := k + 1
          | .error _ => pure ()
        else if kind = 3 then
          let (p, g1) := g.off
          let (s, g2) := g1.next
          g := g2
          let s := if a / 8 % 4 = 0 then 0 else s % 80
          let nt := a / 32 % 5
          let mut ts : List Nat := []
          for _ in [0:nt] do
            let (t, g') := g.word
            g := g'
            ts := ts ++ [t]
          match OutlineEnvProof.logB recS pan ([p, s] ++ ts) { st with w := [] } with
          | .ok (s', _) =>
            let e := (stepsOf s'.w "emit_event_syscall").headD []
            st := { s' with w := [] }
            ops := ops ++ ([3, p, s, nt] ++ ts.flatMap wf ++ [e.length] ++ e ++ [id]).toArray
            id := id + 1
            k := k + 1
          | .error _ => pure ()
        else
          let (p, g1) := g.off
          let (b, g2) := g1.next
          g := g2
          let len := if a / 8 % 3 = 0 then 64 else if a / 8 % 3 = 1 then 32 else b % 100
          match OutlineEnvProof.slotHashB recS pan true [p, len] { st with w := [] } with
          | .ok (s', _) =>
            let h := (stepsOf s'.w "poseidon").headD []
            let d := ((stepsOf s'.w "rt::slot_trace::record").headD []).drop 1
            st := { s' with w := [] }
            ops := ops ++ ([4, p, len, h.length] ++ h ++ [d.length] ++ d ++ [id]).toArray
            id := id + 1
            k := k + 1
          | .error _ => pure ()
      -- The frame at the end, and a few loads.
      let rd := LibCallProof.toFelts st.f.returndata
      ops := ops ++ ([5, st.size, rd.length] ++ rd ++ [st.f.child, st.f.childLen, id]).toArray
      id := id + 1
      k := k + 1
      for _ in [0:3] do
        let (off, g1) := g.off
        g := g1
        match OutlineRtProof.mloadR pan [off] st with
        | some (.val s [v]) =>
          st := s
          ops := ops ++ ([6, off] ++ wf v ++ [id]).toArray
          id := id + 1
          k := k + 1
        | _ => pure ()
      out := out ++ #[8, k] ++ ops
    return (out.toList, g, id)

/-- The suites `hddiff runtime` runs: `n` cases each for the word functions,
memory, keccak, storage and boundary decoding; fewer for the
registry (`n / 25`) and create (`n / 5`), whose cases deploy contracts. -/
def suites : List (Suite × Nat) := [(wordSuite, 1), (memorySuite, 1), (keccakSuite, 1), (storageSuite, 1),
  (boundarySuite, 1), (registrySuite, 25), (createSuite, 5), (pureSuite, 2), (frameSuite, 2)]

/-- The records of the suites named in `only` (all if empty). Line 1: the
number of cases; line 2: the records, as decimal felts. -/
def runtimeData (seed n : Nat) (only : List String := []) : String := Id.run do
  let mut g : Gen := ⟨seed⟩
  let mut id := 0
  let mut data : List Nat := []
  for (s, div) in suites.filter (fun (s, _) => only.isEmpty || only.contains s.name) do
    let (d, g', id') := s.run g (max 1 (n / div)) id
    data := data ++ d
    g := g'
    id := id'
  return s!"{id}\n" ++ " ".intercalate (data.map toString) ++ "\n"

/-- The Yul names of `OutlineEnvProof.full`, the builtins whose
transcriptions A-OUTLINE-RT's proof covers (`HypsEnv.hNone` says the
lowering accepts no others). -/
def builtinNames : List String :=
  let K : OutlineProof.Kec Unit := ⟨fun _ => 0, fun _ => 0, fun _ _ _ => (), fun _ _ _ => 0⟩
  (OutlineEnvProof.full K pan recS true).map Prod.fst

end Diff

/-! ## `hddiff sel`: split.rs `Defs` (SplitSel.lean)

`hddiff sel [mutant]` reads Yul programs in the token form (the functions
in the order `collect_defs` meets them) and prints, per program, one line:
`S` followed by `v:k:w` for every switch of the top-level code (pre-order;
cases, then default; for: init, post, body), with `v` the `isSelector`
verdict (1/0), `k` `konst e 0` (or `-`) and `w` `word0 e 0` (1/0). With a
mutant name it runs a deliberately wrong copy (`DiffSel.Mut`) instead,
which the Rust comparison must tell apart. -/

namespace DiffSel

open Hyperdrive Hyperdrive.SplitProof Hyperdrive.PipelineProof

/-- Deliberately wrong variants of the transcription. -/
inductive Mut
  | bound    -- depth bound 15 instead of 16
  | mask16   -- a mask keeping the low 16 bits is enough
  | noAndL   -- the mask only on the right of `and`
  | loose    -- one-line bodies may mention other identifiers
  | selfAsg  -- `x := x` counts as an assignment
  | multi    -- a multi-variable `let` defines its variables
  | redecl   -- a variable declared twice is substitutable
  | let0     -- `let x` without value is not 0
  deriving BEq

def Mut.ofName : String → Option Mut
  | "bound" => some .bound | "mask16" => some .mask16 | "noAndL" => some .noAndL
  | "loose" => some .loose | "selfAsg" => some .selfAsg | "multi" => some .multi
  | "redecl" => some .redecl | "let0" => some .let0
  | _ => none

partial def mcollectL (m : Mut) (ss : List Stmt) (s : CState) : CState :=
  ss.foldl (fun s x => mcollectS m x s) s
where
  mcollectS (m : Mut) : Stmt → CState → CState
    | .letv xs value, (d, a) => (xs.foldl (letStep (xs.length == 1 || m == .multi) value) d, a)
    | .assign xs e, (d, a) => if selfAssign xs e && m != .selfAsg then (d, a) else (d, a ++ xs)
    | .block b, s => mcollectL m b s
    | .if_ _ b, s => mcollectL m b s
    | .switch _ cs dflt, s => mcollectL m (dflt.getD []) (cs.foldl (fun s c => mcollectL m c.2 s) s)
    | .for_ i _ p b, s => mcollectL m b (mcollectL m p (mcollectL m i s))
    | .loop_ _ p b, s => mcollectL m b (mcollectL m p s)
    | _, s => s

def mOneLine (m : Mut) (fd : FunDef) : Option (Name × Expr) :=
  match fd.params, fd.rets, fd.body with
  | [p], [r], [.assign [x] e] => if x = r ∧ (onlyVar p e = true ∨ m == .loose) then some (p, e) else none
  | _, _, _ => none

def mDefs (m : Mut) (code : List Stmt) (fdefs : List (Name × FunDef)) : Defs :=
  let s := mcollectL m code (fun _ => (0, none, true), [])
  { vars := fun x =>
      if ((s.1 x).1 = 1 ∨ (m == .redecl && (s.1 x).1 ≥ 1)) ∧ (s.1 x).2.2 = true ∧ x ∉ s.2 then some (s.1 x).2.1
      else none,
    fns := fdefs.foldl (fun f nf => match mOneLine m nf.2 with
      | some pe => fun z => if z = nf.1 then some pe else f z
      | none => f) (fun _ => none) }

def lim (m : Mut) : Nat := if m == .bound then 15 else 16

partial def mresolve (m : Mut) (D : Defs) (e : Expr) (depth : Nat) : Option Expr :=
  if depth > lim m then none
  else
    match e with
    | .var x =>
      match D.vars x with
      | none => none
      | some (some v) => mresolve m D v (depth + 1)
      | some none => if m == .let0 then none else some (.lit 0)
    | .call f [a] =>
      match D.fns f with
      | some (p, body) =>
        match mresolve m D a (depth + 1) with
        | none => none
        | some arg => mresolve m D (subst p arg body) (depth + 1)
      | none => some e
    | _ => some e

partial def mkonst (m : Mut) (D : Defs) (e : Expr) (depth : Nat) : Option Word :=
  if depth > lim m then none
  else
    match mresolve m D e depth with
    | some (.lit l) => some l
    | some (.call name args) =>
      match args.mapM (fun a => mkonst m D a (depth + 1)) with
      | some a => evalB name a
      | none => none
    | _ => none

def mword0 (m : Mut) (D : Defs) (e : Expr) (depth : Nat) : Bool :=
  match mresolve m D e depth with
  | some (.call "calldataload" [a]) => mkonst m D a (depth + 1) == some 0
  | _ => false

partial def msel (m : Mut) (D : Defs) (e : Expr) (depth : Nat) : Bool :=
  if depth > lim m then false
  else
    match mresolve m D e depth with
    | some (.call name [a0, a1]) =>
      let low : Word := if m == .mask16 then 0xffff else low32
      let mask := fun a => match mkonst m D a (depth + 1) with
        | some k => k &&& low == low
        | none => false
      match name with
      | "shr" => mkonst m D a0 (depth + 1) == some 224 && mword0 m D a1 (depth + 1)
      | "div" => mkonst m D a1 (depth + 1) == some (2 ^ 224) && mword0 m D a0 (depth + 1)
      | "and" => (mask a1 && msel m D a0 (depth + 1)) || (m != .noAndL && mask a0 && msel m D a1 (depth + 1))
      | _ => false
    | _ => false

/-- The switch expressions of the top-level code, in pre-order. -/
partial def switches : Stmt → List Expr
  | .block b => b.flatMap switches
  | .if_ _ b => b.flatMap switches
  | .switch e cs d => e :: (cs.flatMap (fun c => c.2.flatMap switches) ++ (d.getD []).flatMap switches)
  | .for_ i _ p b => (i ++ p ++ b).flatMap switches
  | .loop_ _ p b => (p ++ b).flatMap switches
  | _ => []

def item (v : Bool) (k : Option Word) (w : Bool) : String :=
  s!"{if v then 1 else 0}:{match k with | some k => toString k | none => "-"}:{if w then 1 else 0}"

/-- One program's line, from the transcription itself (`Defs.of`,
`isSelector`, `konst`, `word0` of SplitSel.lean) or from a mutant. -/
def selOne (m : Option Mut) (line : String) : String :=
  let toks := (line.splitOn " ").filter (· ≠ "")
  match Diff.prog.run toks with
  | .ok ((fs, code), _) =>
    let es := code.flatMap switches
    let items := match m with
      | none =>
        let D := Defs.of code fs
        es.map fun e => item (D.isSelector e) (D.konst e 0) (D.word0 e 0)
      | some m =>
        let D := mDefs m code fs
        es.map fun e => item (msel m D e 0) (mkonst m D e 0) (mword0 m D e 0)
    " ".intercalate ("S" :: items)
  | .error e => "ERROR " ++ e

end DiffSel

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
  | "runtime" :: seed :: n :: only =>
    IO.print (Diff.runtimeData seed.toNat! n.toNat! only)
    return 0
  | ["builtins"] =>
    IO.println (" ".intercalate Diff.builtinNames)
    return 0
  | "sel" :: mname =>
    let m := mname.head?.bind DiffSel.Mut.ofName
    if mname.length > 1 || (mname ≠ [] && m.isNone) then
      IO.eprintln s!"hddiff sel: unknown mutant {mname}"
      return 2
    let stdin ← IO.getStdin
    let out ← IO.getStdout
    let mut line ← stdin.getLine
    while line ≠ "" do
      let l := line.trimAsciiEnd.toString
      if l ≠ "" then out.putStrLn (DiffSel.selOne m l)
      line ← stdin.getLine
    return 0
  | _ =>
    IO.eprintln "usage: hddiff print | hddiff runtime <seed> <n> [suite...] | hddiff builtins | hddiff sel [mutant]"
    return 2

