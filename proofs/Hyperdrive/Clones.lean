import Hyperdrive.Create
import Hyperdrive.TloadProbe

/-
EIP-1167 minimal proxy clones (runtime/rt/create.cairo `clone_of`,
runtime/precompiles.cairo `HdClone`, runtime/rt/call.cairo `forward`). A
shim outside the lowering: no Yul is lowered here, so `lower_correct` says
nothing about it. What is proved is what the EVM bytes that `clone_of`
accepts mean, so that HdClone's behaviour is checked against them.

The byte strings are those of OpenZeppelin Contracts' proxy/Clones.sol
(3.4 to 5.4; `cloneWithImmutableArgs` from 5.2) and Solady's
utils/LibClone.sol (v0.0.150 to v0.1.27), as `clone_of` lists them.

1. Each of the four init codes, run in a fresh creation frame, returns the
   bytes after its prefix: the runtime code, then the immutable args for
   the PUSH2 form (`init_returns_oz`, `init_returns_solady`,
   `init_returns_push0`, `init_returns_args`).
2. Each of the three runtimes, for any calldata, makes exactly one call, a
   DELEGATECALL of the implementation with the whole calldata, and then
   RETURNs the callee's return data if it succeeded and REVERTs with it if
   it failed (`runtime_forwards_oz`, `runtime_forwards_solady`,
   `runtime_forwards_push0`), whatever follows the runtime (`args`).
   This is what HdClone's entry points do (rt::call::forward): one library
   call of the implementation's `__evm_delegatecall` with the calldata,
   whose return data is returned and whose revert data is re-raised.
-/

namespace Hyperdrive.ClonesProof

open Hyperdrive.CreateProof

/-! A model of the instructions the clone codes use. -/

/-- How a run ends. -/
inductive Halt
  | ret (out : List Nat)
  | revert (out : List Nat)
  | stop
  | invalid
  deriving DecidableEq, Repr

/-- Machine state: program counter, stack (top first), memory as a byte
map, the current return data, and the DELEGATECALLs made so far (target,
input), latest first. -/
structure St where
  pc : Nat
  stack : List Nat
  mem : Nat → Nat
  rd : List Nat
  calls : List (Nat × List Nat)

/-- Big-endian value of `k` code bytes from `i`. -/
def imm (code : List Nat) (i k : Nat) : Nat := beVal ((code.drop i).take k)

/-- memory[dst .. dst + n) := data[src ..] (zero past its end). -/
def copyIn (m : Nat → Nat) (dst src n : Nat) (data : List Nat) : Nat → Nat :=
  fun a => if dst ≤ a ∧ a < dst + n then data.getD (src + (a - dst)) 0 else m a

/-- memory[p .. p + n). -/
def readMem (m : Nat → Nat) (p n : Nat) : List Nat := (List.range n).map (fun i => m (p + i))

/-- One instruction. The environment: calldata `cd`, the gas value `g`
GAS pushes, and the callee `dc`: DELEGATECALL of `addr` with `input`
gives (success, return data). -/
def step (cd : List Nat) (g : Nat) (dc : Nat → List Nat → Bool × List Nat) (code : List Nat) (s : St) :
    St ⊕ Halt :=
  match code[s.pc]? with
  | none => .inr .stop
  | some 0x00 => .inr .stop
  | some 0x5f => .inl { s with pc := s.pc + 1, stack := 0 :: s.stack }
  | some 0x60 => .inl { s with pc := s.pc + 2, stack := imm code (s.pc + 1) 1 :: s.stack }
  | some 0x61 => .inl { s with pc := s.pc + 3, stack := imm code (s.pc + 1) 2 :: s.stack }
  | some 0x73 => .inl { s with pc := s.pc + 21, stack := imm code (s.pc + 1) 20 :: s.stack }
  | some 0x3d => .inl { s with pc := s.pc + 1, stack := s.rd.length :: s.stack }
  | some 0x36 => .inl { s with pc := s.pc + 1, stack := cd.length :: s.stack }
  | some 0x5a => .inl { s with pc := s.pc + 1, stack := g :: s.stack }
  | some 0x5b => .inl { s with pc := s.pc + 1 }
  | some 0x80 =>
    match s.stack with
    | x :: r => .inl { s with pc := s.pc + 1, stack := x :: x :: r }
    | _ => .inr .invalid
  | some 0x81 =>
    match s.stack with
    | x :: y :: r => .inl { s with pc := s.pc + 1, stack := y :: x :: y :: r }
    | _ => .inr .invalid
  | some 0x82 =>
    match s.stack with
    | x :: y :: z :: r => .inl { s with pc := s.pc + 1, stack := z :: x :: y :: z :: r }
    | _ => .inr .invalid
  | some 0x90 =>
    match s.stack with
    | x :: y :: r => .inl { s with pc := s.pc + 1, stack := y :: x :: r }
    | _ => .inr .invalid
  | some 0x91 =>
    match s.stack with
    | x :: y :: z :: r => .inl { s with pc := s.pc + 1, stack := z :: y :: x :: r }
    | _ => .inr .invalid
  | some 0x93 =>
    match s.stack with
    | x :: y :: z :: w :: v :: r => .inl { s with pc := s.pc + 1, stack := v :: y :: z :: w :: x :: r }
    | _ => .inr .invalid
  | some 0x37 =>
    match s.stack with
    | d :: o :: n :: r => .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n cd }
    | _ => .inr .invalid
  | some 0x39 =>
    match s.stack with
    | d :: o :: n :: r => .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n code }
    | _ => .inr .invalid
  | some 0x3e =>
    match s.stack with
    | d :: o :: n :: r =>
      if o + n ≤ s.rd.length then .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n s.rd }
      else .inr .invalid
    | _ => .inr .invalid
  | some 0x57 =>
    match s.stack with
    | dst :: c :: r =>
      if c = 0 then .inl { s with pc := s.pc + 1, stack := r }
      else if code[dst]? = some 0x5b then .inl { s with pc := dst, stack := r }
      else .inr .invalid
    | _ => .inr .invalid
  | some 0xf4 =>
    match s.stack with
    | _gas :: addr :: ao :: an :: ro :: rn :: r =>
      let input := readMem s.mem ao an
      let res := dc addr input
      .inl { s with pc := s.pc + 1, stack := (if res.1 then 1 else 0) :: r,
                    mem := copyIn s.mem ro 0 (min rn res.2.length) res.2, rd := res.2,
                    calls := (addr, input) :: s.calls }
    | _ => .inr .invalid
  | some 0xf3 =>
    match s.stack with
    | p :: n :: _ => .inr (.ret (readMem s.mem p n))
    | _ => .inr .invalid
  | some 0xfd =>
    match s.stack with
    | p :: n :: _ => .inr (.revert (readMem s.mem p n))
    | _ => .inr .invalid
  | some _ => .inr .invalid

/-- Run at most `fuel` instructions; the final state and how it halted. -/
def run (cd : List Nat) (g : Nat) (dc : Nat → List Nat → Bool × List Nat) (code : List Nat) :
    Nat → St → St × Halt
  | 0, s => (s, .invalid)
  | fuel + 1, s =>
    match step cd g dc code s with
    | .inl s' => run cd g dc code fuel s'
    | .inr h => (s, h)

/-- A fresh frame: pc 0, empty stack, zero memory, no return data, no
calls. -/
def fresh : St := { pc := 0, stack := [], mem := fun _ => 0, rd := [], calls := [] }

/-! The byte strings (rt::create constants). -/

/-- OpenZeppelin Clones' runtime (the EIP's 45 bytes). -/
def runtimeOz (a : List Nat) : List Nat :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++ a ++
    [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]

/-- Solady LibClone `clone`'s runtime (44 bytes). -/
def runtimeSolady (a : List Nat) : List Nat :=
  [0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x73] ++ a ++
    [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x2a, 0x57, 0xfd, 0x5b, 0xf3]

/-- Solady LibClone `clone_PUSH0`'s runtime (45 bytes). -/
def runtimePush0 (a : List Nat) : List Nat :=
  [0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0x73] ++ a ++
    [0x5a, 0xf4, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 0x29, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3]

def initOz : List Nat := [0x3d, 0x60, 0x2d, 0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3]
def initSolady : List Nat := [0x60, 0x2c, 0x3d, 0x81, 0x60, 0x09, 0x3d, 0x39, 0xf3]
def initPush0 : List Nat := [0x60, 0x2d, 0x5f, 0x81, 0x60, 0x09, 0x5f, 0x39, 0xf3]
/-- `61 hi lo 3d81600a3d39f3`: PUSH2 L, then as initOz with L for 45. -/
def initArgs (hi lo : Nat) : List Nat := [0x61, hi, lo, 0x3d, 0x81, 0x60, 0x0a, 0x3d, 0x39, 0xf3]

theorem runtimeOz_length (a : List Nat) (h : a.length = 20) : (runtimeOz a).length = 45 := by
  simp [runtimeOz, h]

theorem runtimeSolady_length (a : List Nat) (h : a.length = 20) : (runtimeSolady a).length = 44 := by
  simp [runtimeSolady, h]

theorem runtimePush0_length (a : List Nat) (h : a.length = 20) : (runtimePush0 a).length = 45 := by
  simp [runtimePush0, h]

/-! Memory copies. -/

/-- Reading back `n` bytes copied from `data` at offset `k` gives
`data[k .. k + n)`, zero past the end. -/
theorem readMem_copyIn (m : Nat → Nat) (k n : Nat) (data : List Nat) :
    readMem (copyIn m 0 k n data) 0 n = (List.range n).map (fun i => data.getD (k + i) 0) := by
  unfold readMem copyIn
  apply List.map_congr_left
  intro i hi
  have : i < n := List.mem_range.1 hi
  simp [this]

theorem range_getD (l : List Nat) (k n : Nat) (h : l.length = k + n) :
    (List.range n).map (fun i => l.getD (k + i) 0) = l.drop k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    have : k + i < l.length := by simp at h1; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

theorem readMem_copyIn_all (m : Nat → Nat) (data : List Nat) :
    readMem (copyIn m 0 0 data.length data) 0 data.length = data := by
  rw [readMem_copyIn, range_getD data 0 data.length (by simp), List.drop_zero]

/-! 1. The init codes return the runtime code. -/

/-- OpenZeppelin `clone`/`cloneDeterministic`: the 55-byte init code
returns its last 45 bytes. -/
theorem init_returns_oz (a : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    (run cd g dc (initOz ++ runtimeOz a) 10 fresh).2 = .ret (runtimeOz a) := by
  have hl : (initOz ++ runtimeOz a).length = 10 + 45 := by simp [initOz, runtimeOz_length a h]
  have := readMem_copyIn (fun _ => 0) 10 45 (initOz ++ runtimeOz a)
  rw [range_getD _ 10 45 hl] at this
  simp [run, step, initOz, fresh, imm, beVal] at this ⊢
  simpa [initOz] using this

/-- Solady `clone`: the 53-byte init code returns its last 44 bytes. -/
theorem init_returns_solady (a : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    (run cd g dc (initSolady ++ runtimeSolady a) 10 fresh).2 = .ret (runtimeSolady a) := by
  have hl : (initSolady ++ runtimeSolady a).length = 9 + 44 := by simp [initSolady, runtimeSolady_length a h]
  have := readMem_copyIn (fun _ => 0) 9 44 (initSolady ++ runtimeSolady a)
  rw [range_getD _ 9 44 hl] at this
  simp [run, step, initSolady, fresh, imm, beVal] at this ⊢
  simpa [initSolady] using this

/-- Solady `clone_PUSH0`: the 54-byte init code returns its last 45 bytes. -/
theorem init_returns_push0 (a : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    (run cd g dc (initPush0 ++ runtimePush0 a) 10 fresh).2 = .ret (runtimePush0 a) := by
  have hl : (initPush0 ++ runtimePush0 a).length = 9 + 45 := by simp [initPush0, runtimePush0_length a h]
  have := readMem_copyIn (fun _ => 0) 9 45 (initPush0 ++ runtimePush0 a)
  rw [range_getD _ 9 45 hl] at this
  simp [run, step, initPush0, fresh, imm, beVal] at this ⊢
  simpa [initPush0] using this

/-- OpenZeppelin `cloneWithImmutableArgs`, Solady `clone(impl, args)`:
with L = 45 + |args| below 2^16 in the PUSH2, the init code returns the
45 proxy bytes followed by the args. -/
theorem init_returns_args (a args : List Nat) (h : a.length = 20) (hi lo : Nat) (hL : hi * 256 + lo = 45 + args.length)
    (cd : List Nat) (g : Nat) dc :
    (run cd g dc (initArgs hi lo ++ runtimeOz a ++ args) 10 fresh).2 = .ret (runtimeOz a ++ args) := by
  have hl : (initArgs hi lo ++ runtimeOz a ++ args).length = 10 + (hi * 256 + lo) := by
    simp [initArgs, runtimeOz_length a h, hL]; omega
  have := readMem_copyIn (fun _ => 0) 10 (hi * 256 + lo) (initArgs hi lo ++ runtimeOz a ++ args)
  rw [range_getD _ 10 _ hl] at this
  simp [run, step, initArgs, fresh, imm, beVal] at this ⊢
  simpa [initArgs] using this

/-! 2. The runtimes forward to the implementation. -/

/-- The outcome every runtime has: one DELEGATECALL of `impl` with the
calldata, then the callee's return data, returned or reverted. -/
def forwards (r : St × Halt) (impl : Nat) (cd : List Nat) (dc : Nat → List Nat → Bool × List Nat) : Prop :=
  r.1.calls = [(impl, cd)] ∧
    r.2 = if (dc impl cd).1 then .ret (dc impl cd).2 else .revert (dc impl cd).2

theorem beVal_single (x : Nat) : beVal [x] = x := by simp [beVal]

theorem beVal_two (x y : Nat) : beVal [x, y] = x * 256 + y := by simp [beVal]

/-- A 20-byte list, element by element. -/
theorem list20 (a : List Nat) (h : a.length = 20) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19, a = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩

/-- OpenZeppelin's runtime (also with immutable args after it). -/
theorem runtime_forwards_oz (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    forwards (run cd g dc (runtimeOz a ++ args) 30 fresh) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwards, run, step, runtimeOz, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-- Solady `clone`'s runtime. -/
theorem runtime_forwards_solady (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    forwards (run cd g dc (runtimeSolady a ++ args) 30 fresh) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwards, run, step, runtimeSolady, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-- Solady `clone_PUSH0`'s runtime. -/
theorem runtime_forwards_push0 (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g : Nat) dc :
    forwards (run cd g dc (runtimePush0 a ++ args) 30 fresh) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwards, run, step, runtimePush0, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-! 3. `clone_of` accepts exactly these init codes. -/

def headOz : List Nat := [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73]
def tailOz : List Nat := [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]
def headSolady : List Nat := [0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x73]
def tailSolady : List Nat := [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x2a, 0x57, 0xfd, 0x5b, 0xf3]
def headPush0 : List Nat := [0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0x73]
def tailPush0 : List Nat := [0x5a, 0xf4, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 0x29, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3]
def argsRest : List Nat := [0x3d, 0x81, 0x60, 0x0a, 0x3d, 0x39, 0xf3]

/-- rt::create `forwarder`: `code[off..]` is head, 20 bytes, tail (and
nothing more); the 20 bytes' value. The runtime compares `bytes_at`
values, the big-endian numbers of equal-length byte strings, which are
equal exactly when the bytes are (`beVal_inj`). -/
def fwd (code : List Nat) (off : Nat) (head tail : List Nat) : Option Nat :=
  let r := code.drop off
  if r.length = head.length + 20 + tail.length ∧ r.take head.length = head ∧ r.drop (head.length + 20) = tail
  then some (beVal ((r.drop head.length).take 20)) else none

/-- rt::create::clone_of on the init code `code`: the implementation and
the runtime code, or none. -/
def cloneOf (code : List Nat) : Option (Nat × List Nat) :=
  let n := code.length
  let found : Nat × Option Nat :=
    if n = 55 ∧ code.take 10 = initOz then (10, fwd code 10 headOz tailOz)
    else if n = 53 ∧ code.take 9 = initSolady then (9, fwd code 9 headSolady tailSolady)
    else if n = 54 ∧ code.take 9 = initPush0 then (9, fwd code 9 headPush0 tailPush0)
    else if 55 ≤ n ∧ code.take 1 = [0x61] ∧ (code.drop 3).take 7 = argsRest ∧ beVal ((code.drop 1).take 2) + 10 = n
    then (10, fwd (code.take 55) 10 headOz tailOz)
    else (0, none)
  match found with
  | (off, some i) => some (i, code.drop off)
  | _ => none

/-- Byte strings of equal length with equal big-endian values are equal:
comparing `bytes_at` numbers is comparing bytes. -/
theorem beVal_inj (l₁ l₂ : List Nat) (h₁ : ∀ b ∈ l₁, b < 256) (h₂ : ∀ b ∈ l₂, b < 256)
    (hl : l₁.length = l₂.length) (hv : beVal l₁ = beVal l₂) : l₁ = l₂ := by
  rw [← TloadProbeProof.bytesBE_beVal l₁ h₁, ← TloadProbeProof.bytesBE_beVal l₂ h₂, hl, hv]

theorem split3 (r : List Nat) (h : Nat) : r = r.take h ++ (r.drop h).take 20 ++ r.drop (h + 20) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- `fwd` accepts `code[off..] = head ++ a ++ tail` with `a` the 20 bytes. -/
theorem fwd_some (code : List Nat) (off : Nat) (head tail : List Nat) (i : Nat) (hf : fwd code off head tail = some i) :
    ∃ a, a.length = 20 ∧ i = beVal a ∧ code.drop off = head ++ a ++ tail := by
  unfold fwd at hf
  dsimp only at hf
  split at hf
  · rename_i hc
    obtain ⟨hl, hh, ht⟩ := hc
    refine ⟨((code.drop off).drop head.length).take 20, ?_, (Option.some.inj hf).symm, ?_⟩
    · simp [List.length_take, List.length_drop] at hl ⊢; omega
    · conv => lhs; rw [split3 (code.drop off) head.length]
      rw [hh, ht, List.drop_drop]
  · cases hf

/-- Every code `clone_of` accepts, run as init code, returns the runtime
code it records; and that runtime forwards every call to the
implementation it records. So HdClone, which forwards to that
implementation, behaves as the EVM's created contract. -/
theorem clone_of_sound (code : List Nat) (i : Nat) (r : List Nat) (hc : cloneOf code = some (i, r)) :
    (∀ cd g dc, (run cd g dc code 10 fresh).2 = .ret r) ∧
      (∀ cd g dc, forwards (run cd g dc r 30 fresh) i cd dc) := by
  unfold cloneOf at hc
  dsimp only at hc
  by_cases h1 : code.length = 55 ∧ code.take 10 = initOz
  · rw [if_pos h1] at hc
    cases hf : fwd code 10 headOz tailOz with
    | none => simp [hf] at hc
    | some i' =>
    simp [hf] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨a, ha, rfl, hd⟩ := fwd_some code 10 headOz tailOz i' hf
    have hcode : code = initOz ++ runtimeOz a := by
      rw [← List.take_append_drop 10 code, h1.2, hd]; simp [runtimeOz, headOz, tailOz]
    subst hcode
    have hr : (initOz ++ runtimeOz a).drop 10 = runtimeOz a := by simp [initOz]
    rw [hr]
    exact ⟨fun cd g dc => init_returns_oz a ha cd g dc,
      fun cd g dc => by simpa using runtime_forwards_oz a [] ha cd g dc⟩
  rw [if_neg h1] at hc
  by_cases h2 : code.length = 53 ∧ code.take 9 = initSolady
  · rw [if_pos h2] at hc
    cases hf : fwd code 9 headSolady tailSolady with
    | none => simp [hf] at hc
    | some i' =>
    simp [hf] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨a, ha, rfl, hd⟩ := fwd_some code 9 headSolady tailSolady i' hf
    have hcode : code = initSolady ++ runtimeSolady a := by
      rw [← List.take_append_drop 9 code, h2.2, hd]; simp [runtimeSolady, headSolady, tailSolady]
    subst hcode
    have hr : (initSolady ++ runtimeSolady a).drop 9 = runtimeSolady a := by simp [initSolady]
    rw [hr]
    exact ⟨fun cd g dc => init_returns_solady a ha cd g dc,
      fun cd g dc => by simpa using runtime_forwards_solady a [] ha cd g dc⟩
  rw [if_neg h2] at hc
  by_cases h3 : code.length = 54 ∧ code.take 9 = initPush0
  · rw [if_pos h3] at hc
    cases hf : fwd code 9 headPush0 tailPush0 with
    | none => simp [hf] at hc
    | some i' =>
    simp [hf] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨a, ha, rfl, hd⟩ := fwd_some code 9 headPush0 tailPush0 i' hf
    have hcode : code = initPush0 ++ runtimePush0 a := by
      rw [← List.take_append_drop 9 code, h3.2, hd]; simp [runtimePush0, headPush0, tailPush0]
    subst hcode
    have hr : (initPush0 ++ runtimePush0 a).drop 9 = runtimePush0 a := by simp [initPush0]
    rw [hr]
    exact ⟨fun cd g dc => init_returns_push0 a ha cd g dc,
      fun cd g dc => by simpa using runtime_forwards_push0 a [] ha cd g dc⟩
  rw [if_neg h3] at hc
  by_cases h4 : 55 ≤ code.length ∧ code.take 1 = [0x61] ∧ (code.drop 3).take 7 = argsRest ∧
      beVal ((code.drop 1).take 2) + 10 = code.length
  · rw [if_pos h4] at hc
    -- immutable args
    cases hf : fwd (code.take 55) 10 headOz tailOz with
    | none => simp [hf] at hc
    | some i' =>
    simp [hf] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨a, ha, rfl, hd⟩ := fwd_some (code.take 55) 10 headOz tailOz i' hf
    obtain ⟨hn, h61, hrest, hL⟩ := h4
    rcases code with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hn
    simp [argsRest] at h61 hrest
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrest
    subst h61
    simp [beVal] at hL
    simp at hd
    have hcode : rest = (headOz ++ (a ++ tailOz)) ++ rest.drop 45 := by
      rw [← hd, List.take_append_drop]
    have hv : x1 * 256 + x2 = 45 + (rest.drop 45).length := by simp; omega
    have hc' : 97 :: x1 :: x2 :: 61 :: 129 :: 96 :: 10 :: 61 :: 57 :: 243 :: rest =
        initArgs x1 x2 ++ runtimeOz a ++ rest.drop 45 := by
      conv => lhs; rw [hcode]
      simp [initArgs, runtimeOz, headOz, tailOz]
    rw [hc']
    have hr : (initArgs x1 x2 ++ runtimeOz a ++ rest.drop 45).drop 10 = runtimeOz a ++ rest.drop 45 := by
      simp [initArgs]
    rw [hr]
    exact ⟨fun cd g dc => init_returns_args a _ ha x1 x2 hv cd g dc,
      fun cd g dc => runtime_forwards_oz a _ ha cd g dc⟩
  · rw [if_neg h4] at hc; simp at hc

/-- And it accepts each library's init code, for every implementation
address (20 bytes) and args. -/
theorem clone_of_complete (a args : List Nat) (h : a.length = 20) :
    cloneOf (initOz ++ runtimeOz a) = some (beVal a, runtimeOz a) ∧
      cloneOf (initSolady ++ runtimeSolady a) = some (beVal a, runtimeSolady a) ∧
      cloneOf (initPush0 ++ runtimePush0 a) = some (beVal a, runtimePush0 a) ∧
      (∀ hi lo, hi * 256 + lo = 45 + args.length →
        cloneOf (initArgs hi lo ++ runtimeOz a ++ args) = some (beVal a, runtimeOz a ++ args)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  refine ⟨?_, ?_, ?_, fun hi lo hL => ?_⟩
  · simp [cloneOf, fwd, initOz, runtimeOz, headOz, tailOz]
  · simp [cloneOf, fwd, initSolady, runtimeSolady, headSolady, tailSolady, initOz]
  · simp [cloneOf, fwd, initPush0, runtimePush0, headPush0, tailPush0, initOz, initSolady]
  · have hlen : (initArgs hi lo ++ runtimeOz [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
        a16, a17, a18, a19] ++ args).length = 55 + args.length := by simp [initArgs, runtimeOz]; omega
    unfold cloneOf
    dsimp only
    rw [hlen, if_neg (by simp [initArgs, initOz]), if_neg (by simp [initArgs, initSolady]),
      if_neg (by simp [initArgs, initPush0]), if_pos (by simp [initArgs, argsRest, beVal_two, hL]; omega)]
    simp [fwd, initArgs, runtimeOz, headOz, tailOz]

end Hyperdrive.ClonesProof
