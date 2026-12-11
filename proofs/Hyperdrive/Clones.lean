import Hyperdrive.Create
import Hyperdrive.TloadProbe

/-
Minimal proxies (runtime/rt/create.cairo `clone_of` and `runtime_form`,
runtime/precompiles.cairo `HdClone`, runtime/rt/call.cairo `forward`). A
shim outside the lowering: no Yul is lowered here, so `lower_correct` says
nothing about it. What is proved is what the EVM bytes that `clone_of`
accepts mean, so that HdClone's behaviour is checked against them.

The byte strings are those of OpenZeppelin Contracts' proxy/Clones.sol
(3.4 to 5.4), Solady's utils/LibClone.sol (`clone`, `clone_PUSH0`,
`clone(impl, args)`, `deployERC1967`), 0xSplits v2's libraries/Clone.sol,
wighawag ClonesWithImmutableArgs, EIP-3448 (Euler's MetaProxyDeployer) and
the ERC-6551 registry's account proxy (vendored in tests/rt/clones/vendor).

1. Each init form, run in a creation frame, returns the L bytes after its
   prefix, zero padded as CODECOPY does, whatever follows
   (`init_returns_*_form`, `init_returns_meta`); the ERC-1967 init code
   also stores the implementation in the ERC-1967 slot (`init_1967`).
2. Each runtime, for any calldata, makes exactly one DELEGATECALL, of the
   implementation (ERC-1967: the slot's value) with the calldata followed
   by its suffix (ClonesWithImmutableArgs: the args; EIP-3448: the
   metadata), then returns or reverts with the callee's return data;
   0xSplits' runtime with empty calldata emits its receive event instead
   (`runtime_forwards_*`, `runtime_receive_splits`).
3. `cloneOf` transcribes `clone_of`: everything it accepts behaves as
   HdClone runs the record (`clone_of_sound`), and it accepts every
   library's init code (`clone_of_complete`).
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
  /-- CALLVALUE. -/
  cv : Nat := 0
  /-- MSIZE: the bytes of memory touched, a multiple of 32. -/
  msz : Nat := 0
  /-- LOG1s emitted (topic, data), latest first. -/
  logs : List (Nat × List Nat) := []
  /-- The executing storage. -/
  sto : Nat → Nat := fun _ => 0

/-- Memory size after touching memory[o .. o + n) (no change when n = 0). -/
def ext (m o n : Nat) : Nat := if n = 0 then m else max m ((o + n + 31) / 32 * 32)

/-- ADD and SUB modulo 2^256. -/
def add256 (a b : Nat) : Nat := (a + b) % 2 ^ 256
def sub256 (a b : Nat) : Nat := (a + (2 ^ 256 - b % 2 ^ 256)) % 2 ^ 256

theorem add256_of_lt (a b : Nat) (h : a + b < 2 ^ 256) : add256 a b = a + b := Nat.mod_eq_of_lt h

theorem sub256_of_le (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 256) : sub256 a b = a - b := by
  unfold sub256
  have hb : b % 2 ^ 256 = b := Nat.mod_eq_of_lt (by omega)
  rw [hb]
  have e : a + (2 ^ 256 - b) = (a - b) + 2 ^ 256 := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- memory[o .. o + 32) := the 32 big-endian bytes of v (MSTORE). -/
def store32 (m : Nat → Nat) (o v : Nat) : Nat → Nat :=
  fun a => if o ≤ a ∧ a < o + 32 then (bytesBE 32 v).getD (a - o) 0 else m a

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
  | some 0x7f => .inl { s with pc := s.pc + 33, stack := imm code (s.pc + 1) 32 :: s.stack }
  | some 0x34 => .inl { s with pc := s.pc + 1, stack := s.cv :: s.stack }
  | some 0x38 => .inl { s with pc := s.pc + 1, stack := code.length :: s.stack }
  | some 0x59 => .inl { s with pc := s.pc + 1, stack := s.msz :: s.stack }
  | some 0x01 =>
    match s.stack with
    | a :: b :: r => .inl { s with pc := s.pc + 1, stack := add256 a b :: r }
    | _ => .inr .invalid
  | some 0x03 =>
    match s.stack with
    | a :: b :: r => .inl { s with pc := s.pc + 1, stack := sub256 a b :: r }
    | _ => .inr .invalid
  | some 0x51 =>
    match s.stack with
    | o :: r => .inl { s with pc := s.pc + 1, stack := beVal (readMem s.mem o 32) :: r, msz := ext s.msz o 32 }
    | _ => .inr .invalid
  | some 0x52 =>
    match s.stack with
    | o :: v :: r => .inl { s with pc := s.pc + 1, stack := r, mem := store32 s.mem o v, msz := ext s.msz o 32 }
    | _ => .inr .invalid
  | some 0x54 =>
    match s.stack with
    | k :: r => .inl { s with pc := s.pc + 1, stack := s.sto k :: r }
    | _ => .inr .invalid
  | some 0x55 =>
    match s.stack with
    | k :: v :: r => .inl { s with pc := s.pc + 1, stack := r, sto := fun x => if x = k then v else s.sto x }
    | _ => .inr .invalid
  | some 0xa1 =>
    match s.stack with
    | p :: n :: t :: r => .inl { s with pc := s.pc + 1, stack := r, logs := (t, readMem s.mem p n) :: s.logs,
                                         msz := ext s.msz p n }
    | _ => .inr .invalid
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
    | d :: o :: n :: r => .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n cd, msz := ext s.msz d n }
    | _ => .inr .invalid
  | some 0x39 =>
    match s.stack with
    | d :: o :: n :: r => .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n code, msz := ext s.msz d n }
    | _ => .inr .invalid
  | some 0x3e =>
    match s.stack with
    | d :: o :: n :: r =>
      if o + n ≤ s.rd.length then .inl { s with pc := s.pc + 1, stack := r, mem := copyIn s.mem d o n s.rd, msz := ext s.msz d n }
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
                    calls := (addr, input) :: s.calls, msz := ext (ext s.msz ao an) ro rn }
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

/-- A frame with call value `v` and executing storage `sto`. -/
def frame (v : Nat) (sto : Nat → Nat) : St := { fresh with cv := v, sto := sto }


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

theorem beVal_single (x : Nat) : beVal [x] = x := by simp [beVal]

theorem beVal_two (x y : Nat) : beVal [x, y] = x * 256 + y := by simp [beVal]

/-! 1b. The init-code forms, for every length field and whatever follows. -/

/-- `L` bytes of `l`, zero past its end (what CODECOPY copies). -/
def takeD (L : Nat) (l : List Nat) : List Nat := (List.range L).map (fun i => l.getD i 0)

theorem readMem_copyIn_takeD (m : Nat → Nat) (k n : Nat) (data : List Nat) :
    readMem (copyIn m 0 k n data) 0 n = takeD n (data.drop k) := by
  rw [readMem_copyIn]; unfold takeD
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD]

theorem takeD_drop_append (p r : List Nat) (L : Nat) : takeD L ((p ++ r).drop p.length) = takeD L r := by
  simp

/-- `3d 60 L 80 600a 3d39 81f3` (OpenZeppelin, ERC-6551): returns the L
bytes after it. -/
def initOzL (L : Nat) : List Nat := [0x3d, 0x60, L, 0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3]
/-- `60 L 3d81 6009 3d39 f3` (Solady, 0xSplits v2). -/
def initSoladyL (L : Nat) : List Nat := [0x60, L, 0x3d, 0x81, 0x60, 0x09, 0x3d, 0x39, 0xf3]
/-- `60 L 5f81 6009 5f39 f3` (Solady PUSH0). -/
def initPush0L (L : Nat) : List Nat := [0x60, L, 0x5f, 0x81, 0x60, 0x09, 0x5f, 0x39, 0xf3]
/-- EIP-3448: `600b 38 03 80 600b 3d 39 3d f3`, returns everything after it. -/
def initMeta : List Nat := [0x60, 0x0b, 0x38, 0x03, 0x80, 0x60, 0x0b, 0x3d, 0x39, 0x3d, 0xf3]

theorem init_returns_oz_form (L : Nat) (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    (run cd g dc (initOzL L ++ rest) 20 (frame v sto)).2 = .ret (takeD L rest) := by
  have := readMem_copyIn_takeD (fun _ => 0) 10 L (initOzL L ++ rest)
  simp [run, step, initOzL, frame, fresh, imm, beVal_single] at this ⊢
  simpa [initOzL] using this

theorem init_returns_solady_form (L : Nat) (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    (run cd g dc (initSoladyL L ++ rest) 20 (frame v sto)).2 = .ret (takeD L rest) := by
  have := readMem_copyIn_takeD (fun _ => 0) 9 L (initSoladyL L ++ rest)
  simp [run, step, initSoladyL, frame, fresh, imm, beVal_single] at this ⊢
  simpa [initSoladyL] using this

theorem init_returns_push0_form (L : Nat) (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    (run cd g dc (initPush0L L ++ rest) 20 (frame v sto)).2 = .ret (takeD L rest) := by
  have := readMem_copyIn_takeD (fun _ => 0) 9 L (initPush0L L ++ rest)
  simp [run, step, initPush0L, frame, fresh, imm, beVal_single] at this ⊢
  simpa [initPush0L] using this

theorem init_returns_args_form (hi lo : Nat) (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    (run cd g dc (initArgs hi lo ++ rest) 20 (frame v sto)).2 = .ret (takeD (hi * 256 + lo) rest) := by
  have := readMem_copyIn_takeD (fun _ => 0) 10 (hi * 256 + lo) (initArgs hi lo ++ rest)
  simp [run, step, initArgs, frame, fresh, imm, beVal_two, beVal_single] at this ⊢
  simpa [initArgs] using this

theorem takeD_self (l : List Nat) : takeD l.length l = l := by
  unfold takeD
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- EIP-3448's init code returns everything after its 11 bytes. -/
theorem init_returns_meta (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc (h : 11 + rest.length < 2 ^ 256) :
    (run cd g dc (initMeta ++ rest) 20 (frame v sto)).2 = .ret rest := by
  have hs : sub256 (initMeta ++ rest).length 11 = rest.length := by
    rw [sub256_of_le _ _ (by simp [initMeta]) (by simp [initMeta]; omega)]; simp [initMeta]
  have := readMem_copyIn_takeD (fun _ => 0) 11 rest.length (initMeta ++ rest)
  have hd : (initMeta ++ rest).drop 11 = rest := by simp [initMeta]
  rw [hd, takeD_self] at this
  simp only [initMeta, List.cons_append, List.nil_append, List.length_cons] at hs this
  simp [run, step, frame, fresh, imm, initMeta, beVal_single, hs, this]

/-! 2. The runtimes forward to the implementation. -/

/-- One DELEGATECALL of `target` with `input`, then the callee's return
data, returned or reverted. -/
def forwardsTo (r : St × Halt) (target : Nat) (input : List Nat) (dc : Nat → List Nat → Bool × List Nat) : Prop :=
  r.1.calls = [(target, input)] ∧
    r.2 = if (dc target input).1 then .ret (dc target input).2 else .revert (dc target input).2

/-- A 20-byte list, element by element. -/
theorem list20 (a : List Nat) (h : a.length = 20) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19, a = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩

/-- OpenZeppelin's runtime (also with immutable args after it). -/
theorem runtime_forwards_oz (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g v : Nat)
    (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimeOz a ++ args) 40 (frame v sto)) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimeOz, frame, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-- Solady `clone`'s runtime. -/
theorem runtime_forwards_solady (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g v : Nat)
    (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimeSolady a ++ args) 40 (frame v sto)) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimeSolady, frame, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-- Solady `clone_PUSH0`'s runtime. -/
theorem runtime_forwards_push0 (a args : List Nat) (h : a.length = 20) (cd : List Nat) (g v : Nat)
    (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimePush0 a ++ args) 40 (frame v sto)) (beVal a) cd dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimePush0, frame, fresh, imm, hr, readMem_copyIn_all, beVal_single]

/-! 2b. The other runtimes: 0xSplits v2, wighawag ClonesWithImmutableArgs,
EIP-3448 and Solady's ERC-1967 proxy. -/

/-- A 32-byte list, element by element. -/
theorem list32 (t : List Nat) (h : t.length = 32) :
    ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31, t = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31] := by
  match t, h with
  | [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31], _ => exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, rfl⟩

/-- 0xSplits v2 Clone's runtime (89 bytes): `topic` is
keccak256("ReceiveETH(uint256)"). -/
def runtimeSplits (t a : List Nat) : List Nat :=
  [0x36, 0x60, 0x2c, 0x57, 0x34, 0x3d, 0x52, 0x7f] ++ t ++
    [0x59, 0x3d, 0xa1, 0x00, 0x5b, 0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x73] ++ a ++
    [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x57, 0x57, 0xfd, 0x5b, 0xf3]

/-- wighawag ClonesWithImmutableArgs' runtime (55 bytes, then the args and
their 2-byte length): E = e1 e0 is the number of bytes after it. -/
def runtimeCwia (e1 e0 : Nat) (a : List Nat) : List Nat :=
  [0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x61, e1, e0, 0x60, 0x37, 0x36, 0x39, 0x36, 0x61, e1, e0,
    0x01, 0x3d, 0x73] ++ a ++ [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x35, 0x57, 0xfd, 0x5b, 0xf3]

/-- EIP-3448's runtime (54 bytes, then the metadata). -/
def runtimeMeta (a : List Nat) : List Nat :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x3d, 0x60, 0x36, 0x80, 0x38, 0x03, 0x80, 0x91, 0x36, 0x39, 0x36,
    0x01, 0x3d, 0x73] ++ a ++ [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x34, 0x57, 0xfd, 0x5b, 0xf3]

/-- The ERC-1967 implementation slot, bytes32(uint256(keccak256("eip1967.proxy.implementation")) - 1). -/
def slot1967 : List Nat :=
  [0x36, 0x08, 0x94, 0xa1, 0x3b, 0xa1, 0xa3, 0x21, 0x06, 0x67, 0xc8, 0x28, 0x49, 0x2d, 0xb9, 0x8d,
    0xca, 0x3e, 0x20, 0x76, 0xcc, 0x37, 0x35, 0xa9, 0x20, 0xa3, 0xca, 0x50, 0x5d, 0x38, 0x2b, 0xbc]

/-- Solady's ERC-1967 proxy runtime (61 bytes). -/
def runtime1967 : List Nat :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x36, 0x3d, 0x7f] ++ slot1967 ++
    [0x54, 0x5a, 0xf4, 0x3d, 0x60, 0x00, 0x80, 0x3e, 0x60, 0x38, 0x57, 0x3d, 0x60, 0x00, 0xfd, 0x5b, 0x3d, 0x60,
      0x00, 0xf3]

/-- Solady's ERC-1967 proxy init code before the runtime (34 bytes). -/
def init1967 (a : List Nat) : List Nat :=
  [0x60, 0x3d, 0x3d, 0x81, 0x60, 0x22, 0x3d, 0x39, 0x73] ++ a ++ [0x60, 0x09, 0x51, 0x55, 0xf3]

theorem readMem_store32 (m : Nat → Nat) (v : Nat) : readMem (store32 m 0 v) 0 32 = bytesBE 32 v := by
  apply List.ext_getElem
  · simp [readMem, bytesBE_length]
  · intro i h1 h2
    simp [readMem] at h1
    simp [readMem, store32, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Two copies side by side: `cd` at 0, then `E` bytes of `code` from `k`. -/
theorem readMem_two (m : Nat → Nat) (cd code : List Nat) (k E : Nat) :
    readMem (copyIn (copyIn m 0 0 cd.length cd) cd.length k E code) 0 (cd.length + E) =
      cd ++ takeD E (code.drop k) := by
  apply List.ext_getElem
  · simp [readMem, takeD]
  · intro i h1 h2
    simp [readMem] at h1
    by_cases hi : i < cd.length
    · simp [readMem, copyIn, hi, List.getElem_append_left hi, List.getD_eq_getElem?_getD]
      intro h; omega
    · have hj : i - cd.length < E := by omega
      rw [List.getElem_append_right (by omega)]
      simp [readMem, copyIn, takeD, hi, List.getD_eq_getElem?_getD]
      omega

/-- 0xSplits' runtime with calldata: as Solady's, forwards it. -/
theorem runtime_forwards_splits (t a args : List Nat) (ht : t.length = 32) (h : a.length = 20) (cd : List Nat)
    (hcd : cd ≠ []) (g v : Nat) (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimeSplits t a ++ args) 40 (frame v sto)) (beVal a) cd dc := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, rfl⟩ := list32 t ht
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  have hl : cd.length ≠ 0 := by simpa using hcd
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimeSplits, frame, fresh, imm, hr, hl, readMem_copyIn_all, beVal_single]

/-- 0xSplits' runtime with empty calldata: one LOG1, topic `t`, data the
call value's 32 bytes; no call; stops. -/
theorem runtime_receive_splits (t a args : List Nat) (ht : t.length = 32) (h : a.length = 20) (g v : Nat)
    (sto : Nat → Nat) dc :
    let r := run [] g dc (runtimeSplits t a ++ args) 20 (frame v sto)
    r.1.logs = [(beVal t, bytesBE 32 v)] ∧ r.1.calls = [] ∧ r.2 = .stop := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, rfl⟩ := list32 t ht
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [run, step, runtimeSplits, frame, fresh, imm, ext, readMem_store32, beVal_single]

set_option maxHeartbeats 4000000 in
/-- ClonesWithImmutableArgs' runtime: forwards the calldata followed by the
E bytes after the 55 (CODECOPY: zero past the end). -/
theorem runtime_forwards_cwia (e1 e0 : Nat) (a args : List Nat) (h : a.length = 20) (cd : List Nat)
    (hb : cd.length + (e1 * 256 + e0) < 2 ^ 256) (g v : Nat) (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimeCwia e1 e0 a ++ args) 40 (frame v sto)) (beVal a)
      (cd ++ takeD (e1 * 256 + e0) args) dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  have hm : add256 (e1 * 256 + e0) cd.length = cd.length + (e1 * 256 + e0) := by
    rw [add256_of_lt _ _ (by omega)]; omega
  have h2 := readMem_two (fun _ => 0) cd (runtimeCwia e1 e0 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ args) 55 (e1 * 256 + e0)
  have hd : (runtimeCwia e1 e0 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ args).drop 55 = args := by simp [runtimeCwia]
  rw [hd] at h2
  simp only [runtimeCwia, List.cons_append, List.nil_append] at h2
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) (cd ++ takeD (e1 * 256 + e0) args) with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimeCwia, frame, fresh, imm, hm, h2, hr, readMem_copyIn_all, beVal_single,
        beVal_two]

set_option maxHeartbeats 4000000 in
/-- EIP-3448's runtime: forwards the calldata followed by the metadata. -/
theorem runtime_forwards_meta (a md : List Nat) (h : a.length = 20) (cd : List Nat)
    (hb : 54 + md.length < 2 ^ 256) (hc : cd.length + md.length < 2 ^ 256) (g v : Nat) (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtimeMeta a ++ md) 40 (frame v sto)) (beVal a) (cd ++ md) dc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  have hs : sub256 (runtimeMeta [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ md).length 54 = md.length := by
    rw [sub256_of_le _ _ (by simp [runtimeMeta]) (by simp [runtimeMeta]; omega)]; simp [runtimeMeta]
  have hm : add256 cd.length md.length = cd.length + md.length := add256_of_lt _ _ hc
  have h2 := readMem_two (fun _ => 0) cd (runtimeMeta [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ md) 54 md.length
  have hd : (runtimeMeta [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ md).drop 54 = md := by simp [runtimeMeta]
  rw [hd, takeD_self] at h2
  simp only [runtimeMeta, List.cons_append, List.nil_append, List.length_cons] at h2 hs
  cases hr : dc (beVal [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) (cd ++ md) with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtimeMeta, frame, fresh, imm, hs, hm, h2, hr, readMem_copyIn_all, beVal_single]

/-- Solady's ERC-1967 runtime: forwards the calldata to the address in the
implementation slot of the executing storage. -/
theorem runtime_forwards_1967 (args cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    forwardsTo (run cd g dc (runtime1967 ++ args) 40 (frame v sto)) (sto (beVal slot1967)) cd dc := by
  cases hr : dc (sto (beVal slot1967)) cd with
  | mk ok out =>
    cases ok <;>
      simp [forwardsTo, run, step, runtime1967, slot1967, frame, fresh, imm, hr, readMem_copyIn_all, beVal_single]
        at hr ⊢ <;> simp [hr]

/-- Part of a copy: `q` bytes at `p` inside `n` bytes copied from `k`. -/
theorem readMem_copyIn_sub (m : Nat → Nat) (k n p q : Nat) (data : List Nat) (h : p + q ≤ n) :
    readMem (copyIn m 0 k n data) p q = takeD q (data.drop (k + p)) := by
  unfold readMem takeD copyIn
  apply List.map_congr_left
  intro i hi
  have : i < q := List.mem_range.1 hi
  have e : k + (p + i - 0) = k + p + i := by omega
  simp [show p + i < n by omega, e, List.getD_eq_getElem?_getD, Nat.add_assoc]

theorem takeD_append (l r : List Nat) : takeD l.length (l ++ r) = l := by
  unfold takeD
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]

/-- Solady's ERC-1967 init code stores the implementation in the slot and
returns the 61-byte runtime. -/
theorem init_1967 (a rest cd : List Nat) (h : a.length = 20) (g v : Nat) (sto : Nat → Nat) dc :
    let r := run cd g dc (init1967 a ++ runtime1967 ++ rest) 20 (frame v sto)
    r.2 = .ret runtime1967 ∧ r.1.sto (beVal slot1967) = beVal a := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  have hm := readMem_copyIn_sub (fun _ => 0) 34 61 9 32 (init1967 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ runtime1967 ++ rest) (by omega)
  have hr := readMem_copyIn_sub (fun _ => 0) 34 61 0 61 (init1967 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ runtime1967 ++ rest) (by omega)
  have d1 : (init1967 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ runtime1967 ++ rest).drop (34 + 9) = slot1967 ++ (runtime1967.drop 41 ++ rest) := by
    simp [init1967, runtime1967, slot1967]
  have d2 : (init1967 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] ++ runtime1967 ++ rest).drop (34 + 0) = runtime1967 ++ rest := by
    simp [init1967]
  have t1 := takeD_append slot1967 (runtime1967.drop 41 ++ rest)
  have t2 := takeD_append runtime1967 rest
  have l1 : slot1967.length = 32 := rfl
  have l2 : runtime1967.length = 61 := rfl
  rw [l1] at t1
  rw [l2] at t2
  rw [d1, t1] at hm
  rw [d2, t2] at hr
  simp only [init1967, runtime1967, slot1967, List.cons_append, List.nil_append] at hm hr
  simp [run, step, init1967, runtime1967, slot1967, frame, fresh, imm, beVal_single, hm, hr]

/-! 3. `clone_of` accepts exactly these init codes. -/

def headOz : List Nat := [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73]
def tailOz : List Nat := [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]
def headSolady : List Nat := [0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x73]
def tailSolady : List Nat := [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x2a, 0x57, 0xfd, 0x5b, 0xf3]
def headPush0 : List Nat := [0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0x73]
def tailPush0 : List Nat := [0x5a, 0xf4, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 0x29, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3]
def headSplits : List Nat := [0x36, 0x60, 0x2c, 0x57, 0x34, 0x3d, 0x52, 0x7f]
def midSplits : List Nat := [0x59, 0x3d, 0xa1, 0x00, 0x5b, 0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x73]
def tailSplits : List Nat := [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x57, 0x57, 0xfd, 0x5b, 0xf3]
def headCwia : List Nat := [0x3d, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x37, 0x61]
def midCwia : List Nat := [0x60, 0x37, 0x36, 0x39, 0x36, 0x61]
def mid2Cwia : List Nat := [0x01, 0x3d, 0x73]
def tailCwia : List Nat := [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x35, 0x57, 0xfd, 0x5b, 0xf3]
def headMeta : List Nat :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x3d, 0x60, 0x36, 0x80, 0x38, 0x03, 0x80, 0x91, 0x36, 0x39, 0x36, 0x01, 0x3d, 0x73]
def tailMeta : List Nat := [0x5a, 0xf4, 0x3d, 0x3d, 0x93, 0x80, 0x3e, 0x60, 0x34, 0x57, 0xfd, 0x5b, 0xf3]
def argsRest : List Nat := [0x3d, 0x81, 0x60, 0x0a, 0x3d, 0x39, 0xf3]
def init1967A : List Nat := [0x60, 0x3d, 0x3d, 0x81, 0x60, 0x22, 0x3d, 0x39, 0x73]
def init1967B : List Nat := [0x60, 0x09, 0x51, 0x55, 0xf3]

/-- `l[k ..]` starts with `p`. The runtime compares `bytes_at` values, the
big-endian numbers of equal-length byte strings, which are equal exactly
when the bytes are (`beVal_inj`); every pattern ends in a nonzero byte, so
`bytes_at`'s zeros past the end never match one. -/
def at_ (l : List Nat) (k : Nat) (p : List Nat) : Prop := (l.drop k).take p.length = p

instance (l : List Nat) (k : Nat) (p : List Nat) : Decidable (at_ l k p) := by unfold at_; infer_instance

/-- rt::create's init forms: the offset and length of the runtime code. -/
def initForm (c : List Nat) : Option (Nat × Nat) :=
  if at_ c 0 [0x3d, 0x60] ∧ at_ c 3 [0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3] then some (10, c.getD 2 0)
  else if at_ c 0 [0x60] ∧ at_ c 2 [0x3d, 0x81, 0x60, 0x09, 0x3d, 0x39, 0xf3] then some (9, c.getD 1 0)
  else if at_ c 0 [0x60] ∧ at_ c 2 [0x5f, 0x81, 0x60, 0x09, 0x5f, 0x39, 0xf3] then some (9, c.getD 1 0)
  else if at_ c 0 [0x61] ∧ at_ c 3 argsRest then some (10, c.getD 1 0 * 256 + c.getD 2 0)
  else if at_ c 0 initMeta then some (11, c.length - 11)
  else none

/-- rt::create::runtime_form: (implementation, recv, topic, suffix). -/
def runtimeForm (rt : List Nat) : Option (Nat × Bool × Nat × List Nat) :=
  let m := rt.length
  if 45 ≤ m ∧ at_ rt 0 headOz ∧ at_ rt 30 tailOz then some (beVal ((rt.drop 10).take 20), false, 0, [])
  else if 44 ≤ m ∧ at_ rt 0 headSolady ∧ at_ rt 31 tailSolady then some (beVal ((rt.drop 11).take 20), false, 0, [])
  else if 45 ≤ m ∧ at_ rt 0 headPush0 ∧ at_ rt 29 tailPush0 then some (beVal ((rt.drop 9).take 20), false, 0, [])
  else if 89 ≤ m ∧ at_ rt 0 headSplits ∧ at_ rt 40 midSplits ∧ at_ rt 76 tailSplits then
    some (beVal ((rt.drop 56).take 20), true, beVal ((rt.drop 8).take 32), [])
  else if 55 ≤ m ∧ at_ rt 0 headCwia ∧ at_ rt 11 midCwia ∧ at_ rt 17 [rt.getD 9 0, rt.getD 10 0] ∧
      at_ rt 19 mid2Cwia ∧ at_ rt 42 tailCwia then
    some (beVal ((rt.drop 22).take 20), false, 0, takeD (rt.getD 9 0 * 256 + rt.getD 10 0) (rt.drop 55))
  else if 54 ≤ m ∧ at_ rt 0 headMeta ∧ at_ rt 41 tailMeta then
    some (beVal ((rt.drop 21).take 20), false, 0, rt.drop 54)
  else none

/-- What HdClone records (rt::create::Clone). -/
structure Clone where
  kind : Nat
  impl : Nat
  code : List Nat
  recv : Bool
  topic : Nat
  suffix : List Nat

/-- rt::create::clone_of on the init code `c`. -/
def cloneOf (c : List Nat) : Option Clone :=
  if c.length < 53 ∨ 49152 < c.length then none
  else if 95 ≤ c.length ∧ at_ c 0 init1967A ∧ at_ c 29 init1967B ∧ at_ c 34 runtime1967 then
    some ⟨1, beVal ((c.drop 9).take 20), takeD 61 (c.drop 34), false, 0, []⟩
  else match initForm c with
    | none => none
    | some (off, L) =>
      if 24576 < L then none
      else match runtimeForm (takeD L (c.drop off)) with
        | none => none
        | some (i, recv, t, sfx) => some ⟨0, i, takeD L (c.drop off), recv, t, sfx⟩

/-- What the proxy's runtime code does, as HdClone runs it: with empty
calldata and `recv`, one LOG1 (topic, call value) and a stop; otherwise one
DELEGATECALL of the implementation (kind 1: the address in the ERC-1967
slot of the executing storage) with the calldata followed by `suffix`,
then the callee's return data returned or reverted. -/
def Behaves (k : Clone) : Prop :=
  (∀ cd g dc v sto, cd.length < 2 ^ 255 → ¬(k.recv = true ∧ cd = []) →
    forwardsTo (run cd g dc k.code 40 (frame v sto)) (if k.kind = 1 then sto (beVal slot1967) else k.impl)
      (cd ++ k.suffix) dc) ∧
  (k.recv = true → ∀ g dc v sto,
    (run [] g dc k.code 20 (frame v sto)).1.logs = [(k.topic, bytesBE 32 v)] ∧
      (run [] g dc k.code 20 (frame v sto)).1.calls = [] ∧ (run [] g dc k.code 20 (frame v sto)).2 = .stop)

/-- Byte strings of equal length with equal big-endian values are equal:
comparing `bytes_at` numbers is comparing bytes. -/
theorem beVal_inj (l₁ l₂ : List Nat) (h₁ : ∀ b ∈ l₁, b < 256) (h₂ : ∀ b ∈ l₂, b < 256)
    (hl : l₁.length = l₂.length) (hv : beVal l₁ = beVal l₂) : l₁ = l₂ := by
  rw [← TloadProbeProof.bytesBE_beVal l₁ h₁, ← TloadProbeProof.bytesBE_beVal l₂ h₂, hl, hv]

/-- Splitting at a match. -/
theorem at_split (l : List Nat) (k : Nat) (p : List Nat) (h : at_ l k p) : l.drop k = p ++ l.drop (k + p.length) := by
  unfold at_ at h
  rw [← List.take_append_drop p.length (l.drop k), h, List.drop_drop, Nat.add_comm]

theorem take_split (l : List Nat) (k n : Nat) : l.drop k = (l.drop k).take n ++ l.drop (k + n) := by
  have := (List.take_append_drop n (l.drop k)).symm
  rw [List.drop_drop] at this
  first | exact this | (rw [Nat.add_comm] at this; exact this)

theorem getD_split (l : List Nat) (k : Nat) (h : k < l.length) : l.drop k = [l.getD k 0] ++ l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem take_length (l : List Nat) (k n : Nat) (h : k + n ≤ l.length) : ((l.drop k).take n).length = n := by
  simp; omega

/-- Each init form returns its runtime code. -/
theorem initForm_sound (c : List Nat) (off L : Nat) (hn : 53 ≤ c.length ∧ c.length ≤ 49152)
    (h : initForm c = some (off, L)) (cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc :
    (run cd g dc c 20 (frame v sto)).2 = .ret (takeD L (c.drop off)) := by
  have e0 : c = c.drop 0 := by simp
  unfold initForm at h
  by_cases h1 : at_ c 0 [0x3d, 0x60] ∧ at_ c 3 [0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3]
  · rw [if_pos h1] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    have s0 := at_split c 0 _ h1.1
    have s2 := getD_split c 2 (by omega)
    have s3 := at_split c 3 _ h1.2
    have hc : c = initOzL (c.getD 2 0) ++ c.drop 10 := by
      conv => lhs; rw [e0, s0]
      simp only [List.length_cons, List.length_nil] at s0 s3 ⊢
      rw [s2, s3]; simp [initOzL]
    rw [hc, init_returns_oz_form, ← hc]
  rw [if_neg h1] at h
  by_cases h2 : at_ c 0 [0x60] ∧ at_ c 2 [0x3d, 0x81, 0x60, 0x09, 0x3d, 0x39, 0xf3]
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    have s0 := at_split c 0 _ h2.1
    have s1 := getD_split c 1 (by omega)
    have s2 := at_split c 2 _ h2.2
    have hc : c = initSoladyL (c.getD 1 0) ++ c.drop 9 := by
      conv => lhs; rw [e0, s0]
      simp only [List.length_cons, List.length_nil] at s0 s2 ⊢
      rw [s1, s2]; simp [initSoladyL]
    rw [hc, init_returns_solady_form, ← hc]
  rw [if_neg h2] at h
  by_cases h3 : at_ c 0 [0x60] ∧ at_ c 2 [0x5f, 0x81, 0x60, 0x09, 0x5f, 0x39, 0xf3]
  · rw [if_pos h3] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    have s0 := at_split c 0 _ h3.1
    have s1 := getD_split c 1 (by omega)
    have s2 := at_split c 2 _ h3.2
    have hc : c = initPush0L (c.getD 1 0) ++ c.drop 9 := by
      conv => lhs; rw [e0, s0]
      simp only [List.length_cons, List.length_nil] at s0 s2 ⊢
      rw [s1, s2]; simp [initPush0L]
    rw [hc, init_returns_push0_form, ← hc]
  rw [if_neg h3] at h
  by_cases h4 : at_ c 0 [0x61] ∧ at_ c 3 argsRest
  · rw [if_pos h4] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    have s0 := at_split c 0 _ h4.1
    have s1 := getD_split c 1 (by omega)
    have s2 := getD_split c 2 (by omega)
    have s3 := at_split c 3 _ h4.2
    have hc : c = initArgs (c.getD 1 0) (c.getD 2 0) ++ c.drop 10 := by
      conv => lhs; rw [e0, s0]
      simp only [List.length_cons, List.length_nil, argsRest] at s0 s3 ⊢
      rw [s1, s2, s3]; simp [initArgs]
    rw [hc, init_returns_args_form, ← hc]
  rw [if_neg h4] at h
  by_cases h5 : at_ c 0 initMeta
  · rw [if_pos h5] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    have s0 := at_split c 0 _ h5
    have hc : c = initMeta ++ c.drop 11 := by
      conv => lhs; rw [e0, s0]
      simp [initMeta]
    have hl : (c.drop 11).length = c.length - 11 := by simp
    rw [← hl, takeD_self]
    conv => lhs; rw [hc]
    exact init_returns_meta _ _ _ _ _ _ (by simp; omega)
  rw [if_neg h5] at h
  cases h

theorem at_split' (l : List Nat) (k k' : Nat) (p : List Nat) (h : at_ l k p) (hk : k + p.length = k') :
    l.drop k = p ++ l.drop k' := by subst hk; exact at_split l k p h

theorem take_split' (l : List Nat) (k n k' : Nat) (hk : k + n = k') : l.drop k = (l.drop k).take n ++ l.drop k' := by
  subst hk; exact take_split l k n

theorem getD_split' (l : List Nat) (k k' : Nat) (h : k < l.length) (hk : k + 1 = k') :
    l.drop k = [l.getD k 0] ++ l.drop k' := by subst hk; exact getD_split l k h

theorem big : (24576 : Nat) + 65536 < 2 ^ 256 := by decide

theorem getD_byte (l : List Nat) (h : ∀ x ∈ l, x < 256) (k : Nat) : l.getD k 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hk)

theorem takeD_byte (l : List Nat) (n : Nat) (h : ∀ x ∈ l, x < 256) : ∀ x ∈ takeD n l, x < 256 := by
  intro x hx
  unfold takeD at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact getD_byte l h i

theorem drop_byte (l : List Nat) (k : Nat) (h : ∀ x ∈ l, x < 256) : ∀ x ∈ l.drop k, x < 256 :=
  fun x hx => h x (List.mem_of_mem_drop hx)

/-- Each runtime form behaves as HdClone runs it. -/
theorem runtimeForm_sound (rt : List Nat) (i : Nat) (recv : Bool) (t : Nat) (sfx : List Nat)
    (hm : rt.length ≤ 24576) (hbytes : ∀ x ∈ rt, x < 256) (h : runtimeForm rt = some (i, recv, t, sfx)) :
    Behaves ⟨0, i, rt, recv, t, sfx⟩ := by
  have e0 : rt = rt.drop 0 := by simp
  have hbig := big
  unfold runtimeForm at h
  dsimp only at h
  by_cases h1 : 45 ≤ rt.length ∧ at_ rt 0 headOz ∧ at_ rt 30 tailOz
  · rw [if_pos h1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : rt = runtimeOz ((rt.drop 10).take 20) ++ rt.drop 45 := by
      conv => lhs; rw [e0, at_split' rt 0 10 _ h1.2.1 rfl, take_split' rt 10 20 30 rfl, at_split' rt 30 45 _ h1.2.2 rfl]
      simp [runtimeOz, headOz, tailOz]
    refine ⟨fun cd g dc v sto _ _ => ?_, fun hr => by cases hr⟩
    have := runtime_forwards_oz _ (rt.drop 45) (take_length rt 10 20 (by omega)) cd g v sto dc
    rw [← hc] at this
    simpa using this
  rw [if_neg h1] at h
  by_cases h2 : 44 ≤ rt.length ∧ at_ rt 0 headSolady ∧ at_ rt 31 tailSolady
  · rw [if_pos h2] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : rt = runtimeSolady ((rt.drop 11).take 20) ++ rt.drop 44 := by
      conv => lhs; rw [e0, at_split' rt 0 11 _ h2.2.1 rfl, take_split' rt 11 20 31 rfl, at_split' rt 31 44 _ h2.2.2 rfl]
      simp [runtimeSolady, headSolady, tailSolady]
    refine ⟨fun cd g dc v sto _ _ => ?_, fun hr => by cases hr⟩
    have := runtime_forwards_solady _ (rt.drop 44) (take_length rt 11 20 (by omega)) cd g v sto dc
    rw [← hc] at this
    simpa using this
  rw [if_neg h2] at h
  by_cases h3 : 45 ≤ rt.length ∧ at_ rt 0 headPush0 ∧ at_ rt 29 tailPush0
  · rw [if_pos h3] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : rt = runtimePush0 ((rt.drop 9).take 20) ++ rt.drop 45 := by
      conv => lhs; rw [e0, at_split' rt 0 9 _ h3.2.1 rfl, take_split' rt 9 20 29 rfl, at_split' rt 29 45 _ h3.2.2 rfl]
      simp [runtimePush0, headPush0, tailPush0]
    refine ⟨fun cd g dc v sto _ _ => ?_, fun hr => by cases hr⟩
    have := runtime_forwards_push0 _ (rt.drop 45) (take_length rt 9 20 (by omega)) cd g v sto dc
    rw [← hc] at this
    simpa using this
  rw [if_neg h3] at h
  by_cases h4 : 89 ≤ rt.length ∧ at_ rt 0 headSplits ∧ at_ rt 40 midSplits ∧ at_ rt 76 tailSplits
  · rw [if_pos h4] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : rt = runtimeSplits ((rt.drop 8).take 32) ((rt.drop 56).take 20) ++ rt.drop 89 := by
      conv => lhs; rw [e0, at_split' rt 0 8 _ h4.2.1 rfl, take_split' rt 8 32 40 rfl, at_split' rt 40 56 _ h4.2.2.1 rfl, take_split' rt 56 20 76 rfl, at_split' rt 76 89 _ h4.2.2.2 rfl]
      simp [runtimeSplits, headSplits, midSplits, tailSplits]
    have ht := take_length rt 8 32 (by omega)
    have ha := take_length rt 56 20 (by omega)
    refine ⟨fun cd g dc v sto _ hn => ?_, fun _ g dc v sto => ?_⟩
    · have hcd : cd ≠ [] := fun e => hn ⟨rfl, e⟩
      have := runtime_forwards_splits _ _ (rt.drop 89) ht ha cd hcd g v sto dc
      rw [← hc] at this
      simpa using this
    · have := runtime_receive_splits _ _ (rt.drop 89) ht ha g v sto dc
      rw [← hc] at this
      exact this
  rw [if_neg h4] at h
  by_cases h5 : 55 ≤ rt.length ∧ at_ rt 0 headCwia ∧ at_ rt 11 midCwia ∧ at_ rt 17 [rt.getD 9 0, rt.getD 10 0] ∧
      at_ rt 19 mid2Cwia ∧ at_ rt 42 tailCwia
  · rw [if_pos h5] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hl, c0, c11, c17, c19, c42⟩ := h5
    have hc : rt = runtimeCwia (rt.getD 9 0) (rt.getD 10 0) ((rt.drop 22).take 20) ++ rt.drop 55 := by
      conv => lhs; rw [e0, at_split' rt 0 9 _ c0 rfl, getD_split' rt 9 10 (by omega) rfl, getD_split' rt 10 11 (by omega) rfl, at_split' rt 11 17 _ c11 rfl, at_split' rt 17 19 _ c17 rfl, at_split' rt 19 22 _ c19 rfl, take_split' rt 22 20 42 rfl, at_split' rt 42 55 _ c42 rfl]
      simp [runtimeCwia, headCwia, midCwia, mid2Cwia, tailCwia]
    refine ⟨fun cd g dc v sto hb _ => ?_, fun hr => by cases hr⟩
    have hE : cd.length + (rt.getD 9 0 * 256 + rt.getD 10 0) < 2 ^ 256 := by
      have := getD_byte rt hbytes 9
      have := getD_byte rt hbytes 10
      omega
    have := runtime_forwards_cwia (rt.getD 9 0) (rt.getD 10 0) _ (rt.drop 55) (take_length rt 22 20 (by omega)) cd hE g v sto dc
    rw [← hc] at this
    simpa using this
  rw [if_neg h5] at h
  by_cases h6 : 54 ≤ rt.length ∧ at_ rt 0 headMeta ∧ at_ rt 41 tailMeta
  · rw [if_pos h6] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc : rt = runtimeMeta ((rt.drop 21).take 20) ++ rt.drop 54 := by
      conv => lhs; rw [e0, at_split' rt 0 21 _ h6.2.1 rfl, take_split' rt 21 20 41 rfl, at_split' rt 41 54 _ h6.2.2 rfl]
      simp [runtimeMeta, headMeta, tailMeta]
    refine ⟨fun cd g dc v sto hb _ => ?_, fun hr => by cases hr⟩
    have := runtime_forwards_meta _ (rt.drop 54) (take_length rt 21 20 (by omega)) cd (by simp; omega) (by simp; omega) g v sto dc
    rw [← hc] at this
    simpa using this
  rw [if_neg h6] at h
  cases h

/-- Every init code `clone_of` accepts, run as init code, returns the
runtime code it records (an ERC-1967 proxy's also stores the
implementation in the slot); and that runtime does what HdClone does with
the record (`Behaves`). So HdClone behaves as the EVM's created contract. -/
theorem clone_of_sound (c : List Nat) (k : Clone) (hbytes : ∀ x ∈ c, x < 256) (h : cloneOf c = some k) :
    (∀ cd g dc v sto, (run cd g dc c 20 (frame v sto)).2 = .ret k.code ∧
      (k.kind = 1 → (run cd g dc c 20 (frame v sto)).1.sto (beVal slot1967) = k.impl)) ∧ Behaves k := by
  have e0 : c = c.drop 0 := by simp
  unfold cloneOf at h
  by_cases hn : c.length < 53 ∨ 49152 < c.length
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  by_cases h1 : 95 ≤ c.length ∧ at_ c 0 init1967A ∧ at_ c 29 init1967B ∧ at_ c 34 runtime1967
  · rw [if_pos h1] at h
    cases h
    have s34 := at_split' c 34 95 _ h1.2.2.2 rfl
    have hc : c = init1967 ((c.drop 9).take 20) ++ runtime1967 ++ c.drop 95 := by
      conv => lhs; rw [e0, at_split' c 0 9 _ h1.2.1 rfl, take_split' c 9 20 29 rfl, at_split' c 29 34 _ h1.2.2.1 rfl, at_split' c 34 95 _ h1.2.2.2 rfl]
      simp [init1967, init1967A, init1967B]
    have hcode : takeD 61 (c.drop 34) = runtime1967 := by
      rw [s34]; exact takeD_append runtime1967 _
    have ha := take_length c 9 20 (by omega)
    refine ⟨fun cd g dc v sto => ?_, fun cd g dc v sto _ _ => ?_, fun hr => by cases hr⟩
    · have := init_1967 _ (c.drop 95) cd ha g v sto dc
      rw [← hc] at this
      simp only [hcode]
      exact ⟨this.1, fun _ => this.2⟩
    · simp only [hcode]
      simpa using runtime_forwards_1967 [] cd g v sto dc
  rw [if_neg h1] at h
  cases hi : initForm c with
  | none => rw [hi] at h; cases h
  | some p =>
    obtain ⟨off, L⟩ := p
    rw [hi] at h
    dsimp only at h
    by_cases hL : 24576 < L
    · rw [if_pos hL] at h; cases h
    rw [if_neg hL] at h
    cases hr : runtimeForm (takeD L (c.drop off)) with
    | none => rw [hr] at h; cases h
    | some q =>
      obtain ⟨i, recv, t, sfx⟩ := q
      rw [hr] at h
      cases h
      refine ⟨fun cd g dc v sto => ⟨initForm_sound c off L (by omega) hi cd g v sto dc, fun e => by cases e⟩, ?_⟩
      exact runtimeForm_sound _ i recv t sfx (by simp [takeD]; omega)
        (takeD_byte _ _ (drop_byte c off hbytes)) hr

theorem takeD_exact (l : List Nat) (n : Nat) (h : l.length = n) : takeD n l = l := by
  subst h; exact takeD_self l

theorem cloneOf_of (c : List Nat) (off L : Nat) (hn : 53 ≤ c.length ∧ c.length ≤ 49152)
    (h0 : c.getD 0 0 ≠ 0x60 ∨ c.getD 1 0 ≠ 0x3d) (hi : initForm c = some (off, L)) (hL : L ≤ 24576) :
    cloneOf c = (runtimeForm (takeD L (c.drop off))).map
      (fun q => ⟨0, q.1, takeD L (c.drop off), q.2.1, q.2.2.1, q.2.2.2⟩) := by
  unfold cloneOf
  rw [if_neg (by omega), if_neg, hi]
  · simp only [if_neg (show ¬ 24576 < L by omega)]
    cases runtimeForm (takeD L (c.drop off)) <;> rfl
  · rintro ⟨_, h1, _⟩
    have := at_split c 0 _ h1
    simp [init1967A] at this
    rcases h0 with h0 | h0 <;> apply h0 <;> rw [this] <;> rfl

theorem rf_oz (a args : List Nat) (h : a.length = 20) :
    runtimeForm (runtimeOz a ++ args) = some (beVal a, false, 0, []) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [runtimeForm, at_, runtimeOz, headOz, tailOz]

theorem rf_solady (a : List Nat) (h : a.length = 20) :
    runtimeForm (runtimeSolady a) = some (beVal a, false, 0, []) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [runtimeForm, at_, runtimeSolady, headOz, tailOz, headSolady, tailSolady]

theorem rf_push0 (a : List Nat) (h : a.length = 20) :
    runtimeForm (runtimePush0 a) = some (beVal a, false, 0, []) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [runtimeForm, at_, runtimePush0, headOz, tailOz, headSolady, tailSolady, headPush0, tailPush0]

theorem rf_splits (t a : List Nat) (ht : t.length = 32) (h : a.length = 20) :
    runtimeForm (runtimeSplits t a) = some (beVal a, true, beVal t, []) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, rfl⟩ := list32 t ht
  simp [runtimeForm, at_, runtimeSplits, headOz, tailOz, headSolady, tailSolady, headPush0, tailPush0,
    headSplits, midSplits, tailSplits]

theorem rf_cwia (e1 e0 : Nat) (a args : List Nat) (h : a.length = 20) (hE : e1 * 256 + e0 = args.length) :
    runtimeForm (runtimeCwia e1 e0 a ++ args) = some (beVal a, false, 0, args) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [runtimeForm, at_, runtimeCwia, headOz, tailOz, headSolady, tailSolady, headPush0, tailPush0,
    headSplits, midSplits, tailSplits, headCwia, midCwia, mid2Cwia, tailCwia, hE, takeD_self]

theorem rf_meta (a md : List Nat) (h : a.length = 20) :
    runtimeForm (runtimeMeta a ++ md) = some (beVal a, false, 0, md) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
  simp [runtimeForm, at_, runtimeMeta, headOz, tailOz, headSolady, tailSolady, headPush0, tailPush0,
    headSplits, midSplits, tailSplits, headCwia, midCwia, mid2Cwia, tailCwia, headMeta, tailMeta]

set_option maxHeartbeats 4000000 in
/-- And it accepts each library's init code, for every implementation
address (20 bytes), topic, args and metadata: OpenZeppelin `clone` (and
ERC-6551's account, L = 45 + 128), Solady `clone` and `clone_PUSH0`, the
immutable-args form (OpenZeppelin 5.2+, Solady), 0xSplits v2 (with the 15
zero bytes its `create2` passes after the init code), wighawag
ClonesWithImmutableArgs, EIP-3448 and Solady's ERC-1967 proxy. -/
theorem clone_of_complete (a t args extra : List Nat) (h : a.length = 20) (ht : t.length = 32)
    (hx : args.length ≤ 20000) (he : extra.length ≤ 20000) :
    (45 + args.length < 256 →
      cloneOf (initOzL (45 + args.length) ++ runtimeOz a ++ args) = some ⟨0, beVal a, runtimeOz a ++ args, false, 0, []⟩) ∧
    cloneOf (initSoladyL 44 ++ runtimeSolady a) = some ⟨0, beVal a, runtimeSolady a, false, 0, []⟩ ∧
    cloneOf (initPush0L 45 ++ runtimePush0 a) = some ⟨0, beVal a, runtimePush0 a, false, 0, []⟩ ∧
    (∀ hi lo, hi * 256 + lo = 45 + args.length →
      cloneOf (initArgs hi lo ++ runtimeOz a ++ args) = some ⟨0, beVal a, runtimeOz a ++ args, false, 0, []⟩) ∧
    cloneOf (initSoladyL 89 ++ runtimeSplits t a ++ extra) = some ⟨0, beVal a, runtimeSplits t a, true, beVal t, []⟩ ∧
    (∀ hi lo e1 e0, hi * 256 + lo = 55 + args.length → e1 * 256 + e0 = args.length →
      cloneOf (initArgs hi lo ++ runtimeCwia e1 e0 a ++ args) =
        some ⟨0, beVal a, runtimeCwia e1 e0 a ++ args, false, 0, args⟩) ∧
    cloneOf (initMeta ++ runtimeMeta a ++ args) = some ⟨0, beVal a, runtimeMeta a ++ args, false, 0, args⟩ ∧
    cloneOf (init1967 a ++ runtime1967) = some ⟨1, beVal a, runtime1967, false, 0, []⟩ := by
  have lOz : (runtimeOz a).length = 45 := by simp [runtimeOz, h]
  have lSo : (runtimeSolady a).length = 44 := by simp [runtimeSolady, h]
  have lP0 : (runtimePush0 a).length = 45 := by simp [runtimePush0, h]
  have lSp : (runtimeSplits t a).length = 89 := by simp [runtimeSplits, h, ht]
  have lCw : ∀ e1 e0, (runtimeCwia e1 e0 a).length = 55 := by intro e1 e0; simp [runtimeCwia, h]
  have lMe : (runtimeMeta a).length = 54 := by simp [runtimeMeta, h]
  refine ⟨fun hL => ?_, ?_, ?_, fun hi lo hL => ?_, ?_, fun hi lo e1 e0 hL hE => ?_, ?_, ?_⟩
  · have hi : initForm (initOzL (45 + args.length) ++ runtimeOz a ++ args) = some (10, 45 + args.length) := by
      simp [initForm, at_, initOzL]
    rw [cloneOf_of _ _ _ (by simp [initOzL, lOz]; omega) (by simp [initOzL]) hi (by omega)]
    rw [show (initOzL (45 + args.length) ++ runtimeOz a ++ args).drop 10 = runtimeOz a ++ args by simp [initOzL],
      takeD_exact _ _ (by simp [lOz]), rf_oz a args h]
    rfl
  · have hi : initForm (initSoladyL 44 ++ runtimeSolady a) = some (9, 44) := by
      simp [initForm, at_, initSoladyL]
    rw [cloneOf_of _ _ _ (by simp [initSoladyL, lSo]) (by simp [initSoladyL]) hi (by omega)]
    rw [show (initSoladyL 44 ++ runtimeSolady a).drop 9 = runtimeSolady a by simp [initSoladyL],
      takeD_exact _ _ lSo, rf_solady a h]
    rfl
  · have hi : initForm (initPush0L 45 ++ runtimePush0 a) = some (9, 45) := by
      simp [initForm, at_, initPush0L]
    rw [cloneOf_of _ _ _ (by simp [initPush0L, lP0]) (by simp [initPush0L]) hi (by omega)]
    rw [show (initPush0L 45 ++ runtimePush0 a).drop 9 = runtimePush0 a by simp [initPush0L],
      takeD_exact _ _ lP0, rf_push0 a h]
    rfl
  · have hi' : initForm (initArgs hi lo ++ runtimeOz a ++ args) = some (10, 45 + args.length) := by
      simp [initForm, at_, initArgs, argsRest, hL]
    rw [cloneOf_of _ _ _ (by simp [initArgs, lOz]; omega) (by simp [initArgs]) hi' (by omega)]
    rw [show (initArgs hi lo ++ runtimeOz a ++ args).drop 10 = runtimeOz a ++ args by simp [initArgs],
      takeD_exact _ _ (by simp [lOz]), rf_oz a args h]
    rfl
  · have hi : initForm (initSoladyL 89 ++ runtimeSplits t a ++ extra) = some (9, 89) := by
      simp [initForm, at_, initSoladyL]
    rw [cloneOf_of _ _ _ (by simp [initSoladyL, lSp]; omega) (by simp [initSoladyL]) hi (by omega)]
    have tk := takeD_append (runtimeSplits t a) extra
    rw [lSp] at tk
    rw [show (initSoladyL 89 ++ runtimeSplits t a ++ extra).drop 9 = runtimeSplits t a ++ extra by simp [initSoladyL],
      tk, rf_splits t a ht h]
    rfl
  · have hi' : initForm (initArgs hi lo ++ runtimeCwia e1 e0 a ++ args) = some (10, 55 + args.length) := by
      simp [initForm, at_, initArgs, argsRest, hL]
    rw [cloneOf_of _ _ _ (by simp [initArgs, lCw]; omega) (by simp [initArgs]) hi' (by omega)]
    rw [show (initArgs hi lo ++ runtimeCwia e1 e0 a ++ args).drop 10 = runtimeCwia e1 e0 a ++ args by simp [initArgs],
      takeD_exact _ _ (by simp [lCw]), rf_cwia e1 e0 a args h hE]
    rfl
  · have hi : initForm (initMeta ++ runtimeMeta a ++ args) = some (11, 54 + args.length) := by
      simp [initForm, at_, initMeta, argsRest, lMe]
    rw [cloneOf_of _ _ _ (by simp [initMeta, lMe]; omega) (by simp [initMeta]) hi (by omega)]
    rw [show (initMeta ++ runtimeMeta a ++ args).drop 11 = runtimeMeta a ++ args by simp [initMeta],
      takeD_exact _ _ (by simp [lMe]), rf_meta a args h]
    rfl
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := list20 a h
    simp [cloneOf, at_, init1967, init1967A, init1967B, runtime1967, slot1967]
    decide

end Hyperdrive.ClonesProof
