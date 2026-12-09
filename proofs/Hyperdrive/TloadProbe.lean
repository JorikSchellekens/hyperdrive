import Hyperdrive.Create

/-
Known raw init code (runtime/rt/create.cairo `known_init`,
runtime/precompiles.cairo `HdTloadProbe`). A shim outside the lowering: no
Yul is lowered here, so `lower_correct` says nothing about it. What is
proved is that the shim is what the EVM bytes mean and that it is chosen for
those bytes only.

1. Seaport 1.6's TLOAD probe init code 0x6002601e613d5c3d52f3, run on a
   model of the EVM instructions it uses, returns the runtime code 0x3d5c
   (`probe_init`).
2. That runtime code, with transient storage (Cancun and later), stops with
   empty output and leaves transient storage unchanged, for every transient
   storage and every value of RETURNDATASIZE (`probe_runtime`); without
   TLOAD it halts on an undefined instruction (`probe_runtime_no_tload`).
   HdTloadProbe's entry points succeed with no return data, which is the
   first outcome: the one Seaport's constructor finds on Ethereum.
3. `known_init`'s test (length 10, and the zero-padded first word equal to
   the payload shifted left by 22 bytes) holds exactly for the payload's 10
   bytes (`known_init_exact`): any other init code still reverts.
-/

namespace Hyperdrive.TloadProbeProof

open Hyperdrive.CreateProof

/-! A model of the instructions the probe uses. -/

/-- How a run ends: RETURN with its bytes, STOP (also the end of the code),
or an exceptional halt (an undefined instruction or a stack underflow). -/
inductive Halt
  | ret (out : List Nat)
  | stop
  | invalid
  deriving DecidableEq, Repr

/-- Machine state: program counter, stack (top first), memory as a byte
map, and transient storage. -/
structure St where
  pc : Nat
  stack : List Nat
  mem : Nat → Nat
  tstore : Nat → Nat

/-- Big-endian value of `k` code bytes from `i`. -/
def imm (code : List Nat) (i k : Nat) : Nat := beVal ((code.drop i).take k)

/-- MSTORE: the 32 big-endian bytes of `v` at `p`. -/
def mstore (m : Nat → Nat) (p v : Nat) : Nat → Nat :=
  fun a => if p ≤ a ∧ a < p + 32 then v / 256 ^ (31 - (a - p)) % 256 else m a

/-- One instruction. `rds` is RETURNDATASIZE; `cancun` says whether TLOAD
(0x5c) is defined. `none`: keep running. -/
def step (cancun : Bool) (rds : Nat) (code : List Nat) (s : St) : St ⊕ Halt :=
  match code[s.pc]? with
  | none => .inr .stop
  | some 0x00 => .inr .stop
  | some 0x60 => .inl { s with pc := s.pc + 2, stack := imm code (s.pc + 1) 1 :: s.stack }
  | some 0x61 => .inl { s with pc := s.pc + 3, stack := imm code (s.pc + 1) 2 :: s.stack }
  | some 0x3d => .inl { s with pc := s.pc + 1, stack := rds :: s.stack }
  | some 0x52 =>
    match s.stack with
    | p :: v :: rest => .inl { s with pc := s.pc + 1, stack := rest, mem := mstore s.mem p v }
    | _ => .inr .invalid
  | some 0xf3 =>
    match s.stack with
    | p :: n :: _ => .inr (.ret ((List.range n).map (fun i => s.mem (p + i))))
    | _ => .inr .invalid
  | some 0x5c =>
    if cancun then
      match s.stack with
      | k :: rest => .inl { s with pc := s.pc + 1, stack := s.tstore k :: rest }
      | _ => .inr .invalid
    else .inr .invalid
  | some _ => .inr .invalid

/-- Run at most `fuel` instructions; the final state and how it halted. -/
def run (cancun : Bool) (rds : Nat) (code : List Nat) : Nat → St → St × Halt
  | 0, s => (s, .invalid)
  | fuel + 1, s =>
    match step cancun rds code s with
    | .inl s' => run cancun rds code fuel s'
    | .inr h => (s, h)

/-- A fresh frame: pc 0, empty stack, zero memory. -/
def fresh (t : Nat → Nat) : St := { pc := 0, stack := [], mem := fun _ => 0, tstore := t }

/-- seaport-types ConsiderationConstants `_TLOAD_TEST_PAYLOAD`. -/
def payload : Nat := 0x6002601e613d5c3d52f3

/-- Its 10 bytes: PUSH1 2, PUSH1 30, PUSH2 0x3d5c, RETURNDATASIZE, MSTORE,
RETURN. -/
def initCode : List Nat := [0x60, 0x02, 0x60, 0x1e, 0x61, 0x3d, 0x5c, 0x3d, 0x52, 0xf3]

/-- RETURNDATASIZE, TLOAD. -/
def runtimeCode : List Nat := [0x3d, 0x5c]

theorem initCode_eq : initCode = bytesBE 10 payload := by decide

/-- The init code returns 0x3d5c, in a fresh creation frame (RETURNDATASIZE
is 0 there), with or without TLOAD (the init code does not use it). -/
theorem probe_init (cancun : Bool) (t : Nat → Nat) :
    (run cancun 0 initCode 10 (fresh t)).2 = .ret runtimeCode := by
  cases cancun <;> simp [run, step, initCode, fresh, imm, beVal, mstore, runtimeCode, List.range_succ]

/-- With TLOAD, the runtime code stops with no output, for any transient
storage and any RETURNDATASIZE, and leaves transient storage as it was. -/
theorem probe_runtime (t : Nat → Nat) (rds : Nat) :
    let r := run true rds runtimeCode 3 (fresh t)
    r.2 = .stop ∧ r.1.tstore = t := by
  simp [run, step, runtimeCode, fresh]

/-- Without TLOAD the runtime code halts exceptionally: what the probe
detects. -/
theorem probe_runtime_no_tload (t : Nat → Nat) (rds : Nat) :
    (run false rds runtimeCode 3 (fresh t)).2 = .invalid := by
  simp [run, step, runtimeCode, fresh]

/-! `known_init` matches exactly the payload. -/

theorem beVal_lt (l : List Nat) (h : ∀ b ∈ l, b < 256) : beVal l < 256 ^ l.length := by
  induction l with
  | nil => simp [beVal]
  | cons b t ih =>
    simp only [beVal, List.length_cons]
    have hb : b < 256 := h b (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.pow_succ]
    have : b * 256 ^ t.length + beVal t < (b + 1) * 256 ^ t.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc b * 256 ^ t.length + beVal t < (b + 1) * 256 ^ t.length := this
      _ ≤ 256 * 256 ^ t.length := Nat.mul_le_mul_right _ hb
      _ = 256 ^ t.length * 256 := Nat.mul_comm _ _

/-- A byte list is the big-endian bytes of its value. -/
theorem bytesBE_beVal (l : List Nat) (h : ∀ b ∈ l, b < 256) : bytesBE l.length (beVal l) = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb : b < 256 := h b (by simp)
    have ht : ∀ x ∈ t, x < 256 := fun x hx => h x (by simp [hx])
    have hlt := beVal_lt t ht
    have hpos : 0 < 256 ^ t.length := Nat.pow_pos (by decide)
    simp only [beVal, List.length_cons, bytesBE]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt hb]
    · rw [← bytesBE_mod t.length _ (256 ^ t.length) (Nat.dvd_refl _)]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      exact ih ht

theorem beVal_append_zeros (l : List Nat) (k : Nat) :
    beVal (l ++ List.replicate k 0) = beVal l * 256 ^ k := by
  induction l with
  | nil =>
    simp only [List.nil_append, beVal, Nat.zero_mul]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate, beVal, ih]
  | cons b t ih =>
    simp only [List.cons_append, beVal, List.length_append, List.length_replicate, ih, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc]

/-- `known_init`: `n = 10` and `load_word` of the 10 bytes (zero-padded to
32) equals TLOAD_PROBE_INIT, the payload shifted left by 22 bytes. That
holds exactly when the bytes are the payload's. -/
theorem known_init_exact (code : List Nat) (hb : ∀ b ∈ code, b < 256) :
    (code.length = 10 ∧ beVal (code ++ List.replicate 22 0) = payload * 256 ^ 22) ↔ code = initCode := by
  constructor
  · rintro ⟨hl, hv⟩
    rw [beVal_append_zeros] at hv
    have hv' : beVal code = payload := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hv
    rw [← bytesBE_beVal code hb, hl, hv', initCode_eq]
  · rintro rfl
    exact ⟨rfl, by decide⟩

end Hyperdrive.TloadProbeProof
