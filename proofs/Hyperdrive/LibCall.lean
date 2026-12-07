import Hyperdrive.Memory

/-
Starknet library calls, and the felt encodings that cross them (the model
behind Split.lean and Outline.lean).

`library_call_syscall(class_hash, selector, calldata)` runs entry point
`selector` of the declared class `class_hash` for the calling contract. The
model (`LibCall`) trusts the Starknet OS for exactly this:
  LC-CONTEXT: the callee runs in the caller's execution context (contract
    address, caller, transaction info: `E` below) and on the caller's world
    (the storage of every contract, balances, events: `W` below);
  LC-RESULT: an Ok result is the felts the callee's entry point serialized,
    unchanged;
  LC-PANIC: a panicking callee returns Err with its panic data, possibly
    followed by felts the OS appends (`extra`), and its world changes are
    discarded (H-ROLLBACK, Frames.lean).
Which class a hash names is not part of the model: the split theorems take
it as the hypothesis that the hashes hyperdrive embeds name the classes it
compiled (A-SPLIT-HASH). Gas and other resource limits are not modelled: a
library call costs more than the code it replaces, and running out of gas is
an allowed divergence everywhere (SPEC section 5).

Encodings, transcribed from Cairo's Serde and rt/bytes.cairo:
  - Span<felt252>: [n, felts...]; u256: [low, high]; bool: [0 | 1];
  - Bytes (`to_felts` / `from_felts_prefix`): [len, 16-byte chunks...], the
    last chunk masked to its first len % 16 bytes;
  - an entry point returning Span<felt252> comes back as [n, felts...], and
    the runtime keeps `r.slice(1, r.len() - 1)`.
Each decoder undoes its encoder (`*_ser` below), whatever follows.

The frame record `Frame` and `ctx::new` are transcribed from rt/ctx.cairo.
-/

namespace Hyperdrive.LibCallProof

abbrev Felts := List Nat

/-- How an entry point (or a library call) ends: Ok with its serialized
result and the world after it, or a panic with its data. -/
inductive Out (W : Type) where
  | ok (r : Felts) (w : W)
  | panic (p : Felts)

/-- A class: the meaning of its entry points (context, selector, calldata,
world, outcome). -/
abbrev Class (E W : Type) := E → Nat → Felts → W → Out W → Prop

/-- The declared classes, by class hash. -/
abbrev Classes (E W : Type) := Nat → Option (Class E W)

/-- `library_call_syscall(h, sel, args)` from a frame in context `e` on world
`w` (LC-CONTEXT, LC-RESULT, LC-PANIC). -/
inductive LibCall {E W : Type} (cls : Classes E W) (e : E) (h sel : Nat) (args : Felts) (w : W) : Out W → Prop
  | ok {c r w'} : cls h = some c → c e sel args w (.ok r w') → LibCall cls e h sel args w (.ok r w')
  | panic {c p} (extra : Felts) : cls h = some c → c e sel args w (.panic p) →
      LibCall cls e h sel args w (.panic (p ++ extra))

/-- Outcomes equal up to felts the OS appends to panic data (which every
receiver ignores: `from_felts_prefix`, FramesProof.call_outcome). -/
def Ext {W : Type} : Out W → Out W → Prop
  | .ok r w, .ok r' w' => r = r' ∧ w = w'
  | .panic p, .panic q => ∃ extra, q = p ++ extra
  | _, _ => False

theorem ext_refl {W : Type} (o : Out W) : Ext o o := by
  cases o with
  | ok => exact ⟨rfl, rfl⟩
  | panic p => exact ⟨[], by simp⟩

theorem ext_trans {W : Type} {a b c : Out W} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  cases a <;> cases b <;> cases c <;> simp only [Ext] at h1 h2 ⊢
  · exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · obtain ⟨e1, rfl⟩ := h1; obtain ⟨e2, rfl⟩ := h2; exact ⟨e1 ++ e2, by simp⟩

/-! ## Serde -/

/-- Serde of Span<felt252>: the length, then the felts. -/
def serSpan (xs : Felts) : Felts := xs.length :: xs

def deSpan : Felts → Option (Felts × Felts)
  | [] => none
  | n :: rest => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

theorem deSpan_ser (xs rest : Felts) : deSpan (serSpan xs ++ rest) = some (xs, rest) := by
  simp [serSpan, deSpan]

/-- Serde of u256: low, then high. -/
def serU256 (v : Nat) : Felts := [v % 2 ^ 128, v / 2 ^ 128]

def deU256 : Felts → Option (Nat × Felts)
  | lo :: hi :: rest => if lo < 2 ^ 128 ∧ hi < 2 ^ 128 then some (hi * 2 ^ 128 + lo, rest) else none
  | _ => none

theorem deU256_ser (v : Nat) (hv : v < 2 ^ 256) (rest : Felts) : deU256 (serU256 v ++ rest) = some (v, rest) := by
  have h1 : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have h2 : v / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hv)
  simp only [serU256, List.cons_append, List.nil_append, deU256, h1, h2, and_self, ↓reduceIte]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Serde of bool. -/
def serBool (b : Bool) : Felts := [if b then 1 else 0]

def deBool : Felts → Option (Bool × Felts)
  | [] => none
  | x :: rest => if x = 0 then some (false, rest) else if x = 1 then some (true, rest) else none

theorem deBool_ser (b : Bool) (rest : Felts) : deBool (serBool b ++ rest) = some (b, rest) := by
  cases b <;> simp [serBool, deBool]

/-- Serde of felt252. -/
def deFelt : Felts → Option (Nat × Felts)
  | [] => none
  | x :: rest => some (x, rest)

theorem deFelt_ser (x : Nat) (rest : Felts) : deFelt (x :: rest) = some (x, rest) := rfl

/-- What the runtime keeps of a returned Span<felt252>: `r.slice(1, r.len() - 1)`. -/
def unspan (r : Felts) : Felts := (r.drop 1).take (r.length - 1)

theorem unspan_ser (xs : Felts) : unspan (serSpan xs) = xs := by
  simp [unspan, serSpan]

/-! ## Bytes -/

/-- rt::bytes::Bytes: 16-byte big-endian chunks and a length. -/
structure Bytes where
  len : Nat
  chunks : List Nat
  deriving DecidableEq

def nChunks (len : Nat) : Nat := (len + 15) / 16

def Bytes.empty : Bytes := ⟨0, []⟩

/-- The Bytes invariant: ceil(len / 16) chunks of 16 bytes, zero past `len`,
and a length that fits the u32 it is decoded into. -/
def Bytes.Canon (b : Bytes) : Prop :=
  b.len < 2 ^ 32 ∧ b.chunks.length = nChunks b.len ∧ (∀ c, c ∈ b.chunks → c < 2 ^ 128) ∧
    (b.len % 16 ≠ 0 → b.chunks.getD (nChunks b.len - 1) 0 % 256 ^ (16 - b.len % 16) = 0)

theorem Bytes.empty_canon : Bytes.empty.Canon := by
  refine ⟨by decide, rfl, by simp [Bytes.empty], by simp [Bytes.empty]⟩

/-- `to_felts`. -/
def toFelts (b : Bytes) : Felts := b.len :: b.chunks

/-- `from_felts_prefix`: `len` (a u32), n = ceil(len / 16) chunks (each a
u128), the last one masked when it is partial; anything after is ignored.
`none` is a panic. -/
def fromFeltsPrefix : Felts → Option Bytes
  | [] => none
  | len :: rest =>
    if len < 2 ^ 32 ∧ nChunks len ≤ rest.length then
      let n := nChunks len
      let keep := len % 16
      let full := if keep = 0 then n else n - 1
      let body := rest.take full
      if body.all (· < 2 ^ 128) then
        if keep = 0 then some ⟨len, body⟩
        else
          let c := rest.getD (n - 1) 0
          let drop := MemoryProof.Rt.pow2_128 (8 * (16 - keep))
          if c < 2 ^ 128 then some ⟨len, body ++ [c / drop * drop]⟩ else none
      else none
    else none

/-- rt::outline `take_bytes`: decode, then skip the n + 1 felts. -/
def takeBytes (d : Felts) : Option (Bytes × Felts) :=
  match fromFeltsPrefix d with
  | none => none
  | some b => some (b, d.drop (nChunks b.len + 1))

theorem take_last (l : List Nat) (h : l ≠ []) : l.take (l.length - 1) ++ [l.getD (l.length - 1) 0] = l := by
  have e := List.take_append_getLast l h
  rw [List.getLast_eq_getElem] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by cases l with | nil => exact absurd rfl h | cons => simp)]
  exact e

theorem fromFeltsPrefix_to (b : Bytes) (hb : b.Canon) (rest : Felts) :
    fromFeltsPrefix (toFelts b ++ rest) = some b := by
  obtain ⟨hl, hn, hc, hm⟩ := hb
  obtain ⟨len, cs⟩ := b
  simp only at hl hn hc hm
  have hlen : nChunks len ≤ (cs ++ rest).length := by simp [hn]
  simp only [toFelts, List.cons_append, fromFeltsPrefix, hl, hlen, and_self, ↓reduceIte]
  by_cases k0 : len % 16 = 0
  · simp only [k0, ↓reduceIte]
    rw [List.take_append_of_le_length (by omega), ← hn, List.take_length]
    have : cs.all (· < 2 ^ 128) = true := by simp only [List.all_eq_true, decide_eq_true_eq]; exact hc
    simp [this]
  · simp only [k0, ↓reduceIte]
    have n1 : 1 ≤ nChunks len := by unfold nChunks; omega
    rw [List.take_append_of_le_length (by omega)]
    have hall : (cs.take (nChunks len - 1)).all (· < 2 ^ 128) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro x hx; exact hc x (List.mem_of_mem_take hx)
    have hget : (cs ++ rest).getD (nChunks len - 1) 0 = cs.getD (nChunks len - 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have ne : cs ≠ [] := by intro e; rw [e] at hn; simp at hn; omega
    have lt : cs.getD (nChunks len - 1) 0 < 2 ^ 128 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hc _ (List.getElem_mem _)
    have hq : 8 * (16 - len % 16) < 128 := by omega
    have hp : MemoryProof.Rt.pow2_128 (8 * (16 - len % 16)) = 256 ^ (16 - len % 16) := by
      rw [MemoryProof.pow2_128_eq _ hq, Nat.pow_mul]
    have mk : cs.getD (nChunks len - 1) 0 / 256 ^ (16 - len % 16) * 256 ^ (16 - len % 16) =
        cs.getD (nChunks len - 1) 0 :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hm k0))
    simp only [hall, hget, lt, hp, mk, ↓reduceIte]
    rw [← hn, take_last cs ne]

theorem takeBytes_to (b : Bytes) (hb : b.Canon) (rest : Felts) :
    takeBytes (toFelts b ++ rest) = some (b, rest) := by
  unfold takeBytes
  rw [fromFeltsPrefix_to b hb rest]
  simp only [toFelts, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [← hb.2.1]
  simp

/-! ## The frame record (rt/ctx.cairo) -/

/-- `NO_CALLER`: u256 { high: 2^32, low: 0 }. -/
def NO_CALLER : Nat := 2 ^ 32 * 2 ^ 128

/-- rt::ctx::Frame, field by field. -/
structure Frame where
  calldata : Bytes
  returndata : Bytes
  code : Bytes
  isStatic : Bool
  value : Nat
  child : Nat
  childLen : Nat
  codeOwner : Nat
  caller : Nat
  deriving DecidableEq

/-- `ctx::new(calldata, code, is_static)`'s frame. -/
def ctxNew (calldata code : Bytes) (isStatic : Bool) : Frame :=
  ⟨calldata, Bytes.empty, code, isStatic, 0, 0, 0, 0, NO_CALLER⟩

end Hyperdrive.LibCallProof
