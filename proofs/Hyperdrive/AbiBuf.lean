import Hyperdrive.Create
import Hyperdrive.Memory

/-!
# Typed ABI, part 1: the byte buffer (runtime/rt/abi.cairo `Buf`)

The typed entry points build EVM calldata in a `Buf`: whole big-endian
16-byte chunks, then `acc`, the last `acc_len` (< 16) bytes, right-aligned.
This file gives a `Buf` its meaning as a byte list (`Buf.bytes`) and proves
that each writer appends exactly the bytes the Solidity ABI prescribes:
`put` the n big-endian bytes of v, `put_u256` a 32-byte word, `put_i128`
the sign-extended two's-complement word, `put_bytes_n` a left-aligned
`bytesN`, `put_bytes31` and `put_byte_array` a length word, the bytes and
zero padding to a multiple of 32, `append` another buffer, and that
`finish` writes `[len, chunks...]`, the wire format of `__evm_call`
(the bytes in 16-byte chunks, the last one zero padded).

Cairo's u128 arithmetic panics on overflow; the invariant `Inv` shows it
never does here (every chunk and `acc` stays below its bound).
-/

namespace Hyperdrive.AbiProof

open Hyperdrive.CreateProof (bytesBE bytesBE_length bytesBE_split bytesBE_mod beVal bytesBE_val bytesBE_lt)

/-- `pow2_128(8 n)` is 256^n for n < 16. -/
theorem pow2_8 (n : Nat) (h : n < 16) : MemoryProof.Rt.pow2_128 (8 * n) = 256 ^ n := by
  rw [MemoryProof.pow2_128_eq _ (by omega), Nat.pow_mul]

theorem two128 : (2 : Nat) ^ 128 = 256 ^ 16 := by decide

theorem p256 (n : Nat) : 0 < 256 ^ n := Nat.pos_of_ne_zero (by simp)

/-- k + n bytes of a * 256^n + v are the k bytes of a, then the n bytes of v. -/
theorem bytesBE_cat (k n a v : Nat) (hv : v < 256 ^ n) :
    bytesBE (k + n) (a * 256 ^ n + v) = bytesBE k a ++ bytesBE n v := by
  rw [bytesBE_split]
  have hp : 0 < 256 ^ n := Nat.pow_pos (by decide)
  have e1 : (a * 256 ^ n + v) / 256 ^ n = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hv, Nat.add_zero]
  have e2 : bytesBE n (a * 256 ^ n + v) = bytesBE n v := by
    rw [← bytesBE_mod n (a * 256 ^ n + v) (256 ^ n) (Nat.dvd_refl _)]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [e1, e2]

theorem bytesBE_zero (n : Nat) : bytesBE n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CreateProof.bytesBE, ih, List.replicate_succ]

/-! ## The buffer -/

structure Buf where
  chunks : List Nat
  acc : Nat
  accLen : Nat

/-- The bytes a buffer holds. -/
def Buf.bytes (b : Buf) : List Nat := b.chunks.flatMap (bytesBE 16) ++ bytesBE b.accLen b.acc

/-- Chunks are u128s, `acc` holds `acc_len` < 16 bytes. -/
def Inv (b : Buf) : Prop := (∀ c ∈ b.chunks, c < 2 ^ 128) ∧ b.accLen < 16 ∧ b.acc < 256 ^ b.accLen

/-- A `ByteArray`'s Serde form: `[n, word_0 .. word_{n-1}, pending_word, pending_word_len]`
(corelib's derived Serde of the struct `{ data: Array<bytes31>, pending_word,
pending_word_len }`), each word the big-endian value of 31 bytes. -/
def baWords (bs : List Nat) : List Nat :=
  if _h : bs.length < 31 then [] else beVal (bs.take 31) :: baWords (bs.drop 31)
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

def baPending (bs : List Nat) : List Nat := bs.drop (31 * (bs.length / 31))

def baSer (bs : List Nat) : List Nat :=
  [bs.length / 31] ++ baWords bs ++ [beVal (baPending bs), (baPending bs).length]

namespace Rt

/-- `buf()` -/
def buf : Buf := ⟨[], 0, 0⟩

/-- `call(sel)`: the selector's 4 bytes. -/
def call (sel : Nat) : Buf := ⟨[], sel, 4⟩

/-- `len(b)` -/
def len (b : Buf) : Nat := 16 * b.chunks.length + b.accLen

/-- `put(ref b, v, n)` -/
def put (b : Buf) (v n : Nat) : Buf :=
  if n = 0 then b else
  if b.accLen = 0 then
    (if n = 16 then { b with chunks := b.chunks ++ [v] } else { b with acc := v, accLen := n })
  else
  let total := b.accLen + n
  if total < 16 then { b with acc := b.acc * MemoryProof.Rt.pow2_128 (8 * n) + v, accLen := total } else
  let k := total - 16
  let sk := MemoryProof.Rt.pow2_128 (8 * k)
  { chunks := b.chunks ++ [b.acc * MemoryProof.Rt.pow2_128 (8 * (16 - b.accLen)) + v / sk],
    acc := v % sk, accLen := k }

/-- `put_u256(ref b, w)`: high half, then low half. -/
def put_u256 (b : Buf) (w : Nat) : Buf := put (put b (w / 2 ^ 128) 16) (w % 2 ^ 128) 16

def put_bool (b : Buf) (v : Bool) : Buf := put_u256 b (if v then 1 else 0)

/-- `put_i128(ref b, v)`: `f = v.into()` is the felt v mod P; a negative v
is written as the word (2^128 - 1, f + 2^128), whose low half is computed in
the field (P + v + 2^128 = 2^128 + v once reduced, as v >= -2^127). -/
def put_i128 (b : Buf) (v : Int) : Buf :=
  if v < 0 then put_u256 b ((2 ^ 128 - 1) * 2 ^ 128 + (v + 2 ^ 128).toNat)
  else put_u256 b v.toNat

/-- `put_bytes_n(ref b, v, n)`: shift the N-byte integer to the top of the word. -/
def put_bytes_n (b : Buf) (v n : Nat) : Buf :=
  let w := v
  let s := 8 * (32 - n)
  let w := if s ≥ 128 then (w % 2 ^ 128 * MemoryProof.Rt.pow2_128 (s - 128)) * 2 ^ 128
    else w * MemoryProof.Rt.pow2_128 s % 2 ^ 256
  put_u256 b w

/-- `put_offset(ref b, head, tail)` -/
def put_offset (b : Buf) (head : Nat) (tail : Buf) : Buf := put_u256 b (head + len tail)

/-- `append(ref b, src)`: every chunk of src, then its acc. -/
def append (b src : Buf) : Buf := put (src.chunks.foldl (fun b c => put b c 16) b) src.acc src.accLen

/-- `pad(ref b, base)`'s loop: k zero bytes, at most 16 at a time. -/
def zeros (b : Buf) (k : Nat) : Buf :=
  if _h : k = 0 then b else
  let n := if k > 16 then 16 else k
  zeros (put b 0 n) (k - n)
termination_by k
decreasing_by all_goals (simp_wf; split <;> omega)

/-- `pad(ref b, base)` -/
def pad (b : Buf) (base : Nat) : Buf := zeros b ((32 - (len b - base) % 32) % 32)

/-- `put_bytes31(ref b, w, n)` -/
def put_bytes31 (b : Buf) (w n : Nat) : Buf :=
  if n > 16 then put (put b (w / 2 ^ 128) (n - 16)) (w % 2 ^ 128) 16 else put b (w % 2 ^ 128) n

/-- The loop of `put_byte_array` over the full words. -/
def putWords (b : Buf) : List Nat → Buf
  | [] => b
  | w :: ws => putWords (put_bytes31 b w 31) ws

/-- `put_byte_array(ref b, s)`: length word, the words of `s.serialize()`,
the pending word, padding. -/
def put_byte_array (b : Buf) (bs : List Nat) : Buf :=
  let b := put_u256 b bs.length
  let base := len b
  let ser := baSer bs
  let n := ser.getD 0 0
  let b := putWords b ((ser.drop 1).take n)
  let pending := ser.getD (n + 1) 0
  let plen := ser.getD (n + 2) 0
  pad (put_bytes31 b pending plen) base

/-- `finish(b)`: `[len, chunks..., acc padded]`. -/
def finish (b : Buf) : List Nat :=
  [16 * b.chunks.length + b.accLen] ++ b.chunks ++
    (if b.accLen ≠ 0 then [b.acc * MemoryProof.Rt.pow2_128 (8 * (16 - b.accLen))] else [])

end Rt

/-! ## The wire format: bytes in 16-byte chunks, the last one zero padded -/

/-- The chunks of a byte list: 16 bytes each, big-endian, the last padded. -/
def chunksOf (bs : List Nat) : List Nat :=
  if h : bs = [] then [] else
  beVal ((bs.take 16) ++ List.replicate (16 - (bs.take 16).length) 0) :: chunksOf (bs.drop 16)
termination_by bs.length
decreasing_by simp; have : bs.length ≠ 0 := by simpa using h
              omega

/-- `[len, chunks...]` of a byte list. -/
def wire (bs : List Nat) : List Nat := bs.length :: chunksOf bs

/-! ## Proofs -/

theorem bytes_length (b : Buf) : b.bytes.length = 16 * b.chunks.length + b.accLen := by
  unfold Buf.bytes
  simp only [List.length_append, List.length_flatMap, bytesBE_length]
  induction b.chunks with
  | nil => simp
  | cons c cs ih => simp [List.sum_cons] at ih ⊢; omega

theorem len_eq (b : Buf) : Rt.len b = b.bytes.length := by rw [bytes_length]; rfl

/-- `put` appends the n big-endian bytes of v, and never overflows. -/
theorem put_spec (b : Buf) (hb : Inv b) (v n : Nat) (hn : n ≤ 16) (hv : v < 256 ^ n) :
    Inv (Rt.put b v n) ∧ (Rt.put b v n).bytes = b.bytes ++ bytesBE n v := by
  obtain ⟨hc, hl, ha⟩ := hb
  unfold Rt.put
  by_cases n0 : n = 0
  · subst n0; simp [CreateProof.bytesBE]; exact ⟨hc, hl, ha⟩
  rw [if_neg n0]
  by_cases a0 : b.accLen = 0
  · rw [if_pos a0]
    have acc0 : b.acc = 0 := by rw [a0] at ha; simpa using ha
    by_cases n16 : n = 16
    · subst n16
      rw [if_pos rfl]
      refine ⟨⟨?_, hl, ha⟩, ?_⟩
      · intro c hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hc c hm
        · rw [hm, two128]; exact hv
      · simp [Buf.bytes, a0, CreateProof.bytesBE]
    · rw [if_neg n16]
      refine ⟨⟨hc, by simp; omega, by simpa using hv⟩, ?_⟩
      simp [Buf.bytes, a0, CreateProof.bytesBE]
  rw [if_neg a0]
  by_cases t16 : b.accLen + n < 16
  · rw [if_pos t16]
    rw [pow2_8 n (by omega)]
    refine ⟨⟨hc, by simp; omega, ?_⟩, ?_⟩
    · simp only
      have : b.acc * 256 ^ n + v < (b.acc + 1) * 256 ^ n := by rw [Nat.succ_mul]; omega
      calc b.acc * 256 ^ n + v < (b.acc + 1) * 256 ^ n := this
        _ ≤ 256 ^ b.accLen * 256 ^ n := Nat.mul_le_mul_right _ ha
        _ = 256 ^ (b.accLen + n) := by rw [Nat.pow_add]
    · simp only [Buf.bytes, List.append_assoc]
      rw [bytesBE_cat _ _ _ _ hv]
  · rw [if_neg t16]
    simp only
    have hk : b.accLen + n - 16 < 16 := by omega
    rw [pow2_8 _ hk, pow2_8 _ (by omega)]
    generalize hk' : b.accLen + n - 16 = k at *
    have nsplit : n = (16 - b.accLen) + k := by omega
    have hpk : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have vq : v / 256 ^ k < 256 ^ (16 - b.accLen) := by
      apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, Nat.add_comm, ← nsplit]; exact hv
    refine ⟨⟨?_, hk, Nat.mod_lt _ hpk⟩, ?_⟩
    · intro c hm; simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hc c hm
      · rw [hm, two128]
        have : b.acc * 256 ^ (16 - b.accLen) + v / 256 ^ k < (b.acc + 1) * 256 ^ (16 - b.accLen) := by
          rw [Nat.succ_mul]; omega
        calc _ < (b.acc + 1) * 256 ^ (16 - b.accLen) := this
          _ ≤ 256 ^ b.accLen * 256 ^ (16 - b.accLen) := Nat.mul_le_mul_right _ ha
          _ = 256 ^ 16 := by rw [← Nat.pow_add]; congr 1; omega
    · simp only [Buf.bytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      congr 1
      have c := bytesBE_cat b.accLen (16 - b.accLen) b.acc (v / 256 ^ k) vq
      rw [show b.accLen + (16 - b.accLen) = 16 by omega] at c
      rw [c, nsplit, bytesBE_split, ← bytesBE_mod k v (256 ^ k) (Nat.dvd_refl _)]
      simp

theorem pow_lt_two128 (n : Nat) (h : n ≤ 16) : 256 ^ n ≤ 2 ^ 128 := by
  rw [two128]; exact Nat.pow_le_pow_right (by decide) h

/-- `put_u256` appends the 32-byte big-endian word. -/
theorem put_u256_spec (b : Buf) (hb : Inv b) (w : Nat) (hw : w < 2 ^ 256) :
    Inv (Rt.put_u256 b w) ∧ (Rt.put_u256 b w).bytes = b.bytes ++ bytesBE 32 w := by
  unfold Rt.put_u256
  have h1 : w / 2 ^ 128 < 256 ^ 16 := by
    rw [← two128]; apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hw
  have h2 : w % 2 ^ 128 < 256 ^ 16 := by rw [← two128]; exact Nat.mod_lt _ (by decide)
  obtain ⟨i1, e1⟩ := put_spec b hb _ 16 (by omega) h1
  obtain ⟨i2, e2⟩ := put_spec _ i1 _ 16 (by omega) h2
  refine ⟨i2, ?_⟩
  rw [e2, e1, List.append_assoc, show (32 : Nat) = 16 + 16 from rfl, bytesBE_split, two128]
  congr 2
  rw [← bytesBE_mod 16 w (256 ^ 16) (Nat.dvd_refl _)]

/-- `put_i128` appends v sign-extended to 256 bits (two's complement). -/
theorem put_i128_spec (b : Buf) (hb : Inv b) (v : Int) (lo : -(2 ^ 127) ≤ v) (hi : v < 2 ^ 127) :
    Inv (Rt.put_i128 b v) ∧ (Rt.put_i128 b v).bytes = b.bytes ++ bytesBE 32 (v % 2 ^ 256).toNat := by
  unfold Rt.put_i128
  split
  · rename_i neg
    have e : (2 ^ 128 - 1) * 2 ^ 128 + (v + 2 ^ 128).toNat = (v % 2 ^ 256).toNat := by omega
    rw [e]; exact put_u256_spec b hb _ (by omega)
  · rename_i pos
    have e : v.toNat = (v % 2 ^ 256).toNat := by omega
    rw [e]; exact put_u256_spec b hb _ (by omega)

/-- `put_bytes_n` appends the N bytes of v, then 32 - N zero bytes. -/
theorem put_bytes_n_spec (b : Buf) (hb : Inv b) (v n : Nat) (hn1 : 1 ≤ n) (hn : n < 32) (hv : v < 256 ^ n) :
    Inv (Rt.put_bytes_n b v n) ∧
      (Rt.put_bytes_n b v n).bytes = b.bytes ++ bytesBE n v ++ List.replicate (32 - n) 0 := by
  have word : (Rt.put_bytes_n b v n) = Rt.put_u256 b (v * 256 ^ (32 - n)) := by
    unfold Rt.put_bytes_n
    simp only
    congr 1
    split
    · rename_i big
      have e8 : 8 * (32 - n) - 128 = 8 * (16 - n) := by omega
      rw [e8, pow2_8 _ (by omega)]
      have hv' : v < 2 ^ 128 := by
        calc v < 256 ^ n := hv
          _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 128 := by decide
      rw [Nat.mod_eq_of_lt hv']
      rw [two128, Nat.mul_assoc, ← Nat.pow_add, show 16 - n + 16 = 32 - n by omega]
    · rename_i small
      rw [MemoryProof.pow2_128_eq _ (by omega), Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl]
      apply Nat.mod_eq_of_lt
      calc v * 256 ^ (32 - n) < 256 ^ n * 256 ^ (32 - n) := Nat.mul_lt_mul_of_pos_right hv (p256 _)
        _ = 2 ^ 256 := by rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
  rw [word]
  have hw : v * 256 ^ (32 - n) < 2 ^ 256 := by
    calc v * 256 ^ (32 - n) < 256 ^ n * 256 ^ (32 - n) := Nat.mul_lt_mul_of_pos_right hv (p256 _)
      _ = 2 ^ 256 := by rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
  obtain ⟨i, e⟩ := put_u256_spec b hb _ hw
  refine ⟨i, ?_⟩
  have c := bytesBE_cat n (32 - n) v 0 (p256 _)
  rw [Nat.add_zero, show n + (32 - n) = 32 by omega, bytesBE_zero] at c
  rw [e, c, List.append_assoc]

/-! ### Byte lists and their big-endian values -/

def Bytes8 (l : List Nat) : Prop := ∀ x ∈ l, x < 256

theorem beVal_append (l m : List Nat) : beVal (l ++ m) = beVal l * 256 ^ m.length + beVal m := by
  induction l with
  | nil => simp [beVal]
  | cons a t ih =>
    simp only [List.cons_append, beVal, List.length_append, ih, Nat.pow_add]
    grind

theorem beVal_lt (l : List Nat) (h : Bytes8 l) : beVal l < 256 ^ l.length := by
  induction l with
  | nil => simp [beVal]
  | cons a t ih =>
    simp only [beVal, List.length_cons, Nat.pow_succ]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    calc a * 256 ^ t.length + beVal t < a * 256 ^ t.length + 256 ^ t.length := by omega
      _ = (a + 1) * 256 ^ t.length := by rw [Nat.succ_mul]
      _ ≤ 256 * 256 ^ t.length := Nat.mul_le_mul_right _ ha
      _ = 256 ^ t.length * 256 := Nat.mul_comm _ _

/-- A byte list is the big-endian bytes of its value. -/
theorem bytesBE_beVal (l : List Nat) (h : Bytes8 l) : bytesBE l.length (beVal l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have ht : Bytes8 t := fun x hx => h x (by simp [hx])
    simp only [beVal, List.length_cons]
    rw [Nat.add_comm, bytesBE_cat 1 _ _ _ (beVal_lt t ht), ih ht]
    simp [CreateProof.bytesBE, Nat.mod_eq_of_lt ha]

theorem beVal_replicate (n : Nat) : beVal (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, beVal, ih]

theorem bytesBE_bytes8 (k s : Nat) : Bytes8 (bytesBE k s) := bytesBE_lt k s

theorem bytes_bytes8 (b : Buf) : Bytes8 b.bytes := by
  intro x hx
  simp only [Buf.bytes, List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨c, _, hc⟩ | hx
  · exact bytesBE_lt _ _ x hc
  · exact bytesBE_lt _ _ x hx

/-! ### append, pad, put_bytes31, put_byte_array -/

theorem putChunks_spec (cs : List Nat) (hcs : ∀ c ∈ cs, c < 2 ^ 128) (b : Buf) (hb : Inv b) :
    Inv (cs.foldl (fun b c => Rt.put b c 16) b) ∧
      (cs.foldl (fun b c => Rt.put b c 16) b).bytes = b.bytes ++ cs.flatMap (bytesBE 16) := by
  induction cs generalizing b with
  | nil => simp [hb]
  | cons c cs ih =>
    have hc := hcs c (by simp)
    obtain ⟨i1, e1⟩ := put_spec b hb c 16 (by omega) (by rw [← two128]; exact hc)
    obtain ⟨i2, e2⟩ := ih (fun x hx => hcs x (by simp [hx])) _ i1
    refine ⟨i2, ?_⟩
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [e2, e1, List.append_assoc]

/-- `append(ref b, src)` appends the bytes of src. -/
theorem append_spec (b src : Buf) (hb : Inv b) (hs : Inv src) :
    Inv (Rt.append b src) ∧ (Rt.append b src).bytes = b.bytes ++ src.bytes := by
  obtain ⟨hc, hl, ha⟩ := hs
  obtain ⟨i1, e1⟩ := putChunks_spec src.chunks hc b hb
  obtain ⟨i2, e2⟩ := put_spec _ i1 src.acc src.accLen (by omega) ha
  refine ⟨i2, ?_⟩
  unfold Rt.append
  rw [e2, e1, List.append_assoc]
  rfl

theorem zeros_spec (k : Nat) (b : Buf) (hb : Inv b) :
    Inv (Rt.zeros b k) ∧ (Rt.zeros b k).bytes = b.bytes ++ List.replicate k 0 := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    rw [Rt.zeros]
    split
    · rename_i h; subst h; simp [hb]
    · rename_i h
      dsimp only
      have hn : (if k > 16 then 16 else k) ≤ 16 := by split <;> omega
      obtain ⟨i1, e1⟩ := put_spec b hb 0 _ hn (p256 _)
      obtain ⟨i2, e2⟩ := ih (k - (if k > 16 then 16 else k)) (by split <;> omega) _ i1
      refine ⟨i2, ?_⟩
      rw [e2, e1, bytesBE_zero, List.append_assoc, List.replicate_append_replicate]
      congr 2
      split <;> omega

/-- `pad(ref b, base)` appends zeros until the bytes after `base` are a multiple of 32. -/
theorem pad_spec (b : Buf) (hb : Inv b) (base : Nat) :
    Inv (Rt.pad b base) ∧
      (Rt.pad b base).bytes = b.bytes ++ List.replicate ((32 - (b.bytes.length - base) % 32) % 32) 0 := by
  unfold Rt.pad
  rw [len_eq]
  exact zeros_spec _ b hb

/-- `put_bytes31` appends the n big-endian bytes of w (n <= 31). -/
theorem put_bytes31_spec (b : Buf) (hb : Inv b) (w n : Nat) (hn : n ≤ 31) (hw : w < 256 ^ n) :
    Inv (Rt.put_bytes31 b w n) ∧ (Rt.put_bytes31 b w n).bytes = b.bytes ++ bytesBE n w := by
  unfold Rt.put_bytes31
  split
  · rename_i big
    have h1 : w / 2 ^ 128 < 256 ^ (n - 16) := by
      apply Nat.div_lt_of_lt_mul
      rw [two128, ← Nat.pow_add, show 16 + (n - 16) = n by omega]; exact hw
    obtain ⟨i1, e1⟩ := put_spec b hb _ (n - 16) (by omega) h1
    obtain ⟨i2, e2⟩ := put_spec _ i1 (w % 2 ^ 128) 16 (by omega) (by rw [← two128]; exact Nat.mod_lt _ (by decide))
    refine ⟨i2, ?_⟩
    rw [e2, e1, List.append_assoc]
    congr 1
    have c := bytesBE_split (n - 16) 16 w
    rw [show n - 16 + 16 = n by omega] at c
    rw [c, two128, bytesBE_mod 16 w (256 ^ 16) (Nat.dvd_refl _)]
  · rename_i small
    have hw' : w < 2 ^ 128 := by
      calc w < 256 ^ n := hw
        _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 128 := by decide
    rw [Nat.mod_eq_of_lt hw']
    exact put_spec b hb w n (by omega) hw

theorem bytes8_take (l : List Nat) (h : Bytes8 l) (n : Nat) : Bytes8 (l.take n) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem bytes8_drop (l : List Nat) (h : Bytes8 l) (n : Nat) : Bytes8 (l.drop n) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem baWords_spec : ∀ (n : Nat) (bs : List Nat), bs.length = n → Bytes8 bs →
    (baWords bs).length = bs.length / 31 ∧
    (baWords bs).flatMap (bytesBE 31) = bs.take (31 * (bs.length / 31)) ∧
    ∀ w ∈ baWords bs, w < 256 ^ 31 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hl h
    rw [baWords]
    split
    · rename_i lt
      simp [show bs.length / 31 = 0 by omega]
    · rename_i ge
      obtain ⟨a, b, c⟩ := ih (bs.drop 31).length (by simp; omega) (bs.drop 31) rfl (bytes8_drop bs h 31)
      have t31 : (bs.take 31).length = 31 := by simp; omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, a, List.length_drop]; omega
      · simp only [List.flatMap_cons, b]
        have e := bytesBE_beVal (bs.take 31) (bytes8_take bs h 31)
        rw [t31] at e
        rw [e, List.length_drop, ← List.take_add]
        congr 1; omega
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with hw | hw
        · have := beVal_lt _ (bytes8_take bs h 31)
          rw [t31] at this; rw [hw]; exact this
        · exact c w hw

/-- `put_byte_array` appends the length word, the bytes, and zeros to a multiple of 32. -/
theorem put_byte_array_spec (b : Buf) (hb : Inv b) (bs : List Nat) (h : Bytes8 bs) (hl : bs.length < 2 ^ 256) :
    Inv (Rt.put_byte_array b bs) ∧
      (Rt.put_byte_array b bs).bytes =
        b.bytes ++ bytesBE 32 bs.length ++ bs ++ List.replicate ((32 - bs.length % 32) % 32) 0 := by
  obtain ⟨wl, wf, wb⟩ := baWords_spec _ bs rfl h
  obtain ⟨i1, e1⟩ := put_u256_spec b hb _ hl
  have words : ∀ ws : List Nat, (∀ w ∈ ws, w < 256 ^ 31) → ∀ c : Buf, Inv c →
      Inv (Rt.putWords c ws) ∧ (Rt.putWords c ws).bytes = c.bytes ++ ws.flatMap (bytesBE 31) := by
    intro ws
    induction ws with
    | nil => intro _ c hc; simp [Rt.putWords, hc]
    | cons w ws ih =>
      intro hw c hc
      obtain ⟨j1, f1⟩ := put_bytes31_spec c hc w 31 (by omega) (hw w (by simp))
      obtain ⟨j2, f2⟩ := ih (fun x hx => hw x (by simp [hx])) _ j1
      exact ⟨j2, by simp only [Rt.putWords, List.flatMap_cons]; rw [f2, f1, List.append_assoc]⟩
  unfold Rt.put_byte_array
  simp only
  have s0 : (baSer bs).getD 0 0 = bs.length / 31 := by simp [baSer]
  have s1 : ((baSer bs).drop 1).take (bs.length / 31) = baWords bs := by
    simp [baSer, wl]
  have s2 : (baSer bs).getD (bs.length / 31 + 1) 0 = beVal (baPending bs) := by
    simp [baSer, List.getD_eq_getElem?_getD, List.getElem?_append_right, wl]
  have s3 : (baSer bs).getD (bs.length / 31 + 2) 0 = (baPending bs).length := by
    simp [baSer, List.getD_eq_getElem?_getD, List.getElem?_append_right, wl]
  rw [s0, s1, s2, s3]
  obtain ⟨i2, e2⟩ := words _ wb _ i1
  have pl : (baPending bs).length = bs.length % 31 := by simp [baPending]; omega
  have pb : Bytes8 (baPending bs) := bytes8_drop bs h _
  obtain ⟨i3, e3⟩ := put_bytes31_spec _ i2 _ _ (by omega) (beVal_lt _ pb)
  obtain ⟨i4, e4⟩ := pad_spec _ i3 (Rt.len (Rt.put_u256 b bs.length))
  refine ⟨i4, ?_⟩
  rw [e4, e3, e2, wf, bytesBE_beVal _ pb, len_eq, e1]
  have whole : bs.take (31 * (bs.length / 31)) ++ baPending bs = bs := List.take_append_drop _ _
  simp only [List.append_assoc, List.length_append]
  rw [← List.append_assoc (List.take _ bs), whole]
  congr 4
  simp only [bytesBE_length, List.length_take, pl]
  omega

/-! ### finish and the wire format -/

theorem chunksOf_nil : chunksOf [] = [] := by rw [chunksOf]; simp

theorem chunksOf_chunk (c : Nat) (rest : List Nat) :
    chunksOf (bytesBE 16 c ++ rest) = c % 256 ^ 16 :: chunksOf rest := by
  rw [chunksOf]
  have ne : bytesBE 16 c ++ rest ≠ [] := by simp [CreateProof.bytesBE]
  rw [dif_neg ne]
  have t : (bytesBE 16 c ++ rest).take 16 = bytesBE 16 c := by
    rw [List.take_append_of_le_length (by simp [bytesBE_length])]
    exact List.take_of_length_le (by simp [bytesBE_length])
  have d : (bytesBE 16 c ++ rest).drop 16 = rest := by
    rw [List.drop_append_of_le_length (by simp [bytesBE_length])]
    simp [bytesBE_length]
  rw [t, d, bytesBE_length]
  simp [bytesBE_val]

theorem chunksOf_last (al acc : Nat) (hl : al < 16) :
    chunksOf (bytesBE al acc) = if al ≠ 0 then [acc % 256 ^ al * 256 ^ (16 - al)] else [] := by
  split
  · rename_i h
    rw [chunksOf]
    have ne : bytesBE al acc ≠ [] := by
      intro e; have := congrArg List.length e; simp [bytesBE_length] at this; omega
    rw [dif_neg ne, List.take_of_length_le (by simp [bytesBE_length]; omega),
      List.drop_of_length_le (by simp [bytesBE_length]; omega), chunksOf_nil,
      beVal_append, beVal_replicate, bytesBE_val, bytesBE_length]
    simp
  · rename_i h
    have : al = 0 := by omega
    subst this
    exact chunksOf_nil

theorem chunksOf_flat (cs : List Nat) (hc : ∀ c ∈ cs, c < 2 ^ 128) (tail : List Nat) :
    chunksOf (cs.flatMap (bytesBE 16) ++ tail) = cs ++ chunksOf tail := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
    rw [chunksOf_chunk, ih (fun x hx => hc x (by simp [hx])), Nat.mod_eq_of_lt (by rw [← two128]; exact hc c (by simp))]

/-- `finish` writes `[len, chunks...]` of the buffer's bytes. -/
theorem finish_eq (b : Buf) (hb : Inv b) : Rt.finish b = wire b.bytes := by
  obtain ⟨hc, hl, ha⟩ := hb
  unfold Rt.finish wire
  rw [bytes_length]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  unfold Buf.bytes
  rw [chunksOf_flat _ hc, chunksOf_last _ _ hl, Nat.mod_eq_of_lt ha]
  congr 1
  split
  · rename_i h; rw [pow2_8 _ (by omega)]
  · rfl

/-- Digit p of a big-endian byte list's value is its byte p. -/
theorem beVal_digit (L : List Nat) (h : Bytes8 L) (p : Nat) (hp : p < L.length) :
    beVal L / 256 ^ (L.length - 1 - p) % 256 = L.getD p 0 := by
  induction L generalizing p with
  | nil => simp at hp
  | cons x t ih =>
    have hx := h x (by simp)
    have ht : Bytes8 t := fun y hy => h y (by simp [hy])
    have bt := beVal_lt t ht
    simp only [beVal, List.length_cons] at hp ⊢
    cases p with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero]
      rw [Nat.mul_comm, Nat.mul_add_div (p256 _), Nat.div_eq_of_lt bt, Nat.add_zero, Nat.mod_eq_of_lt hx]
    | succ q =>
      simp only [List.getD_cons_succ]
      rw [← ih ht q (by omega)]
      have e : t.length + 1 - 1 - (q + 1) = t.length - 1 - q := by omega
      rw [e]
      have sp : 256 ^ t.length = 256 ^ (t.length - 1 - q) * (256 * 256 ^ q) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [sp, show x * (256 ^ (t.length - 1 - q) * (256 * 256 ^ q)) =
        256 ^ (t.length - 1 - q) * (256 * (x * 256 ^ q)) by grind, Nat.mul_add_div (p256 _)]
      generalize x * 256 ^ q = K
      generalize beVal t / 256 ^ (t.length - 1 - q) = R
      omega

/-- Reading the wire chunks as memory chunks (`byteOf`, Memory.lean) gives
back the bytes, and zero past their end. -/
theorem chunks_byteOf : ∀ (n : Nat) (bs : List Nat), bs.length = n → Bytes8 bs → ∀ a,
    MemoryProof.byteOf (fun k => (chunksOf bs).getD k 0) a = bs.getD a 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hl h a
    unfold MemoryProof.byteOf
    by_cases e : bs = []
    · subst e; simp [chunksOf_nil]
    rw [chunksOf, dif_neg e]
    have hn : bs.length ≠ 0 := by simpa using e
    dsimp only
    by_cases small : a < 16
    · rw [show a / 16 = 0 by omega, List.getD_cons_zero, show a % 16 = a by omega]
      generalize hL : bs.take 16 ++ List.replicate (16 - (bs.take 16).length) 0 = L
      have L16 : L.length = 16 := by subst hL; simp; omega
      have L8 : Bytes8 L := by
        subst hL; intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with hx | hx
        · exact bytes8_take bs h 16 x hx
        · omega
      have d := beVal_digit L L8 a (by omega)
      rw [L16] at d
      rw [show 15 - a = 16 - 1 - a by omega, d, ← hL]
      simp only [List.getD_eq_getElem?_getD]
      by_cases ab : a < bs.length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt small]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate,
          List.getElem?_eq_none (show bs.length ≤ a by omega)]
        split <;> rfl
    · have q : a / 16 = (a - 16) / 16 + 1 := by omega
      have r : a % 16 = (a - 16) % 16 := by omega
      rw [q, r, List.getD_cons_succ]
      have := ih (bs.drop 16).length (by simp; omega) (bs.drop 16) rfl (bytes8_drop bs h 16) (a - 16)
      unfold MemoryProof.byteOf at this
      rw [this]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2; omega

end Hyperdrive.AbiProof
