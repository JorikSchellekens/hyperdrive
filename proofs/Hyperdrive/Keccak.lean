import Hyperdrive.Memory

/-
Keccak input layout (runtime/rt/ctx.cairo, `keccak256` and `keccak_input`).

The Keccak permutation itself is Starknet's `keccak` syscall (trusted, like
the Cairo VM). What hyperdrive adds is the packing of EVM memory into the
syscall's input: full little-endian u64 words, then a last partial word with
its byte count. `keccak256` reads memory[off .. off + len) into a `Bytes`
value (`memory::read`, Memory.lean's `read_eq`) and packs each big-endian
16-byte chunk by byte-reversing it (corelib's `u128_byte_reverse`, the
function R below, trusted with the spec `rev_digit`). This file proves the
packing hands the syscall exactly the bytes memory[off .. off + len), in order.
-/

namespace Hyperdrive.KeccakProof

open Hyperdrive.MemoryProof

/-- Byte i (from the bottom) of x. -/
def dig (x i : Nat) : Nat := x / 256 ^ i % 256

/-- What `cairo_keccak(words, last, rem)` hashes: byte k of the input is byte
k % 8 of word k / 8, and the bytes after the full words come from `last`. -/
def keccakInput (words : Nat → Nat) (full last : Nat) (k : Nat) : Nat :=
  if k < 8 * full then words (k / 8) / 256 ^ (k % 8) % 256
  else last / 256 ^ (k - 8 * full) % 256

namespace Rt

/-- The chunk loop of `keccak_input`, over the span of the first `full`
chunks: each chunk, reversed, gives two words (its low 64 bits, then its
high 64 bits). -/
def kLoopL (R : Nat → Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc => kLoopL R cs (acc ++ [R c % 2 ^ 64, R c / 2 ^ 64])

/-- The same loop by index: chunk k gives words 2k and 2k + 1. -/
def kLoop (R sc : Nat → Nat) (full : Nat) (k : Nat) (acc : List Nat) : List Nat :=
  if k < full then kLoop R sc full (k + 1) (acc ++ [R (sc k) % 2 ^ 64, R (sc k) / 2 ^ 64]) else acc
termination_by full - k

/-- `keccak_input(b)` for a `Bytes` value with chunks sc and length len:
(words, last, rem). -/
def keccakIn (R sc : Nat → Nat) (len : Nat) : List Nat × Nat × Nat :=
  let words := kLoopL R ((List.range' 0 (len / 16)).map sc) []
  let n := len % 16
  if n = 0 then (words, 0, 0) else
  let r := R (sc (len / 16))
  if n < 8 then (words, r % MemoryProof.Rt.pow2_128 (8 * n), n) else
  (words ++ [r % 2 ^ 64], r / 2 ^ 64 % MemoryProof.Rt.pow2_128 (8 * (n - 8)), n - 8)

end Rt

/-- Iterating the span of chunks [k, full) is the index loop from k. -/
theorem kLoopL_eq (R sc : Nat → Nat) (full : Nat) :
    ∀ n k acc, n = full - k → Rt.kLoopL R ((List.range' k n).map sc) acc = Rt.kLoop R sc full k acc := by
  intro n
  induction n with
  | zero =>
    intro k acc h
    rw [Rt.kLoop, if_neg (by omega)]
    rfl
  | succ n ih =>
    intro k acc h
    rw [List.range'_succ, List.map_cons, Rt.kLoopL, ih (k + 1) _ (by omega), Rt.kLoop.eq_1 R sc full k, if_pos (by omega)]

theorem kLoopL_index (R sc : Nat → Nat) (full : Nat) :
    Rt.kLoopL R ((List.range' 0 full).map sc) [] = Rt.kLoop R sc full 0 [] :=
  kLoopL_eq R sc full full 0 [] (by omega)

/-- Word w of the packing: the low or high half of reversed chunk w / 2. -/
def wordOf (R sc : Nat → Nat) (w : Nat) : Nat :=
  if w % 2 = 0 then R (sc (w / 2)) % 2 ^ 64 else R (sc (w / 2)) / 2 ^ 64

theorem kLoop_spec (R sc : Nat → Nat) (full k : Nat) (acc : List Nat) (hk : k ≤ full)
    (hlen : acc.length = 2 * k) (hacc : ∀ w, w < acc.length → acc.getD w 0 = wordOf R sc w) :
    (Rt.kLoop R sc full k acc).length = 2 * full ∧
      ∀ w, w < 2 * full → (Rt.kLoop R sc full k acc).getD w 0 = wordOf R sc w := by
  rw [Rt.kLoop]
  split
  · rename_i hl
    apply kLoop_spec R sc full (k + 1) _ (by omega)
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega
    · intro w hw
      simp only [List.length_append, List.length_cons, List.length_nil] at hw
      by_cases e : w < acc.length
      · rw [getD_app_left _ _ _ e]; exact hacc w e
      · rw [getD_app_right _ _ _ (by omega)]
        unfold wordOf
        by_cases e0 : w = 2 * k
        · have h1 : w - acc.length = 0 := by omega
          have h2 : w % 2 = 0 := by omega
          have h3 : w / 2 = k := by omega
          simp only [h1, h2, h3, List.getD_cons_zero, ↓reduceIte]
        · have h1 : w - acc.length = 1 := by omega
          have h2 : ¬ (w % 2 = 0) := by omega
          have h3 : w / 2 = k := by omega
          simp only [h1, h2, h3, List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte]
  · have e : k = full := by omega
    subst e
    exact ⟨hlen, fun w hw => hacc w (by omega)⟩
termination_by full - k

/-- A digit below 8 bytes survives `% 2^64`; above, it is a digit of `/ 2^64`. -/
theorem two64 : (2 : Nat) ^ 64 = 256 ^ 8 := by decide

theorem dig_lo (x i : Nat) (h : i < 8) : dig (x % 2 ^ 64) i = dig x i := by
  unfold dig; rw [two64, keep _ _ _ h]

theorem dig_hi (x i : Nat) : dig (x / 2 ^ 64) i = dig x (8 + i) := by
  unfold dig; rw [two64, div_pow_div]

theorem dig_mod (x n i : Nat) (h : i < n) : dig (x % 256 ^ n) i = dig x i := by
  unfold dig; rw [keep _ _ _ h]

/-- Byte k of a `Bytes` value, as a digit of its chunk from the bottom. -/
theorem sbyte_dig (sc : Nat → Nat) (k : Nat) : MemoryProof.Rt.sbyte sc k = dig (sc (k / 16)) (15 - k % 16) := rfl

/-- `keccak_input` packs exactly the bytes of b: the syscall gets len / 8
full words, len % 8 trailing bytes, and byte k of its input is byte k of b. -/
theorem keccakIn_eq (R sc : Nat → Nat)
    (rev_digit : ∀ x, x < 2 ^ 128 → ∀ i, i < 16 → dig (R x) i = dig x (15 - i))
    (hsc : Chunked sc) (len : Nat) :
    (Rt.keccakIn R sc len).1.length = len / 8 ∧ (Rt.keccakIn R sc len).2.2 = len % 8 ∧
      ∀ k, k < len → keccakInput (fun i => (Rt.keccakIn R sc len).1.getD i 0) (len / 8)
        (Rt.keccakIn R sc len).2.1 k = MemoryProof.Rt.sbyte sc k := by
  obtain ⟨hl, hw⟩ := kLoop_spec R sc (len / 16) 0 [] (Nat.zero_le _) rfl (fun w h => by simp at h)
  -- every byte of a reversed chunk, from either half
  have half : ∀ w i, i < 8 → wordOf R sc w / 256 ^ i % 256 = MemoryProof.Rt.sbyte sc (16 * (w / 2) + 8 * (w % 2) + i) := by
    intro w i hi
    rw [sbyte_dig]
    have q : (16 * (w / 2) + 8 * (w % 2) + i) / 16 = w / 2 := by omega
    have m : (16 * (w / 2) + 8 * (w % 2) + i) % 16 = 8 * (w % 2) + i := by omega
    rw [q, m, ← rev_digit _ (hsc _) _ (by omega)]
    show dig (wordOf R sc w) i = _
    unfold wordOf
    split
    · rename_i e; rw [dig_lo _ _ hi, e, Nat.mul_zero, Nat.zero_add]
    · rename_i e; rw [dig_hi]; congr 1; omega
  unfold Rt.keccakIn
  dsimp only
  rw [kLoopL_index]
  split
  · rename_i n0
    refine ⟨by rw [hl]; omega, by simp; omega, ?_⟩
    intro k hk
    unfold keccakInput
    dsimp only
    rw [if_pos (by omega), hw _ (by omega), half _ _ (Nat.mod_lt _ (by decide))]
    congr 1; omega
  · rename_i n0
    split
    · rename_i n8
      refine ⟨by rw [hl]; omega, by simp; omega, ?_⟩
      intro k hk
      unfold keccakInput
      dsimp only
      split
      · rw [hw _ (by omega), half _ _ (Nat.mod_lt _ (by decide))]
        congr 1; omega
      · rw [pow2_128_eq _ (by omega), Nat.pow_mul]
        simp only [show (2 : Nat) ^ 8 = 256 from rfl]
        show dig _ _ = _
        rw [dig_mod _ _ _ (by omega), rev_digit _ (hsc _) _ (by omega), sbyte_dig]
        have q : k / 16 = len / 16 := by omega
        rw [q]; congr 1; omega
    · rename_i n8
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil, hl]; omega, by simp; omega, ?_⟩
      intro k hk
      unfold keccakInput
      dsimp only
      split
      · rename_i kin
        by_cases e : k / 8 < 2 * (len / 16)
        · rw [getD_app_left _ _ _ (by omega), hw _ e, half _ _ (Nat.mod_lt _ (by decide))]
          congr 1; omega
        · rw [getD_app_right _ _ _ (by omega)]
          rw [hl, show k / 8 - 2 * (len / 16) = 0 by omega, List.getD_cons_zero]
          show dig (R (sc (len / 16)) % 2 ^ 64) (k % 8) = _
          rw [dig_lo _ _ (Nat.mod_lt _ (by decide)), rev_digit _ (hsc _) _ (by omega), sbyte_dig]
          have q : k / 16 = len / 16 := by omega
          rw [q]; congr 1; omega
      · rename_i kout
        rw [pow2_128_eq _ (by omega), Nat.pow_mul]
        simp only [show (2 : Nat) ^ 8 = 256 from rfl]
        show dig _ _ = _
        rw [dig_mod _ _ _ (by omega), dig_hi, rev_digit _ (hsc _) _ (by omega), sbyte_dig]
        have q : k / 16 = len / 16 := by omega
        rw [q]; congr 1; omega

/-- Runtime `keccak256(p, n)` hands the syscall exactly memory[off .. off + len):
len / 8 full words, len % 8 trailing bytes, byte k of the input = memory byte off + k. -/
theorem keccak_input_eq (R : Nat → Nat)
    (rev_digit : ∀ x, x < 2 ^ 128 → ∀ i, i < 16 → dig (R x) i = dig x (15 - i))
    (c : Nat → Nat) (hc : Chunked c) (off len : Nat) :
    let r := Rt.keccakIn R (fun j => (MemoryProof.Rt.read c off len).getD j 0) len
    r.1.length = len / 8 ∧ r.2.2 = len % 8 ∧
      ∀ k, k < len → keccakInput (fun i => r.1.getD i 0) (len / 8) r.2.1 k = byteOf c (off + k) := by
  obtain ⟨hb, _, hch⟩ := read_eq c hc off len
  obtain ⟨h1, h2, h3⟩ := keccakIn_eq R _ rev_digit hch len
  exact ⟨h1, h2, fun k hk => by rw [h3 k hk, hb k hk]⟩

/-- Every packed word fits the syscall's u64 input, and `last` has at most `rem` bytes. -/
theorem input_u64 (R sc : Nat → Nat) (hR : ∀ x, x < 2 ^ 128 → R x < 2 ^ 128) (hsc : Chunked sc) (len : Nat) :
    (∀ w, w ∈ (Rt.keccakIn R sc len).1 → w < 2 ^ 64) ∧
      (Rt.keccakIn R sc len).2.1 < 256 ^ (Rt.keccakIn R sc len).2.2 := by
  have wlt : ∀ w, wordOf R sc w < 2 ^ 64 := by
    intro w; unfold wordOf; split
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.div_lt_of_lt_mul (by have := hR _ (hsc (w / 2)); omega)
  obtain ⟨hl, hw⟩ := kLoop_spec R sc (len / 16) 0 [] (Nat.zero_le _) rfl (fun w h => by simp at h)
  have kw : ∀ w, w ∈ Rt.kLoop R sc (len / 16) 0 [] → w < 2 ^ 64 := by
    intro w hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    have := hw i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    simp only [Option.getD_some] at this
    rw [← e, this]; exact wlt i
  unfold Rt.keccakIn
  dsimp only
  rw [kLoopL_index]
  split
  · exact ⟨kw, by simp⟩
  · split
    · refine ⟨kw, ?_⟩
      rw [pow2_128_eq _ (by omega), Nat.pow_mul]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · refine ⟨?_, ?_⟩
      · intro w hm
        rcases List.mem_append.mp hm with h | h
        · exact kw w h
        · simp only [List.mem_singleton] at h; rw [h]; exact Nat.mod_lt _ (by decide)
      · rw [pow2_128_eq _ (by omega), Nat.pow_mul]
        exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem digit_low (x y i n : Nat) (hi : i < n) :
    (x + y * 256 ^ n) / 256 ^ i % 256 = x / 256 ^ i % 256 := by
  have e : 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.mul_assoc, Nat.mul_comm y, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  generalize 256 ^ (n - i - 1) = K
  have : y * (256 * K) = 256 * (K * y) := by grind
  rw [this]
  omega


theorem split_low (A C i : Nat) (hi : i < 16) :
    dig (A * 256 ^ 16 + C) i = dig C i := by
  unfold dig; rw [Nat.add_comm]; exact digit_low C A i 16 hi

theorem split_high (A C i : Nat) (hC : C < 256 ^ 16) (hi : 16 ≤ i) :
    dig (A * 256 ^ 16 + C) i = dig A (i - 16) := by
  unfold dig
  have e : 256 ^ i = 256 ^ 16 * 256 ^ (i - 16) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hC, Nat.zero_add]

/-- `keccak256` returns u256 { high: rev(h.low), low: rev(h.high) } where rev
is corelib's `u128_byte_reverse` (spec: byte i of rev x is byte 15 - i of x).
That is the EVM's big-endian reading of the digest bytes: byte i of the result
is byte 31 - i of the little-endian digest. -/
theorem digest_eq (R : Nat → Nat) (hR : ∀ x, R x < 256 ^ 16)
    (hRd : ∀ x i, i < 16 → dig (R x) i = dig x (15 - i))
    (hi lo : Nat) (hlo : lo < 256 ^ 16) (i : Nat) (h : i < 32) :
    dig (R lo * 256 ^ 16 + R hi) i = dig (hi * 256 ^ 16 + lo) (31 - i) := by
  by_cases l : i < 16
  · rw [split_low _ _ _ l, hRd _ _ l, split_high _ _ _ hlo (by omega)]
    congr 1; omega
  · rw [split_high _ _ _ (hR _) (by omega), hRd _ _ (by omega), split_low _ _ _ (by omega)]
    congr 1; omega

/-! The per-frame digest cache (rt::memory `cache_get`/`cache_put`, kept in
the memory dictionary at keys no memory chunk uses). `keccak256` looks up
the key `keccak_key` mod 2^200 (Poseidon of the input's length and chunks,
truncated: the function H below) and on a miss computes the digest (K)
and records it. The cache is
sound when every entry was recorded for some input with that key. Given H
injective on inputs (Poseidon collision resistance, A-STORAGE-HASH), a
lookup returns exactly the digest of the current input, and the cache
stays sound. -/

/-- Transcription of `keccak256`'s cache step: the result and the new cache. -/
def cacheStep (kc : Nat → Option Nat) (key d : Nat) : Nat × (Nat → Option Nat) :=
  match kc key with
  | some e => (e, kc)
  | none => (d, fun k => if k = key then some d else kc k)

def Sound {α : Type} (H K : α → Nat) (kc : Nat → Option Nat) : Prop :=
  ∀ k e, kc k = some e → ∃ y, H y = k ∧ K y = e

theorem cache_eq {α : Type} (H K : α → Nat) (hH : Function.Injective H)
    (kc : Nat → Option Nat) (hs : Sound H K kc) (x : α) :
    (cacheStep kc (H x) (K x)).1 = K x ∧ Sound H K (cacheStep kc (H x) (K x)).2 := by
  unfold cacheStep
  cases h : kc (H x) with
  | some e =>
    obtain ⟨y, hy, he⟩ := hs _ _ h
    have : y = x := hH hy
    subst this
    exact ⟨he.symm, hs⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro k e hk
    by_cases hk' : k = H x
    · simp [hk'] at hk; exact ⟨x, hk'.symm, hk⟩
    · simp [hk'] at hk; exact hs _ _ hk

theorem cache_empty {α : Type} (H K : α → Nat) : Sound H K (fun _ => none) := by
  intro k e h; cases h

end Hyperdrive.KeccakProof
