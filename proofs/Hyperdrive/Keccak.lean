/-
Keccak input layout (runtime/rt/ctx.cairo, `keccak256` and `le_word`).

The Keccak permutation itself is Starknet's `keccak` syscall (trusted, like
the Cairo VM). What hyperdrive adds is the packing of EVM memory into the
syscall's input: full little-endian u64 words, then a last partial word with
its byte count. This file proves the packing hands the syscall exactly the
bytes memory[off .. off + len), in order.

`B` is memory as a byte function (`memory::load_byte`, see Memory.lean).
-/

namespace Hyperdrive.KeccakProof

/-- Spec: n bytes from off as a little-endian number. -/
def leSpec (B : Nat → Nat) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => leSpec B off n + B (off + n) * 256 ^ n

/-- Runtime `le_word`: j counts down from n, acc = acc * 0x100 + byte(off + j). -/
def leLoop (B : Nat → Nat) (off : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc => leLoop B off j (acc * 256 + B (off + j))

def leWord (B : Nat → Nat) (off n : Nat) : Nat := leLoop B off n 0

theorem leLoop_eq (B : Nat → Nat) (off : Nat) :
    ∀ j acc, leLoop B off j acc = acc * 256 ^ j + leSpec B off j := by
  intro j
  induction j with
  | zero => intro acc; simp [leLoop, leSpec]
  | succ j ih =>
    intro acc
    rw [leLoop, ih, leSpec, Nat.pow_succ]
    grind

/-- `le_word` computes the little-endian value of its n bytes. -/
theorem leWord_eq (B : Nat → Nat) (off n : Nat) : leWord B off n = leSpec B off n := by
  rw [leWord, leLoop_eq]; simp

theorem leSpec_lt (B : Nat → Nat) (hB : ∀ a, B a < 256) (off : Nat) :
    ∀ n, leSpec B off n < 256 ^ n := by
  intro n
  induction n with
  | zero => simp [leSpec]
  | succ n ih =>
    rw [leSpec, Nat.pow_succ]
    have := hB (off + n)
    have : B (off + n) * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem digit_low (x y i n : Nat) (hi : i < n) :
    (x + y * 256 ^ n) / 256 ^ i % 256 = x / 256 ^ i % 256 := by
  have e : 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.mul_assoc, Nat.mul_comm y, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  generalize 256 ^ (n - i - 1) = K
  have : y * (256 * K) = 256 * (K * y) := by grind
  rw [this]
  omega

theorem digit_top (x y n : Nat) (hx : x < 256 ^ n) (hy : y < 256) :
    (x + y * 256 ^ n) / 256 ^ n % 256 = y := by
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx]
  omega

/-- Byte i (little-endian) of the packed word is memory byte off + i. -/
theorem leSpec_byte (B : Nat → Nat) (hB : ∀ a, B a < 256) (off : Nat) :
    ∀ n i, i < n → leSpec B off n / 256 ^ i % 256 = B (off + i) := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    rw [leSpec]
    by_cases e : i = n
    · subst e; exact digit_top _ _ _ (leSpec_lt B hB off i) (hB _)
    · rw [digit_low _ _ _ _ (by omega)]; exact ih i (by omega)

/-- What `cairo_keccak(words, last, rem)` hashes: byte k of the input is byte
k % 8 of word k / 8, and the bytes after the full words come from `last`. -/
def keccakInput (words : Nat → Nat) (full last : Nat) (k : Nat) : Nat :=
  if k < 8 * full then words (k / 8) / 256 ^ (k % 8) % 256
  else last / 256 ^ (k - 8 * full) % 256

/-- Runtime `keccak256(p, n)`'s packing: word i is `le_word(off + 8i, 8)`,
last is `le_word(off + 8 full, rem)` (0 when rem = 0), full = len / 8. -/
theorem keccak_input_eq (B : Nat → Nat) (hB : ∀ a, B a < 256) (off len k : Nat) (hk : k < len) :
    keccakInput (fun i => leWord B (off + 8 * i) 8) (len / 8)
      (if len % 8 = 0 then 0 else leWord B (off + 8 * (len / 8)) (len % 8)) k = B (off + k) := by
  unfold keccakInput
  split
  · rename_i h
    dsimp only
    rw [leWord_eq, leSpec_byte B hB _ 8 _ (Nat.mod_lt _ (by decide))]
    congr 1; omega
  · rename_i h
    have r0 : len % 8 ≠ 0 := by omega
    rw [if_neg r0, leWord_eq, leSpec_byte B hB _ _ _ (by omega)]
    congr 1; omega

/-- Every packed word fits the syscall's u64 input. -/
theorem leWord_u64 (B : Nat → Nat) (hB : ∀ a, B a < 256) (off n : Nat) (hn : n ≤ 8) :
    leWord B off n < 2 ^ 64 := by
  rw [leWord_eq]
  have := leSpec_lt B hB off n
  have : 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
  have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

/-! ## The digest: little-endian u256 to an EVM word -/

/-- Byte i (from the bottom) of x. -/
def dig (x i : Nat) : Nat := x / 256 ^ i % 256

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

end Hyperdrive.KeccakProof
