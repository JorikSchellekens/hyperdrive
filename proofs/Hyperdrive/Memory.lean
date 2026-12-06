/-!
# Runtime memory is the EVM's byte array

`runtime/rt/memory.cairo` keeps EVM memory as a dictionary of big-endian
16-byte chunks. The EVM's memory is a byte array. This file relates the two
(`byteOf`: byte `a` is digit `a % 16` of chunk `a / 16`) and proves that
`load` (mload) and `store` (mstore) read and write exactly the bytes the
EVM does, for aligned and unaligned offsets.

As in `Word.lean`, the Cairo functions are transcribed line by line (`Rt`);
`pow2_128` is proved equal to `2 ^ s` below.
-/

namespace Hyperdrive.MemoryProof

/-- Big-endian value of the `n` bytes of `f` starting at `a`. -/
def be (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => be f a n * 256 + f (a + n)

/-- The byte view of chunked memory. -/
def byteOf (c : Nat → Nat) (a : Nat) : Nat := c (a / 16) / 256 ^ (15 - a % 16) % 256

/-- Every chunk is a u128. -/
def Chunked (c : Nat → Nat) : Prop := ∀ k, c k < 2 ^ 128

/-! ## The EVM -/
namespace Spec

def mload (mem : Nat → Nat) (off : Nat) : Nat := be mem off 32

/-- Byte `a` after mstore(off, v): byte `a - off` of v, big-endian. -/
def mstore (mem : Nat → Nat) (off v : Nat) (a : Nat) : Nat :=
  if off ≤ a ∧ a < off + 32 then v / 256 ^ (31 - (a - off)) % 256 else mem a

end Spec

/-! ## The runtime, transcribed -/
namespace Rt

/-- `word::POW2`, the constant table: entry s is 2^s, written out as in the Cairo source. -/
def pow2Table : List Nat := [
  0x1, 0x2, 0x4, 0x8,
  0x10, 0x20, 0x40, 0x80,
  0x100, 0x200, 0x400, 0x800,
  0x1000, 0x2000, 0x4000, 0x8000,
  0x10000, 0x20000, 0x40000, 0x80000,
  0x100000, 0x200000, 0x400000, 0x800000,
  0x1000000, 0x2000000, 0x4000000, 0x8000000,
  0x10000000, 0x20000000, 0x40000000, 0x80000000,
  0x100000000, 0x200000000, 0x400000000, 0x800000000,
  0x1000000000, 0x2000000000, 0x4000000000, 0x8000000000,
  0x10000000000, 0x20000000000, 0x40000000000, 0x80000000000,
  0x100000000000, 0x200000000000, 0x400000000000, 0x800000000000,
  0x1000000000000, 0x2000000000000, 0x4000000000000, 0x8000000000000,
  0x10000000000000, 0x20000000000000, 0x40000000000000, 0x80000000000000,
  0x100000000000000, 0x200000000000000, 0x400000000000000, 0x800000000000000,
  0x1000000000000000, 0x2000000000000000, 0x4000000000000000, 0x8000000000000000,
  0x10000000000000000, 0x20000000000000000, 0x40000000000000000, 0x80000000000000000,
  0x100000000000000000, 0x200000000000000000, 0x400000000000000000, 0x800000000000000000,
  0x1000000000000000000, 0x2000000000000000000, 0x4000000000000000000, 0x8000000000000000000,
  0x10000000000000000000, 0x20000000000000000000, 0x40000000000000000000, 0x80000000000000000000,
  0x100000000000000000000, 0x200000000000000000000, 0x400000000000000000000, 0x800000000000000000000,
  0x1000000000000000000000, 0x2000000000000000000000, 0x4000000000000000000000, 0x8000000000000000000000,
  0x10000000000000000000000, 0x20000000000000000000000, 0x40000000000000000000000, 0x80000000000000000000000,
  0x100000000000000000000000, 0x200000000000000000000000, 0x400000000000000000000000, 0x800000000000000000000000,
  0x1000000000000000000000000, 0x2000000000000000000000000, 0x4000000000000000000000000, 0x8000000000000000000000000,
  0x10000000000000000000000000, 0x20000000000000000000000000, 0x40000000000000000000000000, 0x80000000000000000000000000,
  0x100000000000000000000000000, 0x200000000000000000000000000, 0x400000000000000000000000000, 0x800000000000000000000000000,
  0x1000000000000000000000000000, 0x2000000000000000000000000000, 0x4000000000000000000000000000, 0x8000000000000000000000000000,
  0x10000000000000000000000000000, 0x20000000000000000000000000000, 0x40000000000000000000000000000, 0x80000000000000000000000000000,
  0x100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000000000000000000, 0x800000000000000000000000000000,
  0x1000000000000000000000000000000, 0x2000000000000000000000000000000, 0x4000000000000000000000000000000, 0x8000000000000000000000000000000,
  0x10000000000000000000000000000000, 0x20000000000000000000000000000000, 0x40000000000000000000000000000000, 0x80000000000000000000000000000000

]

/-- `pow2_128`: entry s of the table (s < 128; Cairo panics past the end). -/
def pow2_128 (s : Nat) : Nat := pow2Table.getD s 0

/-- `bytes::window`, as (high, low). -/
def window (c0 c1 c2 r : Nat) : Nat × Nat :=
  let s := pow2_128 (8 * r)
  let t := pow2_128 (8 * (16 - r))
  ((c0 % t) * s + c1 / t, (c1 % t) * s + c2 / t)

/-- `load`, as the word high * 2^128 + low. -/
def load (c : Nat → Nat) (off : Nat) : Nat :=
  let k := off / 16
  let r := off % 16
  if r = 0 then c k * 2 ^ 128 + c (k + 1) else
  let w := window (c k) (c (k + 1)) (c (k + 2)) r
  w.1 * 2 ^ 128 + w.2

/-- `store`: the chunk dictionary after mstore(off, v). -/
def store (c : Nat → Nat) (off v : Nat) : Nat → Nat :=
  let k := off / 16
  let r := off % 16
  let high := v / 2 ^ 128
  let low := v % 2 ^ 128
  if r = 0 then
    fun j => if j = k then high else if j = k + 1 then low else c j
  else
  let s := pow2_128 (8 * r)
  let t := pow2_128 (8 * (16 - r))
  fun j =>
    if j = k then (c k / t) * t + high / s
    else if j = k + 1 then (high % s) * t + low / s
    else if j = k + 2 then (low % s) * t + c (k + 2) % t
    else c j

/-- `store_byte_raw` / `mstore8`: chunk k becomes c - old * shift + v * shift. -/
def storeByte (c : Nat → Nat) (off v : Nat) : Nat → Nat :=
  let k := off / 16
  let shift := pow2_128 (8 * (15 - off % 16))
  let old := c k / shift % 256
  fun j => if j = k then c k - old * shift + v * shift else c j

/-- A `Bytes` value: chunk k is `sc k`; byte i is digit i % 16 of chunk i / 16. -/
def sbyte (sc : Nat → Nat) (i : Nat) : Nat := sc (i / 16) / 256 ^ (15 - i % 16) % 256

/-- `memory::chunk_at` and `bytes::chunk_at`: the 16 bytes at `off` as one
big-endian chunk (chunk k, or the window over chunks k and k + 1). -/
def chunkAt (c : Nat → Nat) (off : Nat) : Nat :=
  let k := off / 16
  let r := off % 16
  if r = 0 then c k else
  let s := pow2_128 (8 * r)
  let t := pow2_128 (8 * (16 - r))
  (c k % t) * s + c (k + 1) / t

/-- The byte-by-byte loops of `copy_from_bytes` (head and tail), from index i up to `stop`. -/
def slow (sc : Nat → Nat) (srcLen dst srcOff stop : Nat) (i : Nat) (c : Nat → Nat) : Nat → Nat :=
  if i < stop then
    slow sc srcLen dst srcOff stop (i + 1)
      (storeByte c (dst + i) (if srcOff + i < srcLen then sbyte sc (srcOff + i) else 0))
  else c
termination_by stop - i

/-- The chunk loop: whole destination chunks while 16 bytes remain, each the
source window at srcOff + i (0 once that starts past the end). Returns (i, chunks). -/
def fast (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (i : Nat) (c : Nat → Nat) : Nat × (Nat → Nat) :=
  if i + 16 ≤ len then
    fast sc srcLen dst srcOff len (i + 16)
      (fun j => if j = (dst + i) / 16 then (if srcOff + i < srcLen then chunkAt sc (srcOff + i) else 0) else c j)
  else (i, c)
termination_by len - i

/-- `copy_from_bytes(m, dst, src, src_off, len)`: head bytes up to chunk
alignment, whole chunks, tail bytes. -/
def copy (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (c : Nat → Nat) : Nat → Nat :=
  let head0 := (16 - dst % 16) % 16
  let head := if head0 > len then len else head0
  let c1 := slow sc srcLen dst srcOff head 0 c
  let r := fast sc srcLen dst srcOff len head c1
  slow sc srcLen dst srcOff len r.1 r.2

/-- The aligned chunk loop of `memory::read`: chunk k is memory chunk k. Returns (i, chunks). -/
def loopA (c : Nat → Nat) (len : Nat) (i k : Nat) (acc : List Nat) : Nat × List Nat :=
  if i + 16 ≤ len then loopA c len (i + 16) (k + 1) (acc ++ [c k]) else (i, acc)
termination_by len - i

/-- The unaligned chunk loop of `memory::read`: each chunk is the window over
the previous memory chunk and the next one. Returns (i, chunks). -/
def loopU (c : Nat → Nat) (len s t : Nat) (i k prev : Nat) (acc : List Nat) : Nat × List Nat :=
  if i + 16 ≤ len then
    let next := c (k + 1)
    loopU c len s t (i + 16) (k + 1) next (acc ++ [(prev % t) * s + next / t])
  else (i, acc)
termination_by len - i

/-- `memory::read(m, off, len)` past its fast path: the chunks of the
resulting `Bytes`; a partial last chunk keeps its first len - i bytes. -/
def readLoop (c : Nat → Nat) (off len : Nat) : List Nat :=
  let k := off / 16
  let r := off % 16
  let p := if r = 0 then loopA c len 0 k [] else
    let s := pow2_128 (8 * r)
    let t := pow2_128 (8 * (16 - r))
    loopU c len s t 0 k (c k) []
  if p.1 < len then
    let drop := pow2_128 (8 * (16 - (len - p.1)))
    p.2 ++ [chunkAt c (off + p.1) / drop * drop]
  else p.2

/-- `memory::read(m, off, len)`: one aligned word is its two chunks, read
directly; anything else goes through the loops. -/
def read (c : Nat → Nat) (off len : Nat) : List Nat :=
  if off % 16 = 0 ∧ len = 32 then [c (off / 16), c (off / 16 + 1)] else readLoop c off len

end Rt

/-- The fast path of `memory::read` returns what the loops would. -/
theorem read_fast (c : Nat → Nat) (off len : Nat) : Rt.read c off len = Rt.readLoop c off len := by
  unfold Rt.read
  split
  · rename_i h
    obtain ⟨h0, rfl⟩ := h
    unfold Rt.readLoop
    simp only [h0, ↓reduceIte]
    rw [Rt.loopA, Rt.loopA, Rt.loopA]
    simp
  · rfl

/-! ## pow2_128 -/

theorem pow2_128_eq : ∀ s, s < 128 → Rt.pow2_128 s = 2 ^ s := by decide

/-! ## Digits -/

theorem be_shift (f : Nat → Nat) (a b n : Nat) : be f (a + b) n = be (fun j => f (a + j)) b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [be, ih, Nat.add_assoc]

theorem be_split (f : Nat → Nat) (a m n : Nat) : be f a (m + n) = be f a m * 256 ^ n + be f (a + m) n := by
  induction n with
  | zero => simp [be]
  | succ n ih =>
    rw [← Nat.add_assoc, be, ih, be, Nat.pow_succ, Nat.add_assoc a m n]
    grind

theorem be_congr (f g : Nat → Nat) (a n : Nat) (h : ∀ j, a ≤ j → j < a + n → f j = g j) :
    be f a n = be g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [be]
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (a + n) (by omega) (by omega)]

/-- The bytes [s, s + n) of an N-byte big-endian number x. -/
theorem be_digits (x N s n : Nat) (h : s + n ≤ N) :
    be (fun j => x / 256 ^ (N - 1 - j) % 256) s n = x / 256 ^ (N - s - n) % 256 ^ n := by
  induction n with
  | zero => simp [be, Nat.mod_one]
  | succ n ih =>
    rw [be, ih (by omega)]
    have e1 : N - 1 - (s + n) = N - s - (n + 1) := by omega
    have e2 : N - s - n = (N - s - (n + 1)) + 1 := by omega
    rw [e1, e2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize x / 256 ^ (N - s - (n + 1)) = y
    rw [Nat.pow_succ', Nat.mod_mul]
    grind

/-- The bytes [16k + s, 16k + s + n) of chunked memory are digits of chunk k. -/
theorem be_chunk (c : Nat → Nat) (k s n : Nat) (h : s + n ≤ 16) :
    be (byteOf c) (16 * k + s) n = c k / 256 ^ (16 - s - n) % 256 ^ n := by
  rw [be_shift, ← be_digits (c k) 16 s n h]
  apply be_congr
  intro j h1 h2
  unfold byteOf
  have q : (16 * k + j) / 16 = k := by omega
  have r : (16 * k + j) % 16 = j := by omega
  rw [q, r]

/-! ## mload -/

theorem load_eq (c : Nat → Nat) (hc : Chunked c) (off : Nat) :
    Rt.load c off = Spec.mload (byteOf c) off := by
  unfold Rt.load Spec.mload
  have hoff : off = 16 * (off / 16) + off % 16 := by omega
  generalize hk : off / 16 = k at *
  generalize hr : off % 16 = r at *
  have rl : r < 16 := by omega
  subst hoff
  dsimp only
  split
  · rename_i r0
    subst r0
    have s : (32 : Nat) = 16 + 16 := rfl
    rw [s, be_split, Nat.add_zero, be_chunk c k 0 16 (by omega)]
    have e : 16 * k + 16 = 16 * (k + 1) + 0 := by omega
    rw [e, be_chunk c (k + 1) 0 16 (by omega)]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt (by have := hc k; omega), Nat.mod_eq_of_lt (by have := hc (k + 1); omega)]
  · rename_i r0
    unfold Rt.window
    simp only
    rw [pow2_128_eq _ (by omega), pow2_128_eq _ (by omega)]
    -- 32 bytes = (16 - r) from chunk k, 16 from chunk k+1, r from chunk k+2
    have s : (32 : Nat) = (16 - r) + 16 + r := by omega
    rw [s, be_split, be_split, be_chunk c k r (16 - r) (by omega)]
    have e1 : 16 * k + r + (16 - r) = 16 * (k + 1) + 0 := by omega
    have e2 : 16 * k + r + (16 - r + 16) = 16 * (k + 2) + 0 := by omega
    rw [e1, be_chunk c (k + 1) 0 16 (by omega), e2, be_chunk c (k + 2) 0 r (by omega)]
    have p1 : (2 : Nat) ^ (8 * r) = 256 ^ r := by rw [Nat.pow_mul]
    have p2 : (2 : Nat) ^ (8 * (16 - r)) = 256 ^ (16 - r) := by rw [Nat.pow_mul]
    have p3 : (2 : Nat) ^ 128 = 256 ^ (16 - r) * 256 ^ r := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hk0 := hc k
    have hk1 := hc (k + 1)
    have hk2 := hc (k + 2)
    rw [p3] at hk0 hk1 hk2
    rw [p1, p2, p3]
    simp only [Nat.pow_zero, Nat.div_one, show 16 - r - (16 - r) = 0 by omega,
      show 16 - 0 - r = 16 - r by omega, show 16 - 0 - 16 = 0 by omega]
    generalize 256 ^ (16 - r) = t at *
    generalize 256 ^ r = s at *
    have d1 := Nat.div_add_mod (c (k + 1)) t
    have t0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at hk0
      · exact h
    have c2 : c (k + 2) / t < s := Nat.div_lt_of_lt_mul hk2
    rw [Nat.mod_eq_of_lt (b := t * s) hk1, Nat.mod_eq_of_lt c2]
    rw [← d1]
    grind

/-! ## mstore -/

/-- Byte p (big-endian) of a 16-byte chunk. -/
def digit (x p : Nat) : Nat := x / 256 ^ (15 - p) % 256

theorem byteOf_eq (c : Nat → Nat) (a : Nat) : byteOf c a = digit (c (a / 16)) (a % 16) := rfl

/-- Byte e of x from the bottom, read through a modulus that keeps it. -/
theorem div_mod_keep (x e m : Nat) : x % (256 ^ e * 256 * m) / 256 ^ e % 256 = x / 256 ^ e % 256 := by
  rw [Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- Digits of a chunk built as A * 256^(16-q) + B with B < 256^(16-q). -/
theorem digit_split (A B q p : Nat) (hq : q ≤ 16) (hp : p < 16) (hB : B < 256 ^ (16 - q)) :
    digit (A * 256 ^ (16 - q) + B) p =
      if p < q then A / 256 ^ (q - 1 - p) % 256 else B / 256 ^ (15 - p) % 256 := by
  unfold digit
  split
  · rename_i h
    have e : 256 ^ (15 - p) = 256 ^ (16 - q) * 256 ^ (q - 1 - p) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, Nat.mul_comm A, Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hB, Nat.add_zero]
  · rename_i h
    have e : 256 ^ (16 - q) = 256 ^ (15 - p) * 256 * 256 ^ (p - q) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_comm A, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide))]
    omega

theorem div_pow_div (x a b : Nat) : x / 256 ^ a / 256 ^ b = x / 256 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- A byte below position n survives `% 256^n`. -/
theorem keep (x n e : Nat) (h : e < n) : x % 256 ^ n / 256 ^ e % 256 = x / 256 ^ e % 256 := by
  have : 256 ^ n = 256 ^ e * 256 * 256 ^ (n - e - 1) := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [this, div_mod_keep]

theorem byte_exp (x a b : Nat) (h : a = b) : x / 256 ^ a % 256 = x / 256 ^ b % 256 := by rw [h]

theorem two128 : (2 : Nat) ^ 128 = 256 ^ 16 := by rw [show (128 : Nat) = 8 * 16 from rfl, Nat.pow_mul]

theorem store_eq (c : Nat → Nat) (off v : Nat) (hv : v < 2 ^ 256) (a : Nat) :
    byteOf (Rt.store c off v) a = Spec.mstore (byteOf c) off v a := by
  have hoff : off = 16 * (off / 16) + off % 16 := by omega
  have ha : a = 16 * (a / 16) + a % 16 := by omega
  unfold Rt.store Spec.mstore
  rw [byteOf_eq, byteOf_eq]
  generalize off / 16 = k at *
  generalize hr : off % 16 = r at *
  generalize a / 16 = j at *
  generalize hp : a % 16 = p at *
  have rl : r < 16 := by omega
  have pl : p < 16 := by omega
  subst hoff ha
  have hhigh : v / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hv)
  have hlow : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  rw [two128] at hhigh hlow
  simp only [two128]
  by_cases r0 : r = 0
  · -- aligned
    subst r0
    simp only [↓reduceIte]
    by_cases e0 : j = k
    · subst e0
      have hin : 16 * j + 0 ≤ 16 * j + p ∧ 16 * j + p < 16 * j + 0 + 32 := by omega
      simp only [hin, ↓reduceIte]
      unfold digit
      rw [div_pow_div]
      exact byte_exp _ _ _ (by omega)
    by_cases e1 : j = k + 1
    · subst e1
      have hin : 16 * k + 0 ≤ 16 * (k + 1) + p ∧ 16 * (k + 1) + p < 16 * k + 0 + 32 := by omega
      simp only [e0, hin, ↓reduceIte]
      unfold digit
      rw [keep _ _ _ (by omega)]
      exact byte_exp _ _ _ (by omega)
    · have hout : ¬ (16 * k + 0 ≤ 16 * j + p ∧ 16 * j + p < 16 * k + 0 + 32) := by omega
      simp only [e0, e1, hout, ↓reduceIte]
  · -- unaligned
    simp only [r0, ↓reduceIte]
    rw [pow2_128_eq _ (by omega), pow2_128_eq _ (by omega), Nat.pow_mul, Nat.pow_mul]
    simp only [show (2 : Nat) ^ 8 = 256 from rfl]
    have st : (256 : Nat) ^ 16 = 256 ^ r * 256 ^ (16 - r) := by rw [← Nat.pow_add]; congr 1; omega
    have hB0 : v / 256 ^ 16 / 256 ^ r < 256 ^ (16 - r) :=
      Nat.div_lt_of_lt_mul (by rw [← st]; exact hhigh)
    have hB1 : v % 256 ^ 16 / 256 ^ r < 256 ^ (16 - r) :=
      Nat.div_lt_of_lt_mul (by rw [← st]; exact hlow)
    have hB2 : c (k + 2) % 256 ^ (16 - r) < 256 ^ (16 - r) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    by_cases e0 : j = k
    · subst e0
      simp only [↓reduceIte]
      rw [digit_split _ _ r p (by omega) pl hB0]
      by_cases pr : p < r
      · have hout : ¬ (16 * j + r ≤ 16 * j + p ∧ 16 * j + p < 16 * j + r + 32) := by omega
        simp only [pr, hout, ↓reduceIte]
        unfold digit
        rw [div_pow_div]
        exact byte_exp _ _ _ (by omega)
      · have hin : 16 * j + r ≤ 16 * j + p ∧ 16 * j + p < 16 * j + r + 32 := by omega
        simp only [pr, hin, ↓reduceIte]
        rw [div_pow_div, div_pow_div]
        exact byte_exp _ _ _ (by omega)
    by_cases e1 : j = k + 1
    · subst e1
      have hin : 16 * k + r ≤ 16 * (k + 1) + p ∧ 16 * (k + 1) + p < 16 * k + r + 32 := by omega
      simp only [e0, hin, ↓reduceIte]
      rw [digit_split _ _ r p (by omega) pl hB1]
      by_cases pr : p < r
      · simp only [pr, ↓reduceIte]
        rw [keep _ _ _ (by omega), div_pow_div]
        exact byte_exp _ _ _ (by omega)
      · simp only [pr, ↓reduceIte]
        rw [div_pow_div, keep _ _ _ (by omega)]
        exact byte_exp _ _ _ (by omega)
    by_cases e2 : j = k + 2
    · subst e2
      have n1 : ¬ (k + 2 = k + 1) := by omega
      simp only [e0, n1, ↓reduceIte]
      rw [digit_split _ _ r p (by omega) pl hB2]
      by_cases pr : p < r
      · have hin : 16 * k + r ≤ 16 * (k + 2) + p ∧ 16 * (k + 2) + p < 16 * k + r + 32 := by omega
        simp only [pr, hin, ↓reduceIte]
        rw [keep _ _ _ (by omega), keep _ _ _ (by omega)]
        exact byte_exp _ _ _ (by omega)
      · have hout : ¬ (16 * k + r ≤ 16 * (k + 2) + p ∧ 16 * (k + 2) + p < 16 * k + r + 32) := by omega
        simp only [pr, hout, ↓reduceIte]
        unfold digit
        rw [keep _ _ _ (by omega)]
    · have hout : ¬ (16 * k + r ≤ 16 * j + p ∧ 16 * j + p < 16 * k + r + 32) := by omega
      simp only [e0, e1, e2, hout, ↓reduceIte]

/-! ## mstore8 and single-byte stores -/

/-- A chunk with byte p replaced by b, in digit-split form. -/
theorem replace_digit (x b e : Nat) :
    x - x / 256 ^ e % 256 * 256 ^ e + b * 256 ^ e =
      x / 256 ^ (e + 1) * 256 ^ (e + 1) + (b * 256 ^ e + x % 256 ^ e) := by
  have d1 := Nat.div_add_mod x (256 ^ e)
  have d2 := Nat.div_add_mod (x / 256 ^ e) 256
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at d2
  have : x / 256 ^ e % 256 * 256 ^ e ≤ x := by
    calc x / 256 ^ e % 256 * 256 ^ e ≤ x / 256 ^ e * 256 ^ e := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      _ ≤ x := Nat.div_mul_le_self _ _
  rw [Nat.pow_succ] at d2 ⊢
  generalize x / 256 ^ e % 256 = o at *
  generalize x / (256 ^ e * 256) = q at *
  generalize x % 256 ^ e = r at *
  generalize x / 256 ^ e = y at *
  subst d2
  grind

theorem storeByte_eq (c : Nat → Nat) (off v : Nat) (hv : v < 256) (a : Nat) :
    byteOf (Rt.storeByte c off v) a = if a = off then v else byteOf c a := by
  have hoff : off = 16 * (off / 16) + off % 16 := by omega
  have ha : a = 16 * (a / 16) + a % 16 := by omega
  unfold Rt.storeByte
  rw [byteOf_eq, byteOf_eq]
  generalize off / 16 = k at *
  generalize hq : off % 16 = q at *
  generalize a / 16 = j at *
  generalize hp : a % 16 = p at *
  have ql : q < 16 := by omega
  have pl : p < 16 := by omega
  subst hoff ha
  rw [pow2_128_eq _ (by omega), Nat.pow_mul]
  simp only [show (2 : Nat) ^ 8 = 256 from rfl]
  by_cases e0 : j = k
  · subst e0
    simp only [↓reduceIte]
    rw [replace_digit, show 15 - q + 1 = 16 - q by omega]
    have hB : v * 256 ^ (15 - q) + c j % 256 ^ (15 - q) < 256 ^ (16 - q) := by
      have := Nat.mod_lt (c j) (Nat.pow_pos (n := 15 - q) (show 0 < 256 by decide))
      have e : 256 ^ (16 - q) = 256 ^ (15 - q) * 256 := by rw [← Nat.pow_succ]; congr 1; omega
      rw [e]
      calc v * 256 ^ (15 - q) + c j % 256 ^ (15 - q) < v * 256 ^ (15 - q) + 256 ^ (15 - q) := by omega
        _ = (v + 1) * 256 ^ (15 - q) := by grind
        _ ≤ 256 * 256 ^ (15 - q) := Nat.mul_le_mul_right _ (by omega)
        _ = 256 ^ (15 - q) * 256 := Nat.mul_comm _ _
    rw [digit_split _ _ q p (by omega) pl hB]
    by_cases pq : p = q
    · subst pq
      have ne : ¬ p < p := by omega
      simp only [ne, ↓reduceIte]
      rw [show v * 256 ^ (15 - p) + c j % 256 ^ (15 - p) = c j % 256 ^ (15 - p) + v * 256 ^ (15 - p) by omega,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
      simp; omega
    · by_cases lt : p < q
      · have ne : ¬ 16 * j + p = 16 * j + q := by omega
        simp only [lt, ne, ↓reduceIte]
        unfold digit
        rw [div_pow_div]
        exact byte_exp _ _ _ (by omega)
      · have ne : ¬ 16 * j + p = 16 * j + q := by omega
        simp only [lt, ne, ↓reduceIte]
        unfold digit
        have e : 256 ^ (15 - q) = 256 ^ (15 - p) * 256 * 256 ^ (p - q - 1) := by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        rw [e, Nat.mul_comm v, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide)),
          ← Nat.mul_assoc, ← e]
        rw [show 256 * 256 ^ (p - q - 1) * v = 256 * (256 ^ (p - q - 1) * v) by grind]
        have h1 : ∀ X Y : Nat, (256 * X + Y) % 256 = Y % 256 := by intros; omega
        rw [h1, keep _ _ _ (by omega)]
  · have ne : ¬ 16 * j + p = 16 * k + q := by omega
    simp only [e0, ne, ↓reduceIte]

/-! ## Byte copies (calldatacopy, codecopy, returndatacopy, mcopy) -/

/-- What the EVM's copy leaves at byte a, given the bytes copied so far: the
first `n` bytes of the destination hold the source, the rest is unchanged. -/
def copied (S M : Nat → Nat) (dst n a : Nat) : Nat := if dst ≤ a ∧ a < dst + n then S (a - dst) else M a

theorem sbyte_lt (sc : Nat → Nat) (i : Nat) : Rt.sbyte sc i < 256 := Nat.mod_lt _ (by decide)

/-- The source byte at distance d from src_off, zero past the end. -/
def srcAt (sc : Nat → Nat) (srcLen srcOff d : Nat) : Nat :=
  if srcOff + d < srcLen then Rt.sbyte sc (srcOff + d) else 0

/-! ### Windows: the 16 bytes at any offset -/

/-- Digit p of the window at `off` is byte off + p. -/
theorem chunkAt_digit (c : Nat → Nat) (hc : Chunked c) (off p : Nat) (hp : p < 16) :
    digit (Rt.chunkAt c off) p = byteOf c (off + p) := by
  have hoff : off = 16 * (off / 16) + off % 16 := by omega
  unfold Rt.chunkAt
  generalize hk : off / 16 = k at *
  generalize hr : off % 16 = r at *
  have rl : r < 16 := by omega
  subst hoff
  dsimp only
  rw [byteOf_eq]
  split
  · rename_i r0
    subst r0
    have q : (16 * k + 0 + p) / 16 = k := by omega
    have m : (16 * k + 0 + p) % 16 = p := by omega
    rw [q, m]
  · rename_i r0
    rw [pow2_128_eq _ (by omega), pow2_128_eq _ (by omega), Nat.pow_mul, Nat.pow_mul]
    simp only [show (2 : Nat) ^ 8 = 256 from rfl]
    have hq : 16 - (16 - r) = r := by omega
    have hk1 := hc (k + 1)
    rw [two128] at hk1
    have hB : c (k + 1) / 256 ^ (16 - r) < 256 ^ (16 - (16 - r)) := by
      rw [hq]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hk1
    have ds := digit_split (c k % 256 ^ (16 - r)) (c (k + 1) / 256 ^ (16 - r)) (16 - r) p (by omega) hp hB
    rw [hq] at ds
    rw [ds]
    by_cases pr : p < 16 - r
    · have q : (16 * k + r + p) / 16 = k := by omega
      have m : (16 * k + r + p) % 16 = r + p := by omega
      simp only [pr, ↓reduceIte, q, m]
      unfold digit
      rw [keep _ _ _ (by omega)]
      exact byte_exp _ _ _ (by omega)
    · have q : (16 * k + r + p) / 16 = k + 1 := by omega
      have m : (16 * k + r + p) % 16 = r + p - 16 := by omega
      simp only [pr, ↓reduceIte, q, m]
      unfold digit
      rw [div_pow_div]
      exact byte_exp _ _ _ (by omega)

/-- A window is a u128. -/
theorem chunkAt_lt (c : Nat → Nat) (hc : Chunked c) (off : Nat) : Rt.chunkAt c off < 2 ^ 128 := by
  unfold Rt.chunkAt
  dsimp only
  split
  · exact hc _
  · rename_i r0
    have rl : off % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [pow2_128_eq _ (by omega), pow2_128_eq _ (by omega)]
    have st : (2 : Nat) ^ 128 = 2 ^ (8 * (16 - off % 16)) * 2 ^ (8 * (off % 16)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hk1 := hc (off / 16 + 1)
    rw [st] at hk1 ⊢
    generalize 2 ^ (8 * (16 - off % 16)) = t at *
    generalize 2 ^ (8 * (off % 16)) = s at *
    have t0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at hk1
      · exact h
    have h1 : c (off / 16) % t + 1 ≤ t := Nat.mod_lt _ t0
    have h2 : c (off / 16 + 1) / t < s := Nat.div_lt_of_lt_mul hk1
    calc c (off / 16) % t * s + c (off / 16 + 1) / t < c (off / 16) % t * s + s := by omega
      _ = (c (off / 16) % t + 1) * s := by rw [Nat.succ_mul]
      _ ≤ t * s := Nat.mul_le_mul_right _ h1

theorem slow_eq (sc : Nat → Nat) (srcLen dst srcOff stop : Nat) (M : Nat → Nat)
    (i : Nat) (c : Nat → Nat) (hi : i ≤ stop)
    (h : ∀ a, byteOf c a = copied (srcAt sc srcLen srcOff) M dst i a) (a : Nat) :
    byteOf (Rt.slow sc srcLen dst srcOff stop i c) a = copied (srcAt sc srcLen srcOff) M dst stop a := by
  rw [Rt.slow]
  split
  · rename_i hl
    apply slow_eq sc srcLen dst srcOff stop M (i + 1) _ (by omega) _ a
    intro a'
    have hv : (if srcOff + i < srcLen then Rt.sbyte sc (srcOff + i) else 0) < 256 := by
      split
      · exact sbyte_lt _ _
      · decide
    rw [storeByte_eq _ _ _ hv, h]
    unfold copied srcAt
    by_cases e : a' = dst + i
    · subst e
      have hin : dst ≤ dst + i ∧ dst + i < dst + (i + 1) := by omega
      simp only [hin, ↓reduceIte, Nat.add_sub_cancel_left, and_self]
    · have same : (dst ≤ a' ∧ a' < dst + i) ↔ (dst ≤ a' ∧ a' < dst + (i + 1)) := by omega
      simp only [e, ↓reduceIte, same]
  · have : i = stop := by omega
    subst this
    exact h a
termination_by stop - i

theorem fast_eq (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (M : Nat → Nat) (hsc : Chunked sc)
    (hz : ∀ d, srcLen ≤ srcOff + d → Rt.sbyte sc (srcOff + d) = 0)
    (i : Nat) (c : Nat → Nat) (hi : i ≤ len) (hal : (dst + i) % 16 = 0 ∨ len < i + 16)
    (h : ∀ a, byteOf c a = copied (srcAt sc srcLen srcOff) M dst i a) :
    (Rt.fast sc srcLen dst srcOff len i c).1 ≤ len ∧
      ∀ a, byteOf (Rt.fast sc srcLen dst srcOff len i c).2 a =
        copied (srcAt sc srcLen srcOff) M dst (Rt.fast sc srcLen dst srcOff len i c).1 a := by
  rw [Rt.fast]
  split
  · rename_i hl
    have hal' : (dst + i) % 16 = 0 := by omega
    apply fast_eq sc srcLen dst srcOff len M hsc hz (i + 16) _ hl (Or.inl (by omega))
    intro a
    unfold byteOf
    simp only
    by_cases e : a / 16 = (dst + i) / 16
    · rw [if_pos e]
      have hin : dst ≤ a ∧ a < dst + (i + 16) := by omega
      unfold copied srcAt
      rw [if_pos hin]
      split
      · rename_i inside
        have cd := chunkAt_digit sc hsc (srcOff + i) (a % 16) (Nat.mod_lt _ (by decide))
        unfold digit at cd
        rw [cd]
        have q : srcOff + i + a % 16 = srcOff + (a - dst) := by omega
        rw [q]
        split
        · rfl
        · rename_i past
          exact hz (a - dst) (by omega)
      · rename_i outside
        have n : ¬ (srcOff + (a - dst) < srcLen) := by omega
        rw [if_neg n]
        simp
    · rw [if_neg e]
      have := h a
      unfold byteOf at this
      rw [this]
      unfold copied
      have same : (dst ≤ a ∧ a < dst + i) ↔ (dst ≤ a ∧ a < dst + (i + 16)) := by omega
      simp only [same]
  · exact ⟨hi, h⟩
termination_by len - i

/-- `copy_from_bytes` writes the source bytes (zero past its end) to
[dst, dst + len) and leaves every other byte unchanged. -/
theorem copy_eq (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (c : Nat → Nat) (hsc : Chunked sc)
    (hz : ∀ d, srcLen ≤ srcOff + d → Rt.sbyte sc (srcOff + d) = 0) (a : Nat) :
    byteOf (Rt.copy sc srcLen dst srcOff len c) a = copied (srcAt sc srcLen srcOff) (byteOf c) dst len a := by
  have h0 : ∀ a, byteOf c a = copied (srcAt sc srcLen srcOff) (byteOf c) dst 0 a := by
    intro a; unfold copied; simp only [Nat.add_zero]; split <;> first | rfl | omega
  unfold Rt.copy
  dsimp only
  generalize hh : (if (16 - dst % 16) % 16 > len then len else (16 - dst % 16) % 16) = head
  have hhl : head ≤ len := by split at hh <;> omega
  have hal : (dst + head) % 16 = 0 ∨ len < head + 16 := by split at hh <;> omega
  have h1 := slow_eq sc srcLen dst srcOff head (byteOf c) 0 c (by omega) h0
  obtain ⟨hl, hf⟩ := fast_eq sc srcLen dst srcOff len (byteOf c) hsc hz head _ hhl hal h1
  exact slow_eq sc srcLen dst srcOff len (byteOf c) _ _ hl hf a

/-! ## Reading memory into a `Bytes` value (return, revert, keccak256, mcopy) -/

theorem getD_app_left (l l' : List Nat) (j : Nat) (h : j < l.length) : (l ++ l').getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right (l l' : List Nat) (j : Nat) (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_past (l : List Nat) (j : Nat) (h : l.length ≤ j) : l.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- What both chunk loops of `read` establish: whole windows up to i. -/
def ReadInv (c : Nat → Nat) (off len : Nat) (r : Nat × List Nat) : Prop :=
  r.1 % 16 = 0 ∧ r.1 ≤ len ∧ len < r.1 + 16 ∧ r.2.length = r.1 / 16 ∧
    ∀ j, j < r.2.length → r.2.getD j 0 = Rt.chunkAt c (off + 16 * j)

theorem loopA_spec (c : Nat → Nat) (off len : Nat) (h0 : off % 16 = 0) (i k : Nat) (acc : List Nat)
    (h16 : i % 16 = 0) (hi : i ≤ len) (hk : k = off / 16 + i / 16) (hlen : acc.length = i / 16)
    (hacc : ∀ j, j < acc.length → acc.getD j 0 = Rt.chunkAt c (off + 16 * j)) :
    ReadInv c off len (Rt.loopA c len i k acc) := by
  rw [Rt.loopA]
  split
  · rename_i hl
    apply loopA_spec c off len h0 (i + 16) (k + 1) _ (by omega) hl (by omega)
    · simp only [List.length_append, List.length_singleton, hlen]; omega
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases e : j < acc.length
      · rw [getD_app_left _ _ _ e]; exact hacc j e
      · rw [getD_app_right _ _ _ (by omega)]
        simp only [show j - acc.length = 0 by omega, List.getD_cons_zero]
        unfold Rt.chunkAt
        simp only [show (off + 16 * j) % 16 = 0 by omega, ↓reduceIte]
        congr 1; omega
  · exact ⟨h16, hi, by omega, hlen, hacc⟩
termination_by len - i

theorem loopU_spec (c : Nat → Nat) (off len : Nat) (h0 : off % 16 ≠ 0) (i k prev : Nat) (acc : List Nat)
    (h16 : i % 16 = 0) (hi : i ≤ len) (hk : k = off / 16 + i / 16) (hp : prev = c k)
    (hlen : acc.length = i / 16)
    (hacc : ∀ j, j < acc.length → acc.getD j 0 = Rt.chunkAt c (off + 16 * j)) :
    ReadInv c off len (Rt.loopU c len (Rt.pow2_128 (8 * (off % 16))) (Rt.pow2_128 (8 * (16 - off % 16)))
      i k prev acc) := by
  rw [Rt.loopU]
  split
  · rename_i hl
    apply loopU_spec c off len h0 (i + 16) (k + 1) _ _ (by omega) hl (by omega) rfl
    · simp only [List.length_append, List.length_singleton, hlen]; omega
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases e : j < acc.length
      · rw [getD_app_left _ _ _ e]; exact hacc j e
      · rw [getD_app_right _ _ _ (by omega)]
        simp only [show j - acc.length = 0 by omega, List.getD_cons_zero]
        unfold Rt.chunkAt
        have r : (off + 16 * j) % 16 = off % 16 := by omega
        have q : (off + 16 * j) / 16 = k := by omega
        simp only [r, q, h0, ↓reduceIte, hp]
  · exact ⟨h16, hi, by omega, hlen, hacc⟩
termination_by len - i

theorem read_spec (c : Nat → Nat) (off len : Nat) :
    (Rt.read c off len).length = (len + 15) / 16 ∧
      (∀ j, j < len / 16 → (Rt.read c off len).getD j 0 = Rt.chunkAt c (off + 16 * j)) ∧
      (len % 16 ≠ 0 → (Rt.read c off len).getD (len / 16) 0 =
        Rt.chunkAt c (off + 16 * (len / 16)) / 256 ^ (16 - len % 16) * 256 ^ (16 - len % 16)) := by
  have inv : ReadInv c off len (if off % 16 = 0 then Rt.loopA c len 0 (off / 16) [] else
      Rt.loopU c len (Rt.pow2_128 (8 * (off % 16))) (Rt.pow2_128 (8 * (16 - off % 16))) 0 (off / 16) (c (off / 16)) []) := by
    split
    · rename_i h0
      exact loopA_spec c off len h0 0 _ [] rfl (by omega) (by omega) rfl (fun j h => by simp at h)
    · rename_i h0
      exact loopU_spec c off len h0 0 _ _ [] rfl (by omega) (by omega) rfl rfl (fun j h => by simp at h)
  rw [read_fast]
  unfold Rt.readLoop
  dsimp only
  generalize (if off % 16 = 0 then Rt.loopA c len 0 (off / 16) [] else
      Rt.loopU c len (Rt.pow2_128 (8 * (off % 16))) (Rt.pow2_128 (8 * (16 - off % 16))) 0 (off / 16) (c (off / 16)) []) = p at inv
  obtain ⟨h16, hi, hlt, hlen, hacc⟩ := inv
  split
  · rename_i hl
    have e1 : len / 16 = p.1 / 16 := by omega
    have e2 : len % 16 = len - p.1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hlen]; omega
    · intro j hj
      rw [getD_app_left _ _ _ (by omega)]
      exact hacc j (by omega)
    · intro _
      rw [getD_app_right _ _ _ (by omega)]
      simp only [hlen, e1, Nat.sub_self, List.getD_cons_zero]
      rw [pow2_128_eq _ (by omega), Nat.pow_mul, e2]
      simp only [show (2 : Nat) ^ 8 = 256 from rfl]
      congr 3; omega
  · rename_i hl
    have e : p.1 = len := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hlen]; omega
    · intro j hj; exact hacc j (by omega)
    · intro h; omega

/-- High digits survive cutting off the low d bytes. -/
theorem mask_hi (X d e : Nat) (h : d ≤ e) : X / 256 ^ d * 256 ^ d / 256 ^ e % 256 = X / 256 ^ e % 256 := by
  have p : 256 ^ e = 256 ^ d * 256 ^ (e - d) := by rw [← Nat.pow_add]; congr 1; omega
  rw [p, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), Nat.div_div_eq_div_mul]

/-- Low digits are zero after cutting off the low d bytes. -/
theorem mask_lo (X d e : Nat) (h : e < d) : X / 256 ^ d * 256 ^ d / 256 ^ e % 256 = 0 := by
  have p : 256 ^ d = 256 ^ e * (256 * 256 ^ (d - e - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [p, ← Nat.mul_assoc, Nat.mul_comm _ (256 ^ e), Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [Nat.mul_left_comm]
  exact Nat.mul_mod_right _ _

/-- `memory::read` yields a `Bytes` value whose byte i is memory byte off + i
for i < len, zero past len (the `Bytes` invariant), with u128 chunks. -/
theorem read_eq (c : Nat → Nat) (hc : Chunked c) (off len : Nat) :
    (∀ i, i < len → Rt.sbyte (fun j => (Rt.read c off len).getD j 0) i = byteOf c (off + i)) ∧
      (∀ i, len ≤ i → Rt.sbyte (fun j => (Rt.read c off len).getD j 0) i = 0) ∧
      Chunked (fun j => (Rt.read c off len).getD j 0) := by
  obtain ⟨hl, hf, hp⟩ := read_spec c off len
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold Rt.sbyte
    simp only
    by_cases j : i / 16 < len / 16
    · rw [hf _ j]
      have := chunkAt_digit c hc (off + 16 * (i / 16)) (i % 16) (Nat.mod_lt _ (by decide))
      unfold digit at this
      rw [this]
      congr 1; omega
    · have n0 : len % 16 ≠ 0 := by omega
      have je : i / 16 = len / 16 := by omega
      rw [je, hp n0, mask_hi _ _ _ (by omega)]
      have := chunkAt_digit c hc (off + 16 * (len / 16)) (i % 16) (Nat.mod_lt _ (by decide))
      unfold digit at this
      rw [this]
      congr 1; omega
  · intro i hi
    unfold Rt.sbyte
    simp only
    by_cases j : i / 16 = len / 16 ∧ len % 16 ≠ 0
    · rw [j.1, hp j.2, mask_lo _ _ _ (by omega)]
    · rw [getD_past _ _ (by omega)]
      simp
  · intro j
    simp only
    by_cases a : j < len / 16
    · rw [hf _ a]; exact chunkAt_lt c hc _
    · by_cases b : j = len / 16 ∧ len % 16 ≠ 0
      · rw [b.1, hp b.2]
        have := chunkAt_lt c hc (off + 16 * (len / 16))
        have := Nat.div_mul_le_self (Rt.chunkAt c (off + 16 * (len / 16))) (256 ^ (16 - len % 16))
        omega
      · rw [getD_past _ _ (by omega)]
        decide

end Hyperdrive.MemoryProof
