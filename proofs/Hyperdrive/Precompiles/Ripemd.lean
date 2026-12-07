import Hyperdrive.Memory

/-!
# ripemd160 (precompile 0x03) is RIPEMD-160

`runtime/rt/ripemd.cairo` implements RIPEMD-160 (Dobbertin, Bosselaers,
Preneel 1996) for the EVM's precompile 0x03: the digest as a 32-byte word,
12 zero bytes then the 20 digest bytes.

`Spec` is the paper's algorithm: MD-style padding (0x80, zeros to 56 mod
64, the bit length as a little-endian u64), little-endian message words,
two parallel lines of 80 steps with `rol_s` the 32-bit left rotation, and
the final combination of the two lines into h. `Rt` transcribes the Cairo:
rotations as one u64 product split at bit 32 (with 2^s from a table),
chained wrapping adds, the padding `while` loop, and the byte-by-byte
output. The functions f, the constants K, K' and the tables r, r', s, s'
are the paper's and are written out once in `Spec`; the Cairo literals are
the same (`tables_eq` checks the Cairo tables against them).

The input is its byte list (the `byte_at` loop over the `Bytes` input).
-/

set_option linter.unusedSimpArgs false

namespace Hyperdrive.PrecompileProof.Ripemd

abbrev M : Nat := 2 ^ 32

abbrev St := Nat × Nat × Nat × Nat × Nat

/-! ## RIPEMD-160 -/
namespace Spec

/-- rol_s: left rotation of a 32-bit word by s (0 < s < 32). -/
def rol (x s : Nat) : Nat := ((x <<< s) % 2 ^ 32) ||| (x >>> (32 - s))

/-- Bitwise complement of a 32-bit word. -/
def not32 (x : Nat) : Nat := 2 ^ 32 - 1 - x

def f (j x y z : Nat) : Nat :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| (not32 x &&& z)
  else if j < 48 then (x ||| not32 y) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& not32 z)
  else x ^^^ (y ||| not32 z)

def K (j : Nat) : Nat :=
  if j < 16 then 0 else if j < 32 then 0x5a827999 else if j < 48 then 0x6ed9eba1
  else if j < 64 then 0x8f1bbcdc else 0xa953fd4e

def K' (j : Nat) : Nat :=
  if j < 16 then 0x50a28be6 else if j < 32 then 0x5c4dd124 else if j < 48 then 0x6d703ef3
  else if j < 64 then 0x7a6d76e9 else 0

def r : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]
def r' : List Nat := [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]
def s : List Nat := [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]
def s' : List Nat := [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- One step of the left line: T := rol_s(j)(A + f(j, B, C, D) + X[r(j)] + K(j)) + E;
A := E; E := D; D := rol_10(C); C := B; B := T. -/
def stepL (X : Nat → Nat) (j : Nat) (st : St) : St :=
  let (a, b, c, d, e) := st
  let t := (rol ((a + f j b c d + X (r.getD j 0) + K j) % 2 ^ 32) (s.getD j 0) + e) % 2 ^ 32
  (e, t, b, rol c 10, d)

/-- One step of the right line (f(79 - j), K', r', s'). -/
def stepR (X : Nat → Nat) (j : Nat) (st : St) : St :=
  let (a, b, c, d, e) := st
  let t := (rol ((a + f (79 - j) b c d + X (r'.getD j 0) + K' j) % 2 ^ 32) (s'.getD j 0) + e) % 2 ^ 32
  (e, t, b, rol c 10, d)

/-- `for j := 0 to 79`, both lines. -/
def lines (X : Nat → Nat) (j : Nat) (l r : St) : St × St :=
  if j < 80 then lines X (j + 1) (stepL X j l) (stepR X j r) else (l, r)
termination_by 80 - j

/-- One block: the lines from h, then their combination into h. -/
def compress (X : Nat → Nat) (h : St) : St :=
  let (h0, h1, h2, h3, h4) := h
  let ((a, b, c, d, e), (a', b', c', d', e')) := lines X 0 h h
  ((h1 + c + d') % 2 ^ 32, (h2 + d + e') % 2 ^ 32, (h3 + e + a') % 2 ^ 32, (h4 + a + b') % 2 ^ 32,
    (h0 + b + c') % 2 ^ 32)

/-- Padding: the message, 0x80, zeros up to 56 mod 64, then the length in
bits (mod 2^64) as eight little-endian bytes. -/
def pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ List.replicate ((119 - msg.length % 64) % 64) 0 ++
    (List.range 8).map (fun k => 8 * msg.length % 2 ^ 64 / 256 ^ k % 256)

/-- Message word w of the block at off, little-endian. -/
def word (m : List Nat) (off w : Nat) : Nat :=
  let b := off + 4 * w
  m.getD b 0 + m.getD (b + 1) 0 * 256 + m.getD (b + 2) 0 * 256 ^ 2 + m.getD (b + 3) 0 * 256 ^ 3

def blocks (m : List Nat) (off : Nat) (h : St) : St :=
  if off < m.length then blocks m (off + 64) (compress (word m off) h) else h
termination_by m.length - off

def IV : St := (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0)

def leBytes (v : Nat) : List Nat := (List.range 4).map (fun k => v / 256 ^ k % 256)

/-- The precompile's output: 12 zero bytes, then the digest h0..h4, each
word little-endian. -/
def ripemd160 (msg : List Nat) : List Nat :=
  let (h0, h1, h2, h3, h4) := blocks (pad msg) 0 IV
  List.replicate 12 0 ++ leBytes h0 ++ leBytes h1 ++ leBytes h2 ++ leBytes h3 ++ leBytes h4

end Spec

/-! ## The runtime, transcribed -/
namespace Rt

/-- `rol(x, m)`: x * m split at bit 32, halves added. -/
def rol (x m : Nat) : Nat := x * m % 2 ^ 32 + x * m / 2 ^ 32

/-- `pow2()`. -/
def pw : List Nat := [
  0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000, 0x8000,
  0x10000, 0x20000, 0x40000, 0x80000, 0x100000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x2000000,
  0x4000000, 0x8000000, 0x10000000, 0x20000000, 0x40000000, 0x80000000]

/-- `f`, with `~x` on u32. -/
def f (j x y z : Nat) : Nat :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| ((2 ^ 32 - 1 - x) &&& z)
  else if j < 48 then (x ||| (2 ^ 32 - 1 - y)) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& (2 ^ 32 - 1 - z))
  else x ^^^ (y ||| (2 ^ 32 - 1 - z))

def kl (j : Nat) : Nat :=
  if j < 16 then 0 else if j < 32 then 0x5a827999 else if j < 48 then 0x6ed9eba1
  else if j < 64 then 0x8f1bbcdc else 0xa953fd4e

def kr (j : Nat) : Nat :=
  if j < 16 then 0x50a28be6 else if j < 32 then 0x5c4dd124 else if j < 48 then 0x6d703ef3
  else if j < 64 then 0x7a6d76e9 else 0

/-- `tables()`: r, rr, s, ss as in the Cairo source. -/
def r : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]
def rr : List Nat := [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]
def s : List Nat := [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]
def ss : List Nat := [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- One pass of `while j < 80`: both lines, in Cairo's order of assignments. -/
def step (X : Nat → Nat) (j : Nat) (l r' : St) : St × St :=
  let (a, b, c, d, e) := l
  let (a2, b2, c2, d2, e2) := r'
  let t := (rol ((((a + f j b c d) % 2 ^ 32 + X (r.getD j 0)) % 2 ^ 32 + kl j) % 2 ^ 32)
    (pw.getD (s.getD j 0) 0) + e) % 2 ^ 32
  let t2 := (rol ((((a2 + f (79 - j) b2 c2 d2) % 2 ^ 32 + X (rr.getD j 0)) % 2 ^ 32 + kr j) % 2 ^ 32)
    (pw.getD (ss.getD j 0) 0) + e2) % 2 ^ 32
  ((e, t, b, rol c 0x400, d), (e2, t2, b2, rol c2 0x400, d2))

def loop (X : Nat → Nat) (j : Nat) (l r' : St) : St × St :=
  if j < 80 then let p := step X j l r'; loop X (j + 1) p.1 p.2 else (l, r')
termination_by 80 - j

/-- One block, `h1 = h2 + d + e2` and so on, h0 last. -/
def compress (X : Nat → Nat) (h : St) : St :=
  let (h0, h1, h2, h3, h4) := h
  let ((a, b, c, d, e), (a2, b2, c2, d2, e2)) := loop X 0 h h
  let t := ((h1 + c) % 2 ^ 32 + d2) % 2 ^ 32
  let h1 := ((h2 + d) % 2 ^ 32 + e2) % 2 ^ 32
  let h2 := ((h3 + e) % 2 ^ 32 + a2) % 2 ^ 32
  let h3 := ((h4 + a) % 2 ^ 32 + b2) % 2 ^ 32
  let h4 := ((h0 + b) % 2 ^ 32 + c2) % 2 ^ 32
  (t, h1, h2, h3, h4)

/-- `while m.len() % 64 != 56 { m.append(0) }`. -/
def zeros (m : List Nat) : List Nat :=
  if m.length % 64 = 56 then m else zeros (m ++ [0])
termination_by (120 - m.length % 64) % 64
decreasing_by simp only [List.length_append, List.length_singleton]; omega

/-- `while k < 8 { m.append(bits % 256); bits /= 256; k += 1 }`. -/
def lenBytes (bits k : Nat) : List Nat :=
  if k < 8 then bits % 256 :: lenBytes (bits / 256) (k + 1) else []
termination_by 8 - k

/-- `padded(input)`: n = len < 2^32, `bits = n * 8` as a u64. -/
def padded (msg : List Nat) : List Nat :=
  zeros (msg ++ [0x80]) ++ lenBytes (msg.length * 8) 0

/-- The block loop `while off < m.len()`, x[w] read little-endian. -/
def blocks (m : List Nat) (off : Nat) (h : St) : St :=
  if off < m.length then
    let X := fun w => let b := off + 4 * w
      m.getD b 0 + m.getD (b + 1) 0 * 0x100 + m.getD (b + 2) 0 * 0x10000 + m.getD (b + 3) 0 * 0x1000000
    blocks m (off + 64) (compress X h)
  else h
termination_by m.length - off

/-- The output loop for one word: `push(v % 256); v /= 256`, four times. -/
def push4 (v q : Nat) : List Nat := if q < 4 then v % 256 :: push4 (v / 256) (q + 1) else []
termination_by 4 - q

def ripemd160 (msg : List Nat) : List Nat :=
  let (h0, h1, h2, h3, h4) := blocks (padded msg) 0 (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0)
  List.replicate 12 0 ++ push4 h0 0 ++ push4 h1 0 ++ push4 h2 0 ++ push4 h3 0 ++ push4 h4 0

end Rt

/-! ## Agreement -/

theorem rol_eq (x s : Nat) (hx : x < 2 ^ 32) (hs : 0 < s) (hs' : s < 32) :
    Rt.rol x (2 ^ s) = Spec.rol x s := by
  unfold Rt.rol Spec.rol
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e : (2 : Nat) ^ 32 = 2 ^ (32 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hm : x * 2 ^ s % 2 ^ 32 = x % 2 ^ (32 - s) * 2 ^ s := by rw [e, Nat.mul_mod_mul_right]
  have hd : x * 2 ^ s / 2 ^ 32 = x / 2 ^ (32 - s) := by
    rw [e, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  have hlt : x / 2 ^ (32 - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, show 32 - s + s = 32 by omega]; exact hx
  rw [hm, hd, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hlt]

theorem rol_lt (x s : Nat) (hx : x < 2 ^ 32) : Spec.rol x s < 2 ^ 32 := by
  unfold Spec.rol
  apply Nat.or_lt_two_pow (Nat.mod_lt _ (by decide))
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem pw_eq : ∀ k, k < 32 → Rt.pw.getD k 0 = 2 ^ k := by decide
theorem s_range : ∀ j, j < 80 → 0 < Spec.s.getD j 0 ∧ Spec.s.getD j 0 < 32 := by decide
theorem s'_range : ∀ j, j < 80 → 0 < Spec.s'.getD j 0 ∧ Spec.s'.getD j 0 < 32 := by decide

/-- The Cairo literals are the paper's: f, K, K', r, r', s, s'. -/
theorem tables_eq : Rt.r = Spec.r ∧ Rt.rr = Spec.r' ∧ Rt.s = Spec.s ∧ Rt.ss = Spec.s' ∧ Rt.f = Spec.f ∧
    Rt.kl = Spec.K ∧ Rt.kr = Spec.K' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Bnd (st : St) : Prop := st.1 < 2 ^ 32 ∧ st.2.1 < 2 ^ 32 ∧ st.2.2.1 < 2 ^ 32 ∧ st.2.2.2.1 < 2 ^ 32 ∧
  st.2.2.2.2 < 2 ^ 32

theorem stepL_bnd (X : Nat → Nat) (j : Nat) (st : St) (h : Bnd st) : Bnd (Spec.stepL X j st) := by
  obtain ⟨a, b, c, d, e⟩ := st
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  exact ⟨he, Nat.mod_lt _ (by decide), hb, rol_lt _ _ hc, hd⟩

theorem stepR_bnd (X : Nat → Nat) (j : Nat) (st : St) (h : Bnd st) : Bnd (Spec.stepR X j st) := by
  obtain ⟨a, b, c, d, e⟩ := st
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  exact ⟨he, Nat.mod_lt _ (by decide), hb, rol_lt _ _ hc, hd⟩

theorem add4 (a b c d : Nat) : (((a + b) % 2 ^ 32 + c) % 2 ^ 32 + d) % 2 ^ 32 = (a + b + c + d) % 2 ^ 32 := by
  omega

/-- One step of the runtime's loop is one step of each line. -/
theorem step_eq (X : Nat → Nat) (j : Nat) (hj : j < 80) (l r : St) (hl : Bnd l) (hr : Bnd r) :
    Rt.step X j l r = (Spec.stepL X j l, Spec.stepR X j r) := by
  obtain ⟨a, b, c, d, e⟩ := l
  obtain ⟨a2, b2, c2, d2, e2⟩ := r
  obtain ⟨_, _, hc, _, _⟩ := hl
  obtain ⟨_, _, hc2, _, _⟩ := hr
  unfold Rt.step Spec.stepL Spec.stepR
  simp only [add4]
  obtain ⟨s0, s1⟩ := s_range j hj
  obtain ⟨t0, t1⟩ := s'_range j hj
  rw [show Rt.s = Spec.s from rfl, show Rt.ss = Spec.s' from rfl, pw_eq _ s1, pw_eq _ t1,
    rol_eq _ _ (Nat.mod_lt _ (by decide)) s0 s1, rol_eq _ _ (Nat.mod_lt _ (by decide)) t0 t1,
    show (0x400 : Nat) = 2 ^ 10 from rfl, rol_eq _ _ hc (by decide) (by decide),
    rol_eq _ _ hc2 (by decide) (by decide)]
  rfl

theorem loop_eq (X : Nat → Nat) : ∀ k j l r, 80 - j = k → Bnd l → Bnd r →
    Rt.loop X j l r = Spec.lines X j l r ∧ Bnd (Spec.lines X j l r).1 ∧ Bnd (Spec.lines X j l r).2 := by
  intro k
  induction k with
  | zero =>
    intro j l r hk hl hr
    rw [Rt.loop, Spec.lines, if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, hl, hr⟩
  | succ k ih =>
    intro j l r hk hl hr
    rw [Rt.loop, Spec.lines, if_pos (by omega), if_pos (by omega)]
    simp only
    rw [step_eq X j (by omega) l r hl hr]
    exact ih (j + 1) _ _ (by omega) (stepL_bnd X j l hl) (stepR_bnd X j r hr)

theorem compress_eq (X : Nat → Nat) (h : St) (hh : Bnd h) :
    Rt.compress X h = Spec.compress X h ∧ Bnd (Spec.compress X h) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold Rt.compress Spec.compress
  simp only
  rw [(loop_eq X _ 0 _ _ rfl hh hh).1]
  generalize Spec.lines X 0 _ _ = p
  obtain ⟨⟨a, b, c, d, e⟩, ⟨a2, b2, c2, d2, e2⟩⟩ := p
  simp only
  refine ⟨?_, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  simp only [Prod.mk.injEq]
  omega

theorem zeros_eq : ∀ k (m : List Nat), (120 - m.length % 64) % 64 = k →
    Rt.zeros m = m ++ List.replicate ((120 - m.length % 64) % 64) 0 := by
  intro k
  induction k with
  | zero =>
    intro m hk
    rw [Rt.zeros, if_pos (by omega), hk]; simp
  | succ k ih =>
    intro m hk
    rw [Rt.zeros, if_neg (by omega), ih (m ++ [0]) (by simp only [List.length_append, List.length_singleton]; omega)]
    simp only [List.length_append, List.length_singleton, List.append_assoc]
    congr 1
    rw [show (120 - (m.length + 1) % 64) % 64 = k by omega, hk, List.replicate_succ]
    rfl

theorem lenBytes_eq : ∀ n k bits, 8 - k = n → k ≤ 8 →
    Rt.lenBytes bits k = (List.range n).map (fun i => bits / 256 ^ i % 256) := by
  intro n
  induction n with
  | zero =>
    intro k bits hn hk
    rw [Rt.lenBytes, if_neg (by omega)]; rfl
  | succ n ih =>
    intro k bits hn hk
    rw [Rt.lenBytes, if_pos (by omega), ih (k + 1) _ (by omega) (by omega), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [Nat.pow_zero, Nat.div_one, Function.comp_def, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem push4_gen : ∀ n q v, 4 - q = n → q ≤ 4 →
    Rt.push4 v q = (List.range n).map (fun i => v / 256 ^ i % 256) := by
  intro n
  induction n with
  | zero =>
    intro q v hn hq
    rw [Rt.push4, if_neg (by omega)]; rfl
  | succ n ih =>
    intro q v hn hq
    rw [Rt.push4, if_pos (by omega), ih (q + 1) _ (by omega) (by omega), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [Nat.pow_zero, Nat.div_one, Function.comp_def, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem push4_eq (v : Nat) : Rt.push4 v 0 = Spec.leBytes v := push4_gen 4 0 v rfl (by decide)

theorem padded_eq (msg : List Nat) : Rt.padded msg = Spec.pad msg := by
  unfold Rt.padded Spec.pad
  rw [zeros_eq _ _ rfl, lenBytes_eq 8 0 _ rfl (by decide)]
  simp only [List.length_append, List.length_singleton, List.append_assoc]
  rw [show (120 - (msg.length + 1) % 64) % 64 = (119 - msg.length % 64) % 64 by omega]
  congr 3
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl, MemoryProof.keep _ _ _ hk, Nat.mul_comm]

theorem iv_bnd : Bnd Spec.IV := by unfold Bnd Spec.IV; decide

theorem blocks_eq (m : List Nat) : ∀ k off h, m.length - off ≤ k → Bnd h →
    Rt.blocks m off h = Spec.blocks m off h := by
  intro k
  induction k with
  | zero =>
    intro off h hk hh
    rw [Rt.blocks, Spec.blocks, if_neg (by omega), if_neg (by omega)]
  | succ k ih =>
    intro off h hk hh
    by_cases ho' : m.length ≤ off
    · rw [Rt.blocks, Spec.blocks, if_neg (by omega), if_neg (by omega)]
    have ho : off < m.length := by omega
    rw [Rt.blocks, Spec.blocks, if_pos ho, if_pos ho]
    simp only
    have hx : (fun w => m.getD (off + 4 * w) 0 + m.getD (off + 4 * w + 1) 0 * 0x100 +
        m.getD (off + 4 * w + 2) 0 * 0x10000 + m.getD (off + 4 * w + 3) 0 * 0x1000000) = Spec.word m off := rfl
    rw [hx, (compress_eq _ h hh).1]
    exact ih (off + 64) _ (by omega) (compress_eq _ h hh).2

/-- ripemd160 is RIPEMD-160 of the input, as the EVM's 32-byte word:
12 zero bytes, then the digest. -/
theorem ripemd160_eq (msg : List Nat) : Rt.ripemd160 msg = Spec.ripemd160 msg := by
  unfold Rt.ripemd160 Spec.ripemd160
  rw [padded_eq, show ((0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0) : St) = Spec.IV from rfl,
    blocks_eq _ _ 0 _ (Nat.le_refl _) iv_bnd]
  simp only [push4_eq]

end Hyperdrive.PrecompileProof.Ripemd
