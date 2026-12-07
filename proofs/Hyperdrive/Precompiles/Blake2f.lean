import Hyperdrive.Memory

/-!
# blake2f (precompile 0x09) is EIP-152's F

`runtime/rt/blake2f.cairo` implements BLAKE2b's compression function F
(RFC 7693, section 3.2) for EIP-152: 213 bytes of input (rounds as 4
big-endian bytes, h as 8 little-endian u64 words, m as 16, t as 2, the
final flag as one byte), 64 bytes of output (h', little-endian words).

`Spec` follows the RFC: the mixing function G updates a working vector
`v` in place (section 3.1), F runs `rounds` rounds of 8 G's with message
schedule SIGMA[i mod 10] and xors the halves into h (section 3.2). `Rt`
transcribes the Cairo: G on four locals with rotations as one product
split at bit 64, the sixteen locals updated four at a time, the row of
SIGMA tracked as a counter, input and output words through
`u128_byte_reverse` of 16-byte windows.

Trusted: corelib's `u128_byte_reverse` reverses the 16 bytes of a u128
(`Rt.rev`; already trusted by the keccak proof). The input is a `Bytes`
value with chunk function `c` (`Chunked c`); `chunk_at` is
`MemoryProof.Rt.chunkAt`.
-/

set_option linter.unusedSimpArgs false

namespace Hyperdrive.PrecompileProof.Blake2f

open Hyperdrive.MemoryProof (be be_split be_shift be_congr be_digits byteOf Chunked chunkAt_digit chunkAt_lt digit
  byteOf_eq two128)

abbrev M64 : Nat := 2 ^ 64

/-- Little-endian value of the n bytes of f at a. -/
def le (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f a + 256 * le f (a + 1) n

def upd (v : Nat → Nat) (i x : Nat) : Nat → Nat := fun j => if j = i then x else v j

/-! ## RFC 7693 and EIP-152 -/
namespace Spec

/-- Right rotation of a 64-bit word (RFC 7693, 2.3: `x >>> n`). -/
def rotr (x n : Nat) : Nat := (x >>> n) ||| ((x <<< (64 - n)) % 2 ^ 64)

/-- G (RFC 7693, 3.1), on the working vector, R1..R4 = 32, 24, 16, 63. -/
def G (v : Nat → Nat) (a b c d x y : Nat) : Nat → Nat :=
  let v := upd v a ((v a + v b + x) % 2 ^ 64)
  let v := upd v d (rotr (v d ^^^ v a) 32)
  let v := upd v c ((v c + v d) % 2 ^ 64)
  let v := upd v b (rotr (v b ^^^ v c) 24)
  let v := upd v a ((v a + v b + y) % 2 ^ 64)
  let v := upd v d (rotr (v d ^^^ v a) 16)
  let v := upd v c ((v c + v d) % 2 ^ 64)
  upd v b (rotr (v b ^^^ v c) 63)

/-- SIGMA (RFC 7693, 2.7). -/
def SIGMA : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

def sigma (r j : Nat) : Nat := (SIGMA.getD r []).getD j 0

/-- Round i of F (RFC 7693, 3.2). -/
def round (m : Nat → Nat) (i : Nat) (v : Nat → Nat) : Nat → Nat :=
  let s := sigma (i % 10)
  let v := G v 0 4 8 12 (m (s 0)) (m (s 1))
  let v := G v 1 5 9 13 (m (s 2)) (m (s 3))
  let v := G v 2 6 10 14 (m (s 4)) (m (s 5))
  let v := G v 3 7 11 15 (m (s 6)) (m (s 7))
  let v := G v 0 5 10 15 (m (s 8)) (m (s 9))
  let v := G v 1 6 11 12 (m (s 10)) (m (s 11))
  let v := G v 2 7 8 13 (m (s 12)) (m (s 13))
  G v 3 4 9 14 (m (s 14)) (m (s 15))

/-- `FOR i = 0 TO rounds - 1`. -/
def loop (m : Nat → Nat) (rounds i : Nat) (v : Nat → Nat) : Nat → Nat :=
  if i < rounds then loop m rounds (i + 1) (round m i v) else v
termination_by rounds - i

/-- The IV (RFC 7693, 2.6). -/
def IV : List Nat := [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- F's initial working vector: h, the IV, t xored into v[12], v[13], and
v[14] inverted for the final block. -/
def init (h : Nat → Nat) (t0 t1 : Nat) (f : Bool) : Nat → Nat :=
  let v : Nat → Nat := fun i => if i < 8 then h i else if i < 16 then IV.getD (i - 8) 0 else 0
  let v := upd v 12 (v 12 ^^^ t0)
  let v := upd v 13 (v 13 ^^^ t1)
  if f then upd v 14 (v 14 ^^^ (2 ^ 64 - 1)) else v

/-- F(h, m, t, f) with `rounds` rounds (EIP-152): the new state h'. -/
def F (rounds : Nat) (h m : Nat → Nat) (t0 t1 : Nat) (f : Bool) : Nat → Nat :=
  let v := loop m rounds 0 (init h t0 t1 f)
  fun i => h i ^^^ v i ^^^ v (i + 8)

/-- EIP-152: input of exactly 213 bytes with final flag 0 or 1, else the
precompile fails; output h' as 64 bytes, each word little-endian. -/
def blake2f (inp : Nat → Nat) (len : Nat) : Option (List Nat) :=
  if len ≠ 213 then none else
  if 1 < inp 212 then none else
  let rounds := be inp 0 4
  let h := fun i => le inp (4 + 8 * i) 8
  let m := fun i => le inp (68 + 8 * i) 8
  let h' := F rounds h m (le inp 196 8) (le inp 204 8) (inp 212 = 1)
  some ((List.range 64).map (fun k => h' (k / 8) / 256 ^ (k % 8) % 256))

end Spec

/-! ## The runtime, transcribed -/
namespace Rt

/-- `rotr(x, m)`: x * m split at bit 64, halves added. -/
def rotr (x m : Nat) : Nat := x * m / 2 ^ 64 + x * m % 2 ^ 64

/-- `g`: wrapping adds, rotations by 2^32, 2^40, 2^48, 2 (>>> 32, 24, 16, 63). -/
def g (a b c d x y : Nat) : Nat × Nat × Nat × Nat :=
  let a := ((a + b) % 2 ^ 64 + x) % 2 ^ 64
  let d := rotr (d ^^^ a) 0x100000000
  let c := (c + d) % 2 ^ 64
  let b := rotr (b ^^^ c) 0x10000000000
  let a := ((a + b) % 2 ^ 64 + y) % 2 ^ 64
  let d := rotr (d ^^^ a) 0x1000000000000
  let c := (c + d) % 2 ^ 64
  let b := rotr (b ^^^ c) 2
  (a, b, c, d)

/-- `let (a, b, c, d) = g(vi, vj, vk, vl, x, y); vi = a; vj = b; vk = c; vl = d;`
on the sixteen locals. -/
def step (v : Nat → Nat) (i j k l x y : Nat) : Nat → Nat :=
  let r := g (v i) (v j) (v k) (v l) x y
  upd (upd (upd (upd v i r.1) j r.2.1) k r.2.2.1) l r.2.2.2

/-- `sigma()`, the flat table. -/
def sg : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3,
  11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4,
  7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8,
  9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13,
  2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9,
  12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11,
  13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10,
  6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5,
  10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]

/-- One pass of `while r < rounds`: `s = sg.slice(16 * row, 16)`. -/
def round (m : Nat → Nat) (row : Nat) (v : Nat → Nat) : Nat → Nat :=
  let s := fun j => sg.getD (16 * row + j) 0
  let v := step v 0 4 8 12 (m (s 0)) (m (s 1))
  let v := step v 1 5 9 13 (m (s 2)) (m (s 3))
  let v := step v 2 6 10 14 (m (s 4)) (m (s 5))
  let v := step v 3 7 11 15 (m (s 6)) (m (s 7))
  let v := step v 0 5 10 15 (m (s 8)) (m (s 9))
  let v := step v 1 6 11 12 (m (s 10)) (m (s 11))
  let v := step v 2 7 8 13 (m (s 12)) (m (s 13))
  step v 3 4 9 14 (m (s 14)) (m (s 15))

/-- `while r < rounds { ...; r += 1; row = if row == 9 { 0 } else { row + 1 } }`. -/
def loop (m : Nat → Nat) (rounds r row : Nat) (v : Nat → Nat) : Nat → Nat :=
  if r < rounds then loop m rounds (r + 1) (if row = 9 then 0 else row + 1) (round m row v) else v
termination_by rounds - r

/-- `u128_byte_reverse` (trusted corelib): byte p of the result is byte
15 - p of x. -/
def rev (x : Nat) : Nat := le (fun p => x / 256 ^ (15 - p) % 256) 0 16

/-- `le_pair(input, off)`: (lo, hi) of the reversed window at off. -/
def le_pair (c : Nat → Nat) (off : Nat) : Nat × Nat :=
  let w := rev (MemoryProof.Rt.chunkAt c off)
  (w % 2 ^ 64, w / 2 ^ 64)

/-- `le_chunk(a, b)`. -/
def le_chunk (a b : Nat) : Nat := rev (a + b * 2 ^ 64)

/-- The sixteen locals before the rounds loop. -/
def init (h : Nat → Nat) (t : Nat × Nat) (f : Nat) : Nat → Nat := fun i =>
    if i < 8 then h i
    else if i = 8 then 0x6a09e667f3bcc908 else if i = 9 then 0xbb67ae8584caa73b
    else if i = 10 then 0x3c6ef372fe94f82b else if i = 11 then 0xa54ff53a5f1d36f1
    else if i = 12 then 0x510e527fade682d1 ^^^ t.1 else if i = 13 then 0x9b05688c2b3e6c1f ^^^ t.2
    else if i = 14 then (if f = 1 then 2 ^ 64 - 1 - 0x1f83d9abfb41bd6b else 0x1f83d9abfb41bd6b)
    else if i = 15 then 0x5be0cd19137e2179 else 0

/-- `blake2f(input)`: the output chunks (four, pushed whole), or none. -/
def blake2f (c : Nat → Nat) (len : Nat) : Option (Nat → Nat) :=
  if len ≠ 213 then none else
  let f := byteOf c 212
  if 1 < f then none else
  let rounds := MemoryProof.Rt.chunkAt c 0 / 0x1000000000000000000000000
  -- h0..h7: le_pair at 4, 20, 36, 52; m: le_pair at 68 + 16 k, appended (a, b)
  let h := fun i => let p := le_pair c (4 + 16 * (i / 2)); if i % 2 = 0 then p.1 else p.2
  let m := fun j => let p := le_pair c (68 + 16 * (j / 2)); if j % 2 = 0 then p.1 else p.2
  let v := loop m rounds 0 0 (init h (le_pair c 196) f)
  some (fun q => if q < 4 then le_chunk (h (2 * q) ^^^ v (2 * q) ^^^ v (2 * q + 8))
    (h (2 * q + 1) ^^^ v (2 * q + 1) ^^^ v (2 * q + 9)) else 0)

end Rt

/-! ## Rotations and G -/

theorem rotr_eq (x n : Nat) (hx : x < 2 ^ 64) (hn : 0 < n) (hn' : n < 64) :
    Rt.rotr x (2 ^ (64 - n)) = Spec.rotr x n := by
  unfold Rt.rotr Spec.rotr
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have hd : x * 2 ^ (64 - n) / 2 ^ 64 = x / 2 ^ n := by
    rw [e, Nat.mul_comm x, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  have hm : x * 2 ^ (64 - n) % 2 ^ 64 = x % 2 ^ n * 2 ^ (64 - n) := by
    rw [e, Nat.mul_comm (2 ^ (64 - n)), Nat.mul_mod_mul_right]
  have hlt : x / 2 ^ n < 2 ^ (64 - n) := by
    apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, show n + (64 - n) = 64 by omega]; exact hx
  rw [hd, hm, Nat.add_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.or_comm]

theorem spec_rotr_lt (x n : Nat) (hx : x < 2 ^ 64) : Spec.rotr x n < 2 ^ 64 := by
  unfold Spec.rotr
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- G on four values, as the RFC computes it. -/
def g4 (a b c d x y : Nat) : Nat × Nat × Nat × Nat :=
  let a := (a + b + x) % 2 ^ 64
  let d := Spec.rotr (d ^^^ a) 32
  let c := (c + d) % 2 ^ 64
  let b := Spec.rotr (b ^^^ c) 24
  let a := (a + b + y) % 2 ^ 64
  let d := Spec.rotr (d ^^^ a) 16
  let c := (c + d) % 2 ^ 64
  let b := Spec.rotr (b ^^^ c) 63
  (a, b, c, d)

theorem r32 (x : Nat) (hx : x < 2 ^ 64) : Rt.rotr x 0x100000000 = Spec.rotr x 32 :=
  rotr_eq x 32 hx (by decide) (by decide)
theorem r24 (x : Nat) (hx : x < 2 ^ 64) : Rt.rotr x 0x10000000000 = Spec.rotr x 24 :=
  rotr_eq x 24 hx (by decide) (by decide)
theorem r16 (x : Nat) (hx : x < 2 ^ 64) : Rt.rotr x 0x1000000000000 = Spec.rotr x 16 :=
  rotr_eq x 16 hx (by decide) (by decide)
theorem r63 (x : Nat) (hx : x < 2 ^ 64) : Rt.rotr x 2 = Spec.rotr x 63 :=
  rotr_eq x 63 hx (by decide) (by decide)

theorem g_eq (a b c d x y : Nat) (hb : b < 2 ^ 64) (hd : d < 2 ^ 64) :
    Rt.g a b c d x y = g4 a b c d x y := by
  unfold Rt.g g4
  simp only
  have m : ∀ p q r : Nat, ((p + q) % 2 ^ 64 + r) % 2 ^ 64 = (p + q + r) % 2 ^ 64 := by
    intro p q r; omega
  have ml : ∀ z : Nat, z % 2 ^ 64 < 2 ^ 64 := fun z => Nat.mod_lt _ (by decide)
  simp only [m a b x]
  generalize hA : (a + b + x) % 2 ^ 64 = a1
  have ha1 : a1 < 2 ^ 64 := hA ▸ ml _
  simp only [r32 _ (Nat.xor_lt_two_pow hd ha1)]
  generalize hD : Spec.rotr (d ^^^ a1) 32 = d1
  have hd1 : d1 < 2 ^ 64 := hD ▸ spec_rotr_lt _ _ (Nat.xor_lt_two_pow hd ha1)
  generalize hC : (c + d1) % 2 ^ 64 = c1
  have hc1 : c1 < 2 ^ 64 := hC ▸ ml _
  simp only [r24 _ (Nat.xor_lt_two_pow hb hc1)]
  generalize hB : Spec.rotr (b ^^^ c1) 24 = b1
  have hb1 : b1 < 2 ^ 64 := hB ▸ spec_rotr_lt _ _ (Nat.xor_lt_two_pow hb hc1)
  simp only [m a1 b1 y]
  generalize hA2 : (a1 + b1 + y) % 2 ^ 64 = a2
  have ha2 : a2 < 2 ^ 64 := hA2 ▸ ml _
  simp only [r16 _ (Nat.xor_lt_two_pow hd1 ha2)]
  generalize hD2 : Spec.rotr (d1 ^^^ a2) 16 = d2
  generalize hC2 : (c1 + d2) % 2 ^ 64 = c2
  have hc2 : c2 < 2 ^ 64 := hC2 ▸ ml _
  simp only [r63 _ (Nat.xor_lt_two_pow hb1 hc2)]

/-! ## The working vector -/

def Bounded (v : Nat → Nat) : Prop := ∀ i, v i < 2 ^ 64

theorem upd_bounded (v : Nat → Nat) (i x : Nat) (hv : Bounded v) (hx : x < 2 ^ 64) : Bounded (upd v i x) := by
  intro j; unfold upd; split
  · exact hx
  · exact hv j

theorem upd_lt (v : Nat → Nat) (i x j : Nat) (hv : Bounded v) (hx : x < 2 ^ 64) : upd v i x j < 2 ^ 64 :=
  upd_bounded v i x hv hx j

theorem G_bounded (v : Nat → Nat) (a b c d x y : Nat) (hv : Bounded v) : Bounded (Spec.G v a b c d x y) := by
  unfold Spec.G
  simp only
  repeat' (first
    | exact hv
    | apply upd_bounded
    | apply upd_lt
    | apply spec_rotr_lt
    | apply Nat.xor_lt_two_pow
    | exact Nat.mod_lt _ (by decide)
    | exact hv _)

/-- The RFC's in-place G is the runtime's G on four locals, written back. -/
theorem G_eq (v : Nat → Nat) (a b c d x y : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hv : Bounded v) :
    Spec.G v a b c d x y = Rt.step v a b c d x y := by
  unfold Rt.step
  rw [g_eq _ _ _ _ _ _ (hv b) (hv d)]
  unfold Spec.G g4
  funext j
  simp only [upd, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
    if_true, if_false]
  by_cases j1 : j = d
  · subst j1; simp [had, hbd, hcd, had.symm, hbd.symm, hcd.symm]
  · by_cases j2 : j = c
    · subst j2; simp [j1, hac, hbc, hac.symm, hbc.symm, hcd]
    · by_cases j3 : j = b
      · subst j3; simp [j1, j2, hab, hab.symm]
      · by_cases j4 : j = a
        · subst j4; simp [j1, j2, j3]
        · simp [j1, j2, j3, j4]

theorem step_bounded (v : Nat → Nat) (a b c d x y : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hv : Bounded v) :
    Bounded (Rt.step v a b c d x y) := by
  rw [← G_eq v a b c d x y hab hac had hbc hbd hcd hv]
  exact G_bounded v a b c d x y hv

theorem sigma_eq : ∀ r, r < 10 → ∀ j, j < 16 → Spec.sigma r j = Rt.sg.getD (16 * r + j) 0 := by decide

theorem round_bounded (m : Nat → Nat) (i : Nat) (v : Nat → Nat) (hv : Bounded v) : Bounded (Spec.round m i v) := by
  unfold Spec.round
  simp only
  repeat' (first | exact hv | apply G_bounded)

theorem round_eq (m : Nat → Nat) (i : Nat) (v : Nat → Nat) (hv : Bounded v) :
    Spec.round m i v = Rt.round m (i % 10) v := by
  unfold Spec.round Rt.round
  simp only
  have hr : i % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [sigma_eq _ hr 0 (by decide), sigma_eq _ hr 1 (by decide), sigma_eq _ hr 2 (by decide),
    sigma_eq _ hr 3 (by decide), sigma_eq _ hr 4 (by decide), sigma_eq _ hr 5 (by decide),
    sigma_eq _ hr 6 (by decide), sigma_eq _ hr 7 (by decide), sigma_eq _ hr 8 (by decide),
    sigma_eq _ hr 9 (by decide), sigma_eq _ hr 10 (by decide), sigma_eq _ hr 11 (by decide),
    sigma_eq _ hr 12 (by decide), sigma_eq _ hr 13 (by decide), sigma_eq _ hr 14 (by decide),
    sigma_eq _ hr 15 (by decide)]
  generalize Rt.sg.getD (16 * (i % 10) + 0) 0 = s0
  rw [G_eq v 0 4 8 12 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv]
  have h1 := step_bounded v 0 4 8 12 (m s0) (m (Rt.sg.getD (16 * (i % 10) + 1) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv
  generalize Rt.step v 0 4 8 12 _ _ = v1 at *
  rw [G_eq v1 1 5 9 13 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1]
  have h2 := step_bounded v1 1 5 9 13 (m (Rt.sg.getD (16 * (i % 10) + 2) 0)) (m (Rt.sg.getD (16 * (i % 10) + 3) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  generalize Rt.step v1 1 5 9 13 _ _ = v2 at *
  rw [G_eq v2 2 6 10 14 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2]
  have h3 := step_bounded v2 2 6 10 14 (m (Rt.sg.getD (16 * (i % 10) + 4) 0)) (m (Rt.sg.getD (16 * (i % 10) + 5) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  generalize Rt.step v2 2 6 10 14 _ _ = v3 at *
  rw [G_eq v3 3 7 11 15 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3]
  have h4 := step_bounded v3 3 7 11 15 (m (Rt.sg.getD (16 * (i % 10) + 6) 0)) (m (Rt.sg.getD (16 * (i % 10) + 7) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  generalize Rt.step v3 3 7 11 15 _ _ = v4 at *
  rw [G_eq v4 0 5 10 15 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4]
  have h5 := step_bounded v4 0 5 10 15 (m (Rt.sg.getD (16 * (i % 10) + 8) 0)) (m (Rt.sg.getD (16 * (i % 10) + 9) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  generalize Rt.step v4 0 5 10 15 _ _ = v5 at *
  rw [G_eq v5 1 6 11 12 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5]
  have h6 := step_bounded v5 1 6 11 12 (m (Rt.sg.getD (16 * (i % 10) + 10) 0)) (m (Rt.sg.getD (16 * (i % 10) + 11) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  generalize Rt.step v5 1 6 11 12 _ _ = v6 at *
  rw [G_eq v6 2 7 8 13 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6]
  have h7 := step_bounded v6 2 7 8 13 (m (Rt.sg.getD (16 * (i % 10) + 12) 0)) (m (Rt.sg.getD (16 * (i % 10) + 13) 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  generalize Rt.step v6 2 7 8 13 _ _ = v7 at *
  rw [G_eq v7 3 4 9 14 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h7]

/-- F's rounds loop is the runtime's, whose row counter is i mod 10. -/
theorem loop_eq (m : Nat → Nat) (rounds : Nat) :
    ∀ k i v, rounds - i = k → Bounded v → Spec.loop m rounds i v = Rt.loop m rounds i (i % 10) v := by
  intro k
  induction k with
  | zero =>
    intro i v hk hv
    rw [Spec.loop, Rt.loop, if_neg (by omega), if_neg (by omega)]
  | succ k ih =>
    intro i v hk hv
    rw [Spec.loop, Rt.loop, if_pos (by omega), if_pos (by omega), round_eq m i v hv,
      ih (i + 1) _ (by omega) (round_eq m i v hv ▸ round_bounded m i v hv)]
    congr 1
    split <;> omega

theorem loop_bounded (m : Nat → Nat) (rounds : Nat) :
    ∀ k i v, rounds - i = k → Bounded v → Bounded (Spec.loop m rounds i v) := by
  intro k
  induction k with
  | zero =>
    intro i v hk hv
    rw [Spec.loop, if_neg (by omega)]; exact hv
  | succ k ih =>
    intro i v hk hv
    rw [Spec.loop, if_pos (by omega)]
    exact ih (i + 1) _ (by omega) (round_bounded m i v hv)

/-! ## Bytes in and out -/

def Bytes (f : Nat → Nat) : Prop := ∀ i, f i < 256

theorem be_lt (f : Nat → Nat) (hf : Bytes f) (a n : Nat) : be f a n < 256 ^ n := by
  induction n with
  | zero => simp [be]
  | succ n ih =>
    simp only [be, Nat.pow_succ]
    have := hf (a + n)
    calc be f a n * 256 + f (a + n) < be f a n * 256 + 256 := by omega
      _ = (be f a n + 1) * 256 := by rw [Nat.succ_mul]
      _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right _ ih

theorem le_lt (f : Nat → Nat) (hf : Bytes f) (a n : Nat) : le f a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [le]
  | succ n ih =>
    simp only [le, Nat.pow_succ]
    have := hf a
    have := ih (a + 1)
    omega

theorem le_split (f : Nat → Nat) (a n k : Nat) : le f a (n + k) = le f a n + 256 ^ n * le f (a + n) k := by
  induction n generalizing a with
  | zero => simp [le]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [le, ih (a + 1), Nat.pow_succ, show a + 1 + n = a + (n + 1) by omega]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ n), Nat.add_assoc]

theorem le_digit (f : Nat → Nat) (hf : Bytes f) (a n p : Nat) (hp : p < n) : le f a n / 256 ^ p % 256 = f (a + p) := by
  induction p generalizing a n with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [le, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    have := hf a
    omega
  | succ p ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [le]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have := hf a
    rw [show (f a + 256 * le f (a + 1) n) / 256 = le f (a + 1) n by omega, ih (a + 1) n (by omega)]
    congr 1; omega

theorem le_congr (f g : Nat → Nat) (a b n : Nat) (h : ∀ j, j < n → f (a + j) = g (b + j)) : le f a n = le g b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [le]
    rw [show f a = g b by simpa using h 0 (by omega), ih (a + 1) (b + 1) (fun j hj => by
      have := h (j + 1) (by omega); rwa [show a + (j + 1) = a + 1 + j by omega, show b + (j + 1) = b + 1 + j by omega] at this)]

theorem be_digit (f : Nat → Nat) (hf : Bytes f) (a n p : Nat) (hp : p < n) :
    be f a n / 256 ^ (n - 1 - p) % 256 = f (a + p) := by
  have e : n = (p + 1) + (n - 1 - p) := by omega
  have sp := be_split f a (p + 1) (n - 1 - p)
  rw [← e] at sp
  rw [sp]
  have hb := be_lt f hf (a + (p + 1)) (n - 1 - p)
  have hq : 0 < 256 ^ (n - 1 - p) := Nat.pow_pos (by decide)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, Nat.zero_add]
  simp only [be]
  have := hf (a + p)
  omega

/-- `chunk_at` is the 16 bytes at off, big-endian. -/
theorem chunkAt_be (c : Nat → Nat) (hc : Chunked c) (off : Nat) :
    MemoryProof.Rt.chunkAt c off = be (byteOf c) off 16 := by
  have hx := chunkAt_lt c hc off
  rw [two128] at hx
  have e := be_digits (MemoryProof.Rt.chunkAt c off) 16 0 16 (by omega)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx] at e
  have sh := be_shift (byteOf c) off 0 16
  rw [Nat.add_zero] at sh
  rw [← e, sh]
  apply be_congr
  intro j _ hj
  have := chunkAt_digit c hc off j (by omega)
  unfold digit at this
  rw [show 16 - 1 - j = 15 - j by omega, this]

theorem byteOf_lt (c : Nat → Nat) : Bytes (byteOf c) := fun _ => Nat.mod_lt _ (by decide)

theorem rev_be (f : Nat → Nat) (hf : Bytes f) (a : Nat) : Rt.rev (be f a 16) = le f a 16 := by
  unfold Rt.rev
  apply le_congr
  intro j hj
  have := be_digit f hf a 16 j hj
  rw [show 16 - 1 - j = 15 - j by omega] at this
  simpa using this

theorem le_pair_eq (c : Nat → Nat) (hc : Chunked c) (off : Nat) :
    Rt.le_pair c off = (le (byteOf c) off 8, le (byteOf c) (off + 8) 8) := by
  unfold Rt.le_pair
  simp only
  rw [chunkAt_be c hc, rev_be _ (byteOf_lt c), show (16 : Nat) = 8 + 8 from rfl, le_split]
  have h1 := le_lt _ (byteOf_lt c) off 8
  have h2 := le_lt _ (byteOf_lt c) (off + 8) 8
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 from rfl] at h1 h2 ⊢
  rw [Prod.mk.injEq]
  constructor <;> omega

theorem rounds_eq (c : Nat → Nat) (hc : Chunked c) :
    MemoryProof.Rt.chunkAt c 0 / 0x1000000000000000000000000 = be (byteOf c) 0 4 := by
  rw [chunkAt_be c hc, show (16 : Nat) = 4 + 12 from rfl, be_split]
  have := be_lt _ (byteOf_lt c) (0 + 4) 12
  simp only [show (256 : Nat) ^ 12 = 0x1000000000000000000000000 from rfl] at *
  omega

/-- Byte p of `le_chunk(a, b)`: the little-endian bytes of a, then of b. -/
theorem le_chunk_byte (a b p : Nat) (ha : a < 2 ^ 64) (hp : p < 16) :
    Rt.le_chunk a b / 256 ^ (15 - p) % 256 = if p < 8 then a / 256 ^ p % 256 else b / 256 ^ (p - 8) % 256 := by
  unfold Rt.le_chunk Rt.rev
  rw [le_digit _ (fun _ => Nat.mod_lt _ (by decide)) 0 16 _ (by omega)]
  simp only [Nat.zero_add, show 15 - (15 - p) = p by omega]
  have e : (2 : Nat) ^ 64 = 256 ^ 8 := rfl
  rw [e] at ha ⊢
  split
  · rename_i h
    have k : (256 : Nat) ^ 8 = 256 ^ p * (256 * 256 ^ (7 - p)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [k, ← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_left_comm b 256, Nat.add_mul_mod_self_left]
  · rename_i h
    have k : (256 : Nat) ^ p = 256 ^ 8 * 256 ^ (p - 8) := by rw [← Nat.pow_add]; congr 1; omega
    rw [k, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha,
      Nat.zero_add]

/-! ## The precompile -/

/-- The runtime's sixteen initial locals are the RFC's initial working vector. -/
theorem init_eq (h : Nat → Nat) (t0 t1 f : Nat) :
    Rt.init h (t0, t1) f = Spec.init h t0 t1 (decide (f = 1)) := by
  funext i
  have nf : (0x1f83d9abfb41bd6b : Nat) ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - 0x1f83d9abfb41bd6b := by decide
  unfold Rt.init Spec.init
  by_cases hi : i < 8
  · by_cases f1 : f = 1 <;>
      simp [upd, f1, hi, show i ≠ 14 by omega, show i ≠ 13 by omega, show i ≠ 12 by omega]
  · rcases (show i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ 16 ≤ i by omega) with
        r | r | r | r | r | r | r | r | r
    all_goals first
      | (subst r; by_cases f1 : f = 1 <;> simp [upd, Spec.IV, nf, f1])
      | (by_cases f1 : f = 1 <;> simp [upd, f1, hi, show ¬ i < 16 by omega, show i ≠ 8 by omega,
          show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega,
          show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega])

theorem init_bounded (h : Nat → Nat) (t0 t1 : Nat) (f : Bool) (hh : ∀ i, h i < 2 ^ 64)
    (h0 : t0 < 2 ^ 64) (h1 : t1 < 2 ^ 64) : Bounded (Spec.init h t0 t1 f) := by
  intro i
  unfold Spec.init
  simp only
  have iv : ∀ j, Spec.IV.getD j 0 < 2 ^ 64 := by
    intro j
    rcases (show j < 8 ∨ 8 ≤ j by omega) with r | r
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        r | r | r | r | r | r | r | r <;> (subst r; decide)
    · simp [Spec.IV, List.getD, r]
  have base : Bounded (fun i => if i < 8 then h i else if i < 16 then Spec.IV.getD (i - 8) 0 else 0) := by
    intro j; dsimp only; split
    · exact hh j
    · split
      · exact iv _
      · decide
  have b2 := upd_bounded _ 13 _ (upd_bounded _ 12 _ base (Nat.xor_lt_two_pow (base 12) h0))
    (Nat.xor_lt_two_pow (upd_bounded _ 12 _ base (Nat.xor_lt_two_pow (base 12) h0) 13) h1)
  split
  · exact upd_bounded _ 14 _ b2 (Nat.xor_lt_two_pow (b2 14) (by decide)) i
  · exact b2 i

theorem le_pair_h (c : Nat → Nat) (hc : Chunked c) (base i : Nat) :
    (if i % 2 = 0 then (Rt.le_pair c (base + 16 * (i / 2))).1 else (Rt.le_pair c (base + 16 * (i / 2))).2) =
      le (byteOf c) (base + 8 * i) 8 := by
  simp only [le_pair_eq c hc]
  by_cases h : i % 2 = 0
  · rw [if_pos h, show base + 16 * (i / 2) = base + 8 * i by omega]
  · rw [if_neg h, show base + 16 * (i / 2) + 8 = base + 8 * i by omega]

/-- blake2f is EIP-152's: it fails exactly when the EIP says (length not
213, final flag above 1), and otherwise its 64 output bytes are the
little-endian words of F(h, m, t, f) with the input's round count. -/
theorem blake2f_eq (c : Nat → Nat) (hc : Chunked c) (len : Nat) :
    (Rt.blake2f c len).map (fun oc => (List.range 64).map (fun k => oc (k / 16) / 256 ^ (15 - k % 16) % 256)) =
      Spec.blake2f (byteOf c) len := by
  unfold Rt.blake2f Spec.blake2f
  by_cases hl : len ≠ 213
  · simp [hl]
  simp only [hl, ↓reduceIte]
  by_cases hf : 1 < byteOf c 212
  · simp [hf]
  simp only [hf, ↓reduceIte, Option.map_some]
  rw [rounds_eq c hc]
  simp only [le_pair_h c hc]
  have ht : Rt.le_pair c 196 = (le (byteOf c) 196 8, le (byteOf c) 204 8) := le_pair_eq c hc 196
  rw [ht, init_eq]
  unfold Spec.F
  simp only
  have h8 : ∀ a, le (byteOf c) a 8 < 2 ^ 64 := fun a => le_lt _ (byteOf_lt c) a 8
  have hb0 := init_bounded (fun i => le (byteOf c) (4 + 8 * i) 8) (le (byteOf c) 196 8) (le (byteOf c) 204 8)
    (decide (byteOf c 212 = 1)) (fun _ => h8 _) (h8 _) (h8 _)
  generalize Spec.init _ _ _ _ = v0 at *
  have hL := loop_eq (fun j => le (byteOf c) (68 + 8 * j) 8) (be (byteOf c) 0 4) _ 0 v0 rfl hb0
  have hB := loop_bounded (fun j => le (byteOf c) (68 + 8 * j) 8) (be (byteOf c) 0 4) _ 0 v0 rfl hb0
  rw [show (0 : Nat) % 10 = 0 from rfl] at hL
  rw [← hL]
  generalize Spec.loop _ _ 0 v0 = V at *
  apply congrArg some
  rw [List.map_inj_left]
  intro k hk
  simp only [List.mem_range] at hk
  have hq : k / 16 < 4 := by omega
  simp only [hq, ↓reduceIte]
  rw [le_chunk_byte _ _ _ (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h8 _) (hB _)) (hB _)) (Nat.mod_lt _ (by decide))]
  split
  · rename_i hp
    rw [show k / 8 = 2 * (k / 16) by omega, show k % 8 = k % 16 by omega]
  · rename_i hp
    rw [show k / 8 = 2 * (k / 16) + 1 by omega, show k % 8 = k % 16 - 8 by omega,
      show 2 * (k / 16) + 1 + 8 = 2 * (k / 16) + 9 by omega]

end Hyperdrive.PrecompileProof.Blake2f
