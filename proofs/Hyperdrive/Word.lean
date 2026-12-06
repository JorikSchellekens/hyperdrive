/-!
# Runtime word arithmetic is the EVM's

`runtime/rt/word.cairo` implements the EVM's 256-bit arithmetic builtins.
This file states each builtin as the Yellow Paper defines it (`Spec`), models
the Cairo algorithm line by line (`Rt`: `u256` values as naturals below
2^256, with the `low`/`high` split where the code uses it), and proves that
they agree on every input word.

The model is a transcription: Cairo's `u256` `wrapping_*` operations are
arithmetic mod 2^256, `/` and `%` are natural division, and a `u256` is
`high * 2^128 + low`. That transcription is what is trusted here.
-/

namespace Hyperdrive.WordProof

/-- 2^256 -/
abbrev W : Nat := 2 ^ 256

/-- Unfold `W` and casts so that `omega` sees literals. -/
macro "wnorm" : tactic =>
  `(tactic| (simp only [W, Int.natCast_pow] at *))

/-- Two's-complement reading of a word. -/
def toInt (x : Nat) : Int := if x < 2 ^ 255 then (x : Int) else (x : Int) - (W : Int)

/-- A signed value as a word (mod 2^256). -/
def ofInt (i : Int) : Nat := (i % (W : Int)).toNat

/-! ## The EVM (Yellow Paper, appendix H) -/
namespace Spec

def sub (x y : Nat) : Nat := ofInt ((x : Int) - y)
def sdiv (x y : Nat) : Nat := if y = 0 then 0 else ofInt (Int.tdiv (toInt x) (toInt y))
def smod (x y : Nat) : Nat := if y = 0 then 0 else ofInt (Int.tmod (toInt x) (toInt y))
def not (x : Nat) : Nat := W - 1 - x
def slt (x y : Nat) : Bool := decide (toInt x < toInt y)
def byte (i x : Nat) : Nat := if i < 32 then x / 2 ^ (8 * (31 - i)) % 256 else 0
def shl (s x : Nat) : Nat := if s < 256 then x * 2 ^ s % W else 0
def shr (s x : Nat) : Nat := if s < 256 then x / 2 ^ s else 0
/-- Arithmetic shift: floor division of the signed value. -/
def sar (s x : Nat) : Nat := ofInt (toInt x / ((2 : Int) ^ (min s 256)))
def addmod (x y n : Nat) : Nat := if n = 0 then 0 else (x + y) % n
def exp (x y : Nat) : Nat := x ^ y % W
/-- signextend(i, x): the low 8(i+1) bits of x read as a signed number. -/
def signextend (i x : Nat) : Nat :=
  if i ≥ 31 then x else
  let k := 8 * i + 8
  let low := x % 2 ^ k
  ofInt (if low < 2 ^ (k - 1) then (low : Int) else (low : Int) - (2 ^ k : Nat))

end Spec

/-! ## The runtime (rt/word.cairo), transcribed -/
namespace Rt

def wsub (x y : Nat) : Nat := (x + (W - y)) % W
/-- `x.high >= TOP` -/
def is_neg (x : Nat) : Bool := decide (x / 2 ^ 128 ≥ 2 ^ 127)
def neg (x : Nat) : Nat := wsub 0 x
def abs (x : Nat) : Nat := if is_neg x then neg x else x
/-- `u256 { low: MAX128 - x.low, high: MAX128 - x.high }` -/
def not (x : Nat) : Nat := (2 ^ 128 - 1 - x / 2 ^ 128) * 2 ^ 128 + (2 ^ 128 - 1 - x % 2 ^ 128)
/-- `is_zero`: the felt `x.low + x.high` (felts are integers mod
P = 2^251 + 17 * 2^192 + 1) tested against 0. -/
def is_zero (x : Nat) : Bool := decide ((x % 2 ^ 128 + x / 2 ^ 128) % (2 ^ 251 + 17 * 2 ^ 192 + 1) = 0)

def sdiv (x y : Nat) : Nat :=
  if y = 0 then 0 else
  let q := abs x / abs y
  if is_neg x != is_neg y then neg q else q

def smod (x y : Nat) : Nat :=
  if y = 0 then 0 else
  let r := abs x % abs y
  if is_neg x then neg r else r

def slt (x y : Nat) : Bool :=
  if is_neg x != is_neg y then is_neg x else decide (x < y)

/-- `shl` on the 128-bit halves (`pow2_128 s` is 2^s, Memory.lean). -/
def shl (s x : Nat) : Nat :=
  if s ≥ 256 then 0 else
  if s = 0 then x else
  let xh := x / 2 ^ 128
  let xl := x % 2 ^ 128
  if s ≥ 128 then
    (if s = 128 then xl * 2 ^ 128 else ((xl % 2 ^ (256 - s)) * 2 ^ (s - 128)) * 2 ^ 128)
  else
  let p := 2 ^ s
  let q := 2 ^ (128 - s)
  ((xh % q) * p + xl / q) * 2 ^ 128 + (xl % q) * p

/-- `shr` on the 128-bit halves. -/
def shr (s x : Nat) : Nat :=
  if s ≥ 256 then 0 else
  if s = 0 then x else
  let xh := x / 2 ^ 128
  let xl := x % 2 ^ 128
  if s ≥ 128 then xh / 2 ^ (s - 128) else
  let p := 2 ^ s
  let q := 2 ^ (128 - s)
  (xh / p) * 2 ^ 128 + (xl / p + (xh % p) * q)

def byte (i x : Nat) : Nat := if i ≥ 32 then 0 else shr (8 * (31 - i)) x % 256

def sar (s x : Nat) : Nat :=
  if is_neg x then (if s ≥ 256 then W - 1 else not (shr s (not x))) else shr s x

def addmod (x y n : Nat) : Nat :=
  if n = 0 then 0 else
  let a := x % n
  let c := y % n
  if a ≥ n - c then a - (n - c) else a + c

/-- The square-and-multiply loop of `exp`. -/
def expLoop (base e acc : Nat) : Nat :=
  if h : e = 0 then acc else
  let acc' := if e % 2 = 1 then acc * base % W else acc
  expLoop (base * base % W) (e / 2) acc'
termination_by e
decreasing_by omega

def exp (x y : Nat) : Nat := expLoop x y 1

def signextend (i x : Nat) : Nat :=
  if i ≥ 31 then x else
  let bit := 8 * i + 7
  let mask := wsub (2 ^ (bit + 1)) 1
  if (x / 2 ^ bit) &&& 1 = 1 then x ||| not mask else x &&& mask

end Rt

/-! ## Agreement -/

theorem not_eq (x : Nat) (hx : x < W) : Rt.not x = Spec.not x := by
  unfold Rt.not Spec.not
  wnorm
  omega

/-- The lowering's condition `!is_zero(c)` is `c != 0`: the halves' sum is
below 2^129 < P, so the felt never wraps to 0. -/
theorem is_zero_eq (x : Nat) (hx : x < W) : Rt.is_zero x = decide (x = 0) := by
  unfold Rt.is_zero
  wnorm
  have h : x % 2 ^ 128 + x / 2 ^ 128 < 2 ^ 251 + 17 * 2 ^ 192 + 1 := by omega
  rw [Nat.mod_eq_of_lt h]
  simp only [decide_eq_decide]
  omega

theorem is_neg_iff (x : Nat) (hx : x < W) : Rt.is_neg x = true ↔ 2 ^ 255 ≤ x := by
  unfold Rt.is_neg
  simp only [decide_eq_true_eq]
  wnorm
  omega

theorem sub_eq (x y : Nat) (hx : x < W) (hy : y < W) : Rt.wsub x y = Spec.sub x y := by
  unfold Rt.wsub Spec.sub ofInt
  wnorm
  omega

theorem shr_val (s x : Nat) : Rt.shr s x = if s ≥ 256 then 0 else x / 2 ^ s := by
  unfold Rt.shr
  split
  · rfl
  · rename_i hs
    split
    · rename_i s0; subst s0; simp
    · rename_i s0
      dsimp only
      split
      · rename_i big
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' big]
      · rename_i small
        have pq : (2 : Nat) ^ 128 = 2 ^ s * 2 ^ (128 - s) := by rw [← Nat.pow_add]; congr 1; omega
        have hp : 0 < 2 ^ s := Nat.two_pow_pos s
        have dx := Nat.div_add_mod x (2 ^ 128)
        have dh := Nat.div_add_mod (x / 2 ^ 128) (2 ^ s)
        generalize x / 2 ^ 128 = xh at *
        generalize x % 2 ^ 128 = xl at *
        generalize xh / 2 ^ s = a at *
        generalize xh % 2 ^ s = b at *
        rw [pq] at dx ⊢
        generalize 2 ^ s = P at *
        generalize 2 ^ (128 - s) = Q at *
        have e : x = xl + P * (a * (P * Q) + b * Q) := by subst dx dh; grind
        rw [e, Nat.add_mul_div_left _ _ hp]
        omega

theorem shl_val (s x : Nat) (hx : x < W) : Rt.shl s x = if s ≥ 256 then 0 else x * 2 ^ s % W := by
  unfold Rt.shl
  split
  · rfl
  · rename_i hs
    split
    · rename_i s0; subst s0; simp only [Nat.pow_zero, Nat.mul_one]; wnorm; omega
    · rename_i s0
      dsimp only
      have dx := Nat.div_add_mod x (2 ^ 128)
      have hl : x % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
      split
      · rename_i big
        -- x * 2^s mod 2^256 = ((x * 2^t) mod 2^128) * 2^128 with t = s - 128,
        -- and (x * 2^t) mod 2^128 = (xl mod 2^(128 - t)) * 2^t
        have st : (2 : Nat) ^ s = 2 ^ (s - 128) * 2 ^ 128 := by
          rw [← Nat.pow_add, show s - 128 + 128 = s by omega]
        have hw : W = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
        have q : (2 : Nat) ^ 128 = 2 ^ (256 - s) * 2 ^ (s - 128) := by
          rw [← Nat.pow_add, show 256 - s + (s - 128) = 128 by omega]
        have m1 : x * 2 ^ s % W = x * 2 ^ (s - 128) % 2 ^ 128 * 2 ^ 128 := by
          rw [st, hw, ← Nat.mul_assoc, Nat.mul_mod_mul_right]
        have m2 : x * 2 ^ (s - 128) % 2 ^ 128 = x % 2 ^ 128 % 2 ^ (256 - s) * 2 ^ (s - 128) := by
          rw [← Nat.mod_mul_mod]
          generalize x % 2 ^ 128 = xl
          rw [q, Nat.mul_mod_mul_right]
        rw [m1, m2]
        split
        · rename_i s128
          subst s128
          simp
        · rfl
      · rename_i small
        have pq : (2 : Nat) ^ 128 = 2 ^ (128 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
        have hw : W = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
        have dh := Nat.div_add_mod (x / 2 ^ 128) (2 ^ (128 - s))
        have dl := Nat.div_add_mod (x % 2 ^ 128) (2 ^ (128 - s))
        have hq : 0 < 2 ^ (128 - s) := Nat.two_pow_pos _
        have hp : 0 < 2 ^ s := Nat.two_pow_pos _
        have f1 : x / 2 ^ 128 % 2 ^ (128 - s) < 2 ^ (128 - s) := Nat.mod_lt _ hq
        have d1 : x % 2 ^ 128 % 2 ^ (128 - s) < 2 ^ (128 - s) := Nat.mod_lt _ hq
        have c1 : x % 2 ^ 128 / 2 ^ (128 - s) < 2 ^ s := Nat.div_lt_of_lt_mul (by rw [← pq]; exact hl)
        rw [hw]
        generalize x / 2 ^ 128 = xh at *
        generalize x % 2 ^ 128 = xl at *
        generalize xh / 2 ^ (128 - s) = e at *
        generalize xh % 2 ^ (128 - s) = f at *
        generalize xl / 2 ^ (128 - s) = c at *
        generalize xl % 2 ^ (128 - s) = d at *
        rw [pq] at dx ⊢
        generalize 2 ^ (128 - s) = Q at *
        generalize 2 ^ s = P at *
        have hi : f * P + c < Q * P := by
          calc f * P + c < f * P + P := by omega
            _ = (f + 1) * P := by rw [Nat.succ_mul]
            _ ≤ Q * P := Nat.mul_le_mul_right _ f1
        have lo : d * P < Q * P := Nat.mul_lt_mul_of_pos_right d1 hp
        have R : (f * P + c) * (Q * P) + d * P < Q * P * (Q * P) := by
          calc (f * P + c) * (Q * P) + d * P < (f * P + c) * (Q * P) + Q * P := by omega
            _ = (f * P + c + 1) * (Q * P) := by rw [Nat.succ_mul]
            _ ≤ Q * P * (Q * P) := Nat.mul_le_mul_right _ hi
        have eq : x * P = (f * P + c) * (Q * P) + d * P + Q * P * (Q * P) * e := by
          subst dx dh dl; grind
        rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt R]

theorem shl_eq (s x : Nat) (hx : x < W) : Rt.shl s x = Spec.shl s x := by
  rw [shl_val _ _ hx]
  unfold Spec.shl
  split <;> split <;> omega

theorem shr_eq (s x : Nat) : Rt.shr s x = Spec.shr s x := by
  rw [shr_val]
  unfold Spec.shr
  split <;> split <;> omega

theorem byte_eq (i x : Nat) : Rt.byte i x = Spec.byte i x := by
  unfold Rt.byte Spec.byte
  rw [shr_val]
  split <;> split <;> (try split) <;> omega

theorem addmod_eq (x y n : Nat) : Rt.addmod x y n = Spec.addmod x y n := by
  unfold Rt.addmod Spec.addmod
  split
  · rfl
  · simp only
    have hn : 0 < n := by omega
    have ha := Nat.mod_lt x hn
    have hc := Nat.mod_lt y hn
    rw [Nat.add_mod]
    generalize x % n = a at *
    generalize y % n = c at *
    split
    · -- the sum wraps once: (a + c) % n = a + c - n
      have h1 : n ≤ a + c := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]

theorem slt_eq (x y : Nat) (hx : x < W) (hy : y < W) : Rt.slt x y = Spec.slt x y := by
  unfold Rt.slt Spec.slt toInt Rt.is_neg
  wnorm
  have ex : (x / 2 ^ 128 ≥ 2 ^ 127) = (2 ^ 255 ≤ x) := propext (by omega)
  have ey : (y / 2 ^ 128 ≥ 2 ^ 127) = (2 ^ 255 ≤ y) := propext (by omega)
  simp only [ex, ey]
  by_cases a : 2 ^ 255 ≤ x <;> by_cases b : 2 ^ 255 ≤ y <;>
    simp only [a, b, decide_true, decide_false, bne_self_eq_false, Bool.not_false, Bool.true_bne,
      Bool.false_bne, ite_true, ite_false, Nat.not_lt.mpr] <;>
    first | rfl | (apply decide_eq_decide.mpr; omega) | (simp; omega) | omega

/-- Squaring the base mod 2^256 is squaring it, mod 2^256. -/
theorem sq_pow_mod (a base k : Nat) : a * (base * base % W) ^ k % W = a * base ^ (2 * k) % W := by
  have p : (base * base % W) ^ k % W = base ^ (2 * k) % W := by
    rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
  rw [← Nat.mul_mod_mod, p, Nat.mul_mod_mod]

theorem expLoop_spec : ∀ e base acc, acc < W → Rt.expLoop base e acc = acc * base ^ e % W := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro base acc hacc
    unfold Rt.expLoop
    split
    · rename_i h
      subst h
      simp [Nat.mod_eq_of_lt hacc]
    · rename_i h
      have hk : e / 2 < e := by omega
      have hacc' : (if e % 2 = 1 then acc * base % W else acc) < W := by
        split
        · exact Nat.mod_lt _ (by decide)
        · exact hacc
      simp only
      rw [ih (e / 2) hk _ _ hacc', sq_pow_mod]
      split
      · rename_i odd
        have he : e = 2 * (e / 2) + 1 := by omega
        rw [Nat.mod_mul_mod]
        conv => rhs; rw [he]
        rw [Nat.pow_succ]
        congr 1
        ac_rfl
      · rename_i even
        have he : e = 2 * (e / 2) := by omega
        conv => rhs; rw [he]

theorem exp_eq (x y : Nat) : Rt.exp x y = Spec.exp x y := by
  unfold Rt.exp Spec.exp
  rw [expLoop_spec y x 1 (by decide), Nat.one_mul]

/-! ### Signed division and remainder -/

theorem is_neg_eq (x : Nat) : Rt.is_neg x = decide (2 ^ 255 ≤ x) := by
  unfold Rt.is_neg
  apply decide_eq_decide.mpr
  omega

theorem toInt_pos (x : Nat) (h : ¬ 2 ^ 255 ≤ x) : toInt x = (x : Int) := by
  unfold toInt; split <;> omega

theorem toInt_neg (x : Nat) (hx : x < W) (h : 2 ^ 255 ≤ x) : toInt x = -((W - x : Nat) : Int) := by
  unfold toInt; split <;> (wnorm; omega)

theorem abs_pos (x : Nat) (h : ¬ 2 ^ 255 ≤ x) : Rt.abs x = x := by
  unfold Rt.abs; rw [is_neg_eq]; simp [h]

theorem abs_neg (x : Nat) (hx : x < W) (h : 2 ^ 255 ≤ x) : Rt.abs x = W - x := by
  unfold Rt.abs Rt.neg Rt.wsub; rw [is_neg_eq]; simp only [h, decide_true, ite_true]; wnorm; omega

theorem ofInt_nat (n : Nat) : ofInt (n : Int) = n % W := by
  unfold ofInt; wnorm; omega

theorem ofInt_neg_nat (n : Nat) (h : n ≤ W) : ofInt (-(n : Int)) = Rt.neg n := by
  unfold ofInt Rt.neg Rt.wsub; wnorm; omega

theorem sdiv_eq (x y : Nat) (hx : x < W) (hy : y < W) : Rt.sdiv x y = Spec.sdiv x y := by
  unfold Rt.sdiv Spec.sdiv
  split
  · rfl
  · simp only [is_neg_eq]
    by_cases a : 2 ^ 255 ≤ x <;> by_cases b : 2 ^ 255 ≤ y
    · rw [toInt_neg x hx a, toInt_neg y hy b, abs_neg x hx a, abs_neg y hy b,
        Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, ← Int.ofNat_tdiv, ofInt_nat]
      simp only [a, b, decide_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      have : (W - x) / (W - y) ≤ W - x := Nat.div_le_self _ _
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [toInt_neg x hx a, toInt_pos y b, abs_neg x hx a, abs_pos y b,
        Int.neg_tdiv, ← Int.ofNat_tdiv, ofInt_neg_nat _ (by have := Nat.div_le_self (W - x) y; omega)]
      simp [a, b]
    · rw [toInt_pos x a, toInt_neg y hy b, abs_pos x a, abs_neg y hy b,
        Int.tdiv_neg, ← Int.ofNat_tdiv, ofInt_neg_nat _ (by have := Nat.div_le_self x (W - y); omega)]
      simp [a, b]
    · rw [toInt_pos x a, toInt_pos y b, abs_pos x a, abs_pos y b, ← Int.ofNat_tdiv, ofInt_nat]
      simp only [a, b, decide_false, bne_self_eq_false, Bool.false_eq_true, ite_false]
      have : x / y ≤ x := Nat.div_le_self _ _
      exact (Nat.mod_eq_of_lt (by omega)).symm

theorem smod_eq (x y : Nat) (hx : x < W) (hy : y < W) : Rt.smod x y = Spec.smod x y := by
  unfold Rt.smod Spec.smod
  split
  · rfl
  · rename_i hy0
    simp only [is_neg_eq]
    by_cases a : 2 ^ 255 ≤ x <;> by_cases b : 2 ^ 255 ≤ y
    · rw [toInt_neg x hx a, toInt_neg y hy b, abs_neg x hx a, abs_neg y hy b,
        Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod, ofInt_neg_nat _ (by have := Nat.mod_le (W - x) (W - y); omega)]
      simp [a]
    · rw [toInt_neg x hx a, toInt_pos y b, abs_neg x hx a, abs_pos y b,
        Int.neg_tmod, ← Int.ofNat_tmod, ofInt_neg_nat _ (by have := Nat.mod_le (W - x) y; omega)]
      simp [a]
    · rw [toInt_pos x a, toInt_neg y hy b, abs_pos x a, abs_neg y hy b,
        Int.tmod_neg, ← Int.ofNat_tmod, ofInt_nat]
      simp only [a, decide_false, Bool.false_eq_true, ite_false]
      have : x % (W - y) ≤ x := Nat.mod_le _ _
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [toInt_pos x a, toInt_pos y b, abs_pos x a, abs_pos y b, ← Int.ofNat_tmod, ofInt_nat]
      simp only [a, decide_false, Bool.false_eq_true, ite_false]
      have : x % y ≤ x := Nat.mod_le _ _
      exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ### Arithmetic shift right -/

/-- Floor division of a negative number: -(k+1) / d = -(k / d) - 1 for d > 0. -/
theorem neg_floor (k d : Nat) (hd : 0 < d) : (-((k : Int) + 1)) / (d : Int) = -((k / d : Nat) : Int) - 1 := by
  rw [← Int.negSucc_eq, Int.negSucc_ediv k (by omega), Int.natCast_ediv]
  show -((k : Int) / (d : Int) + 1) = -((k : Int) / (d : Int)) - 1
  omega

theorem sar_eq (s x : Nat) (hx : x < W) : Rt.sar s x = Spec.sar s x := by
  unfold Rt.sar Spec.sar
  have hd : 0 < 2 ^ min s 256 := Nat.two_pow_pos _
  have cast : ((2 : Int) ^ (min s 256)) = ((2 ^ min s 256 : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [is_neg_eq, cast]
  by_cases a : 2 ^ 255 ≤ x
  · have da : decide (2 ^ 255 ≤ x) = true := by simp [a]
    rw [da]; simp only [↓reduceIte]; rw [toInt_neg x hx a]
    have e : -((W - x : Nat) : Int) = -(((W - 1 - x : Nat) : Int) + 1) := by wnorm; omega
    rw [e, neg_floor _ _ hd]
    unfold ofInt
    by_cases hs : s ≥ 256
    · have m : min s 256 = 256 := by omega
      simp only [hs, ↓reduceIte]; rw [m, Nat.div_eq_of_lt (by wnorm; omega)]
      wnorm; omega
    · have m : min s 256 = s := by omega
      have n1 : Rt.not x = W - 1 - x := by rw [not_eq x hx]; rfl
      have le : (W - 1 - x) / 2 ^ s ≤ W - 1 - x := Nat.div_le_self _ _
      have n2 : Rt.not ((W - 1 - x) / 2 ^ s) = W - 1 - (W - 1 - x) / 2 ^ s := by
        rw [not_eq _ (by omega)]; rfl
      have sh : Rt.shr s (Rt.not x) = (W - 1 - x) / 2 ^ s := by
        rw [shr_val]; simp only [hs, ↓reduceIte]; rw [n1]
      simp only [hs, ↓reduceIte]; rw [m, sh, n2]
      wnorm; omega
  · have da : decide (2 ^ 255 ≤ x) = false := by simp [a]
    rw [da]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [toInt_pos x a, ← Int.natCast_ediv, ofInt_nat]
    rw [shr_val]
    by_cases hs : s ≥ 256
    · have m : min s 256 = 256 := by omega
      simp only [hs, ↓reduceIte]; rw [m, Nat.div_eq_of_lt (by wnorm; omega)]; rfl
    · have m : min s 256 = s := by omega
      have : x / 2 ^ s ≤ x := Nat.div_le_self _ _
      simp only [hs, ↓reduceIte]; rw [m]
      exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ### signextend -/

/-- Setting bits k..255 of a word: x ||| (W - 2^k) = x % 2^k + (W - 2^k). -/
theorem or_high (x k : Nat) (hx : x < W) (hk : k ≤ 256) :
    x ||| (2 ^ k * (2 ^ (256 - k) - 1)) = 2 ^ k * (2 ^ (256 - k) - 1) + x % 2 ^ k := by
  rw [Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.mul_comm, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : j < k
  · simp [h1, Nat.not_le.mpr h1]
  · by_cases h2 : j < 256
    · have : j - k < 256 - k := by omega
      simp [h1, this, Nat.not_lt.mp h1]
    · have hxj : x < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      have : ¬ (j - k < 256 - k) := by omega
      simp [h1, this, Nat.testBit_lt_two_pow hxj]

theorem signextend_eq (i x : Nat) (hx : x < W) : Rt.signextend i x = Spec.signextend i x := by
  unfold Rt.signextend Spec.signextend
  split
  · rfl
  · rename_i hi
    simp only
    have hk : 8 * i + 7 + 1 ≤ 248 := by omega
    have pk : 2 ^ (8 * i + 7 + 1) ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) hk
    have pb : 2 ^ (8 * i + 7 + 1) = 2 ^ (8 * i + 7) * 2 := Nat.pow_succ ..
    have pos : 0 < 2 ^ (8 * i + 7) := Nat.two_pow_pos _
    have e8 : 8 * i + 8 = 8 * i + 7 + 1 := by omega
    have e7 : 8 * i + 8 - 1 = 8 * i + 7 := by omega
    rw [e8, e7]
    generalize hb : 8 * i + 7 = b at *
    have mask : Rt.wsub (2 ^ (b + 1)) 1 = 2 ^ (b + 1) - 1 := by unfold Rt.wsub; wnorm; omega
    have nmask : Rt.not (2 ^ (b + 1) - 1) = 2 ^ (b + 1) * (2 ^ (256 - (b + 1)) - 1) := by
      rw [not_eq _ (by wnorm; omega)]
      unfold Spec.not
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      wnorm; omega
    -- the sign bit is the top bit of the low part
    have top : (x / 2 ^ b) % 2 = x % 2 ^ (b + 1) / 2 ^ b := by
      rw [pb, Nat.mod_mul_right_div_self]
    have low_lt : x % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [mask, Nat.and_one_is_mod, top]
    generalize hl : x % 2 ^ (b + 1) = low at *
    by_cases neg : 2 ^ b ≤ low
    · have d1 : low / 2 ^ b = 1 := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
        · exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
      rw [if_pos d1, nmask, or_high x _ hx (by omega), hl, if_neg (by omega)]
      unfold ofInt
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      wnorm; omega
    · have d0 : low / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      rw [if_neg (by omega), Nat.and_two_pow_sub_one_eq_mod, hl, if_pos (by omega), ofInt_nat]
      exact (Nat.mod_eq_of_lt (by wnorm; omega)).symm

end Hyperdrive.WordProof
