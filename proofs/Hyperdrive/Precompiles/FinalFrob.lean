import Hyperdrive.Precompiles.F12Ring

/-!
# Frobenius is the p-power map

For p prime, in Fp12 = Fp2[w]/(w^6 - xi) over Fp2 = Fp[u]/(u^2 + 1):

- `binomial`: (a + b)^n = sum C(n, k) a^k b^(n - k) in any commutative
  ring (C by Pascal's rule, `choose`); `prime_dvd_choose`: p divides
  C(p, k) for 0 < k < p; hence `frobenius_add` ("freshman's dream"):
  (a + b)^p = a^p + b^p when p = 0 in the ring.
- `fermat`: a^p = a in Fin p (induction on a: (a + 1)^p = a^p + 1).
- `f2_pow_p`: x^p = conj(x) in Fp2 when p = 3 mod 4 (u^p = -u).
- `frob_pow`: `F12.frob Γ f = f^p` when Γ_i = xi^(i (p - 1)/6) and
  p = 1 mod 6 (w^p = xi^((p - 1)/6) w).
- With z = conj(Γ_1) Γ_1 a root of z^2 = z - 1 and conj(Γ_i) Γ_i = z^i
  (checked per curve by the kernel): `pow_p2`: f^(p^2) = sig z f
  (w -> z w), `pow_p6`: f^(p^6) = conj f, `pow_p12`: f^(p^12) = f, and
  `cyc_of_pow`: f^(p^4 - p^2 + 1) = 1 gives the cyclotomic-subgroup
  equations `Cyc z f` that Granger-Scott and Karabina need (F12Ring.lean).
- `F2.pow` (square and multiply, the form the curve files' `gamma_eq`
  uses) is the ring power: `f2pow_eq`.

No field theory: only the binomial theorem, characteristic p and the
kernel-checked constants.
-/

namespace Hyperdrive.PrecompileProof.FinalFrob

open Hyperdrive.PrecompileProof
open Circuit Tower Field F12Ring
open Lean.Grind

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast

/-! ## Binomial coefficients -/

/-- C(n, k) by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ n k, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

/-- (k + 1) C(n + 1, k + 1) = (n + 1) C(n, k). -/
theorem succ_mul_choose : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by rw [choose_succ_succ, choose_zero_succ, choose_zero_succ]; rfl
  | n + 1, 0 => by
    have h := succ_mul_choose n 0
    simp only [choose_succ_succ, choose_zero_right] at h ⊢
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    rw [choose_succ_succ (n + 1) (k + 1), choose_succ_succ n (k + 1)]
    rw [choose_succ_succ n k] at h1 ⊢
    rw [choose_succ_succ n (k + 1)] at h2
    generalize choose n k = A at *
    generalize choose n (k + 1) = B at *
    generalize choose n (k + 1 + 1) = C at *
    grind

theorem prime_dvd_choose {p : Nat} (hp : Prime.IsPrime p) (k : Nat) (h0 : 0 < k) (hk : k < p) :
    p ∣ choose p k := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e := succ_mul_choose q j
  have hd : q + 1 ∣ (j + 1) * choose (q + 1) (j + 1) := by rw [e]; exact Nat.dvd_mul_right _ _
  rcases hp.dvd_mul hd with d | d
  · have := Nat.le_of_dvd (by omega) d; omega
  · exact d

/-! ## Sums and the binomial theorem -/

section Binom

variable {α : Type} [CommRing α]


/-- f 0 + ... + f (n - 1). -/
def sumTo (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_add (f g : Nat → α) : ∀ n, sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n
  | 0 => by simp only [sumTo]; ring_eq
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; ring_eq

theorem sumTo_mul (c : α) (f : Nat → α) : ∀ n, sumTo (fun k => f k * c) n = sumTo f n * c
  | 0 => by simp only [sumTo]; ring_eq
  | n + 1 => by simp only [sumTo]; rw [sumTo_mul c f n]; ring_eq

theorem sumTo_succ' (f : Nat → α) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n
  | 0 => by simp only [sumTo]; ring_eq
  | n + 1 => by
    rw [sumTo, sumTo_succ' f n, sumTo]; ring_eq

theorem sumTo_congr {f g : Nat → α} : ∀ n, (∀ k, k < n → f k = g k) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, sumTo_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem sumTo_zero {f : Nat → α} (n : Nat) (h : ∀ k, k < n → f k = 0) : sumTo f n = 0 := by
  rw [sumTo_congr (g := fun _ => (0 : α)) n h]
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih (fun k hk => h k (by omega))]; ring_eq

/-- (a + b)^n = sum over k <= n of C(n, k) a^k b^(n - k). -/
theorem binomial (a b : α) : ∀ n : Nat,
    (a + b) ^ n = sumTo (fun k => (choose n k : α) * a ^ k * b ^ (n - k)) (n + 1)
  | 0 => by
    simp only [sumTo, choose_zero_right, Semiring.pow_zero, Nat.zero_sub]
    rw [Semiring.natCast_one]; ring_eq
  | n + 1 => by
    rw [Semiring.pow_succ, binomial a b n, Semiring.left_distrib]
    -- the a-part and the b-part of the product
    have hA : sumTo (fun k => (choose n k : α) * a ^ k * b ^ (n - k)) (n + 1) * a =
        sumTo (fun k => (choose n k : α) * a ^ (k + 1) * b ^ (n - k)) (n + 1) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro k _
      rw [Semiring.pow_succ]; ring_eq
    have hB : sumTo (fun k => (choose n k : α) * a ^ k * b ^ (n - k)) (n + 1) * b =
        b ^ (n + 1) + sumTo (fun k => (choose n (k + 1) : α) * a ^ (k + 1) * b ^ (n - k)) n := by
      rw [← sumTo_mul, sumTo_succ']
      congr 1
      · rw [choose_zero_right, Semiring.natCast_one, Semiring.pow_zero, Nat.sub_zero, Semiring.pow_succ]
        ring_eq
      · apply sumTo_congr; intro k hk
        have e : n - k = (n - (k + 1)) + 1 := by omega
        rw [e, Semiring.pow_succ b (n - (k + 1))]; ring_eq
    have hT : sumTo (fun k => (choose (n + 1) k : α) * a ^ k * b ^ (n + 1 - k)) (n + 1 + 1) =
        b ^ (n + 1) + (sumTo (fun k => (choose n k : α) * a ^ (k + 1) * b ^ (n - k)) (n + 1) +
          sumTo (fun k => (choose n (k + 1) : α) * a ^ (k + 1) * b ^ (n - k)) n) := by
      rw [sumTo_succ']
      congr 1
      · rw [choose_zero_right, Semiring.natCast_one, Semiring.pow_zero, Nat.sub_zero]; ring_eq
      · have e : sumTo (fun k => (choose (n + 1) (k + 1) : α) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) (n + 1) =
            sumTo (fun k => (choose n k : α) * a ^ (k + 1) * b ^ (n - k)) (n + 1) +
              sumTo (fun k => (choose n (k + 1) : α) * a ^ (k + 1) * b ^ (n - k)) (n + 1) := by
          rw [← sumTo_add]; apply sumTo_congr; intro k _
          rw [choose_succ_succ, Semiring.natCast_add, Nat.add_sub_add_right]; ring_eq
        have hs : ∀ (g : Nat → α) m, sumTo g (m + 1) = sumTo g m + g m := fun _ _ => rfl
        rw [e, hs (fun k => (choose n (k + 1) : α) * a ^ (k + 1) * b ^ (n - k)) n, choose_eq_zero_of_lt n (n + 1) (by omega), Semiring.natCast_zero]
        ring_eq
    rw [hA, hB, hT]
    ring_eq

theorem zero_pow' (k : Nat) : (0 : α) ^ (k + 1) = 0 := by
  rw [Semiring.pow_succ, Semiring.mul_zero]

/-- The freshman's dream: (a + b)^p = a^p + b^p when p is prime and p = 0
in the ring. -/
theorem frobenius_add {p : Nat} (hp : Prime.IsPrime p) (hp0 : (p : α) = 0) (a b : α) :
    (a + b) ^ p = a ^ p + b ^ p := by
  have h2 := hp.two_le
  have hc : ∀ k, 0 < k → k < p → (choose p k : α) = 0 := by
    intro k h0 hk
    obtain ⟨m, hm⟩ := prime_dvd_choose hp k h0 hk
    rw [hm, Semiring.natCast_mul, hp0, Semiring.zero_mul]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [binomial, sumTo, sumTo_succ', sumTo_zero q (fun k hk => by rw [hc (k + 1) (by omega) (by omega)]; ring_eq),
    choose_zero_right, choose_self, Semiring.natCast_one, Nat.sub_zero, Nat.sub_self, Semiring.pow_zero,
    Semiring.pow_zero]
  ring_eq

end Binom

/-! ## Fermat in Fin p -/

section Fermat

variable {p : Nat} [NeZero p]

theorem fin_char : ((p : Nat) : Fin p) = 0 := by
  rw [IsCharP.natCast_eq_zero_iff p]; simp

/-- a^p = a in Fin p. -/
theorem fermat (hp : Prime.IsPrime p) (a : Fin p) : a ^ p = a := by
  have h2 := hp.two_le
  have hp0 : (p : Fin p) = 0 := fin_char
  suffices h : ∀ k (a : Fin p), a.val = k → a ^ p = a from h a.val a rfl
  intro k
  induction k with
  | zero =>
    intro a ha
    have : a = 0 := Fin.ext (by rw [ha]; rfl)
    subst this
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact (congrArg ((0 : Fin p) ^ ·) hq).trans (zero_pow' q)
  | succ k ih =>
    intro a ha
    have hk : k < p := by have := a.isLt; omega
    have e : a = ⟨k, hk⟩ + 1 := by
      apply Fin.ext
      rw [Fin.val_add]
      show a.val = (k + (1 : Fin p).val) % p
      have : (1 : Fin p).val = 1 := by
        show 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [this, ha]; exact (Nat.mod_eq_of_lt (by have := a.isLt; omega)).symm
    rw [e, frobenius_add hp hp0, ih _ rfl, Semiring.one_pow]

end Fermat

/-! ## The p-power map on Fp2 -/

section F2Pow

variable {p : Nat} [NeZero p]

theorem ofF_one : F2.ofF (1 : Fin p) = 1 := rfl

theorem ofF_pow (a : Fin p) : ∀ k : Nat, F2.ofF (a ^ k) = F2.ofF a ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | k + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, Field.ofF_mul, ofF_pow a k]

theorem f2_char : ((p : Nat) : F2 (Fin p)) = 0 := by
  rw [IsCharP.natCast_eq_zero_iff p]; simp

/-- u^p = -u for p = 3 mod 4, so x^p = conj(x) in Fp2. -/
theorem f2_pow_p (hp : Prime.IsPrime p) (h4 : p % 4 = 3) (x : F2 (Fin p)) : x ^ p = F2.conj x := by
  let U : F2 (Fin p) := ⟨0, 1⟩
  have hU2 : U ^ 2 = -1 := by
    apply F2.ext <;> simp [U, Semiring.pow_succ, Semiring.pow_zero, Field.mul_def] <;> ring_eq
  have hx : x = F2.ofF x.a + F2.ofF x.b * U := by
    apply F2.ext <;> simp [U, F2.ofF, Field.mul_def] <;> ring_eq
  have hc : F2.conj x = F2.ofF x.a - F2.ofF x.b * U := by
    apply F2.ext <;> simp [U, F2.ofF, F2.conj, Field.mul_def] <;> ring_eq
  have hUp : U ^ p = -U := by
    have e : p = 2 * (2 * (p / 4) + 1) + 1 := by omega
    refine (congrArg (U ^ ·) e).trans ?_
    rw [Semiring.pow_succ, pow_mul', hU2]
    have : ((-1 : F2 (Fin p)) ^ 2) = 1 := by ring_eq
    rw [Semiring.pow_succ (-1 : F2 (Fin p)), pow_mul', this, Semiring.one_pow]; ring_eq
  rw [hc]
  conv => lhs; rw [hx]
  rw [frobenius_add hp f2_char, CommSemiring.mul_pow, ← ofF_pow, ← ofF_pow, fermat hp, fermat hp, hUp]
  ring_eq

/-- `F2.pow` (square and multiply over f bits) is the power. -/
theorem f2pow_eq {n : Nat} [NeZero n] (x : F2 (Fin n)) : ∀ f e, e < 2 ^ f → F2.pow x f e = x ^ e
  | 0, e, h => by
    have : e = 0 := by rw [Nat.pow_zero] at h; omega
    subst this; rfl
  | f + 1, e, h => by
    have ih := f2pow_eq x f (e / 2) (by rw [Nat.pow_succ] at h; omega)
    simp only [F2.pow]
    rw [ih]
    split
    · rw [F2.mul_eq, F2.mul_eq, ← Semiring.pow_add, ← Semiring.pow_succ]
      congr 1; omega
    · rw [F2.mul_eq, ← Semiring.pow_add]
      congr 1; omega

end F2Pow

/-! ## The p-power map on Fp12 -/

section Frob12

variable {p : Nat} [NeZero p] {xi : F2 (Fin p)}

/-- w. -/
def W : R12 p xi := mk p xi ⟨0, 1, 0, 0, 0, 0⟩

@[simp] theorem W_c : (W : R12 p xi).c = ⟨0, 1, 0, 0, 0, 0⟩ := rfl

/-- Split an `R12` equation into coordinates, with w and the embedding unfolded. -/
macro "r12w" : tactic => `(tactic| (apply F12Ring.ext <;> simp only [add_c, sub_c, neg_c, mul_c, emb_c,
  zero_c, one_c, conj_c, sig_c, c_mk, W_c, mulC]))

theorem emb_mul (a b : F2 (Fin p)) : (emb (a * b) : R12 p xi) = emb a * emb b := by
  r12w <;> ring_eq

theorem emb_add (a b : F2 (Fin p)) : (emb (a + b) : R12 p xi) = emb a + emb b := by
  r12w <;> ring_eq

theorem emb_one : (emb 1 : R12 p xi) = 1 := rfl

theorem emb_pow (a : F2 (Fin p)) : ∀ k : Nat, (emb (a ^ k) : R12 p xi) = emb a ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | k + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, emb_mul, emb_pow a k]

theorem W2 : (W : R12 p xi) ^ 2 = mk p xi ⟨0, 0, 1, 0, 0, 0⟩ := by
  rw [Semiring.pow_succ, Semiring.pow_one]; r12w <;> ring_eq
theorem W3 : (W : R12 p xi) ^ 3 = mk p xi ⟨0, 0, 0, 1, 0, 0⟩ := by
  rw [Semiring.pow_succ, W2]; r12w <;> ring_eq
theorem W4 : (W : R12 p xi) ^ 4 = mk p xi ⟨0, 0, 0, 0, 1, 0⟩ := by
  rw [Semiring.pow_succ, W3]; r12w <;> ring_eq
theorem W5 : (W : R12 p xi) ^ 5 = mk p xi ⟨0, 0, 0, 0, 0, 1⟩ := by
  rw [Semiring.pow_succ, W4]; r12w <;> ring_eq
theorem W6 : (W : R12 p xi) ^ 6 = emb xi := by
  rw [Semiring.pow_succ, W5]; r12w <;> ring_eq

/-- f = sum f_i w^i. -/
theorem decomp (f : F12 (Fin p)) : mk p xi f = emb f.c0 + emb f.c1 * (W : R12 p xi) ^ 1 + emb f.c2 * (W : R12 p xi) ^ 2 +
    emb f.c3 * (W : R12 p xi) ^ 3 + emb f.c4 * (W : R12 p xi) ^ 4 + emb f.c5 * (W : R12 p xi) ^ 5 := by
  rw [Semiring.pow_one, W2 (p := p) (xi := xi), W3 (p := p) (xi := xi), W4 (p := p) (xi := xi),
    W5 (p := p) (xi := xi)]; r12w <;> ring_eq

theorem W_pow_add6 (i k : Nat) : (W : R12 p xi) ^ (i + 6 * k) = (W : R12 p xi) ^ i * emb (xi ^ k) := by
  rw [Semiring.pow_add, pow_mul', W6, emb_pow]

theorem r12_char : ((p : Nat) : R12 p xi) = 0 := by
  apply F12Ring.ext <;> simp only [natCast_c, zero_c]
  · exact f2_char
  all_goals rfl

theorem conj_mul2 (x y : F2 (Fin p)) : F2.conj (x * y) = F2.conj x * F2.conj y := by
  apply F2.ext <;> simp [F2.conj, Field.mul_def] <;> ring_eq
theorem conj_conj2 (x : F2 (Fin p)) : F2.conj (F2.conj x) = x := by
  apply F2.ext <;> simp [F2.conj] <;> ring_eq

variable (hp : Prime.IsPrime p) (h4 : p % 4 = 3)
include hp h4

/-- One term of the decomposition to the p-th power. -/
theorem term_pow (c : F2 (Fin p)) (i k : Nat) (h : i * p = i + 6 * k) :
    (emb c * (W : R12 p xi) ^ i) ^ p = emb (F2.conj c) * ((W : R12 p xi) ^ i * emb (xi ^ k)) := by
  rw [CommSemiring.mul_pow, ← emb_pow, f2_pow_p hp h4, ← pow_mul', h, W_pow_add6]

/-- Frobenius is the p-power map: f^p = (conj(f_i) Γ_i)_i when
Γ_i = xi^(i (p - 1)/6) and p = 1 mod 6. -/
theorem frob_pow (h6 : p % 6 = 1) (Γ : Nat → F2 (Fin p))
    (g1 : Γ 1 = xi ^ (1 * (p - 1) / 6)) (g2 : Γ 2 = xi ^ (2 * (p - 1) / 6)) (g3 : Γ 3 = xi ^ (3 * (p - 1) / 6))
    (g4 : Γ 4 = xi ^ (4 * (p - 1) / 6)) (g5 : Γ 5 = xi ^ (5 * (p - 1) / 6)) (f : F12 (Fin p)) :
    mk p xi f ^ p = mk p xi (F12.frob Γ f) := by
  have hp0 : ((p : Nat) : R12 p xi) = 0 := r12_char
  rw [decomp f, frobenius_add hp hp0, frobenius_add hp hp0, frobenius_add hp hp0, frobenius_add hp hp0,
    frobenius_add hp hp0, ← emb_pow, f2_pow_p hp h4,
    term_pow hp h4 f.c1 1 (1 * (p - 1) / 6) (by omega), term_pow hp h4 f.c2 2 (2 * (p - 1) / 6) (by omega),
    term_pow hp h4 f.c3 3 (3 * (p - 1) / 6) (by omega),
    term_pow hp h4 f.c4 4 (4 * (p - 1) / 6) (by omega), term_pow hp h4 f.c5 5 (5 * (p - 1) / 6) (by omega),
    ← g1, ← g2, ← g3, ← g4, ← g5, decomp (F12.frob Γ f)]
  simp only [F12.frob, F2.mul_eq, emb_mul]
  ring_eq

variable (z : F2 (Fin p)) (hz : z ^ 2 = z - 1)

/-- Frobenius twice is w -> z w, given conj(Γ_i) Γ_i = z^i. -/
theorem frob_frob (Γ : Nat → F2 (Fin p))
    (d1 : F2.conj (Γ 1) * Γ 1 = z ^ 1) (d2 : F2.conj (Γ 2) * Γ 2 = z ^ 2) (d3 : F2.conj (Γ 3) * Γ 3 = z ^ 3)
    (d4 : F2.conj (Γ 4) * Γ 4 = z ^ 4) (d5 : F2.conj (Γ 5) * Γ 5 = z ^ 5) (f : F12 (Fin p)) :
    mk p xi (F12.frob Γ (F12.frob Γ f)) = sig z (mk p xi f) := by
  apply F12Ring.ext <;> simp only [c_mk, sig_c, F12.frob, F2.mul_eq, conj_mul2, conj_conj2]
  · lin_comb f.c1 * d1
  · lin_comb f.c2 * d2
  · lin_comb f.c3 * d3
  · lin_comb f.c4 * d4
  · lin_comb f.c5 * d5

end Frob12

/-! ## A curve's Frobenius data, and the powers p^2, p^6, p^12 -/

/-- What a curve file proves about its field and constants (the kernel
checks the constants): p prime, p = 3 mod 4, p = 1 mod 6, the Frobenius
constants Γ_i = xi^(i (p - 1)/6), and z with z^2 = z - 1 and
conj(Γ_i) Γ_i = z^i. -/
structure FrobData (p : Nat) [NeZero p] (xi : F2 (Fin p)) where
  prime : Prime.IsPrime p
  mod4 : p % 4 = 3
  mod6 : p % 6 = 1
  Γ : Nat → F2 (Fin p)
  g1 : Γ 1 = xi ^ (1 * (p - 1) / 6)
  g2 : Γ 2 = xi ^ (2 * (p - 1) / 6)
  g3 : Γ 3 = xi ^ (3 * (p - 1) / 6)
  g4 : Γ 4 = xi ^ (4 * (p - 1) / 6)
  g5 : Γ 5 = xi ^ (5 * (p - 1) / 6)
  z : F2 (Fin p)
  hz : z ^ 2 = z - 1
  d1 : F2.conj (Γ 1) * Γ 1 = z ^ 1
  d2 : F2.conj (Γ 2) * Γ 2 = z ^ 2
  d3 : F2.conj (Γ 3) * Γ 3 = z ^ 3
  d4 : F2.conj (Γ 4) * Γ 4 = z ^ 4
  d5 : F2.conj (Γ 5) * Γ 5 = z ^ 5

namespace FrobData

variable {p : Nat} [NeZero p] {xi : F2 (Fin p)} (D : FrobData p xi)
include D

/-- f^p is `F12.frob Γ f`. -/
theorem pow_p (f : F12 (Fin p)) : F12Ring.mk p xi f ^ p = F12Ring.mk p xi (F12.frob D.Γ f) :=
  frob_pow D.prime D.mod4 D.mod6 D.Γ D.g1 D.g2 D.g3 D.g4 D.g5 f

/-- f^(p^2) is w -> z w. -/
theorem pow_p2 (g : R12 p xi) : g ^ (p ^ 2) = sig D.z g := by
  show F12Ring.mk p xi g.c ^ (p ^ 2) = sig D.z (F12Ring.mk p xi g.c)
  rw [Nat.pow_two, pow_mul', D.pow_p, D.pow_p]
  exact frob_frob D.prime D.mod4 D.z D.Γ D.d1 D.d2 D.d3 D.d4 D.d5 g.c

theorem z3 : D.z ^ 3 = -1 := by
  have := D.hz
  lin_comb (D.z + 1) * this

theorem sig3 (g : R12 p xi) : sig D.z (sig D.z (sig D.z g)) = conj g := by
  have h := D.z3
  apply F12Ring.ext <;> simp only [sig_c, conj_c]
  · lin_comb g.c.c1 * h
  · lin_comb (g.c.c2 * (D.z ^ 3 - 1)) * h
  · lin_comb (g.c.c3 * (D.z ^ 6 - D.z ^ 3 + 1)) * h
  · lin_comb (g.c.c4 * (D.z ^ 9 - D.z ^ 6 + D.z ^ 3 - 1)) * h
  · lin_comb (g.c.c5 * (D.z ^ 12 - D.z ^ 9 + D.z ^ 6 - D.z ^ 3 + 1)) * h

/-- f^(p^6) is w -> -w (`conj`). -/
theorem pow_p6 (g : R12 p xi) : g ^ (p ^ 6) = conj g := by
  have e : p ^ 6 = p ^ 2 * (p ^ 2 * p ^ 2) := by rw [← Nat.pow_add, ← Nat.pow_add]
  rw [e, pow_mul', D.pow_p2, pow_mul', D.pow_p2, D.pow_p2, D.sig3]

omit D in
theorem conj_conj (g : R12 p xi) : conj (conj g) = g := by
  apply F12Ring.ext <;> simp only [conj_c] <;> ring_eq

/-- f^(p^12) = f. -/
theorem pow_p12 (g : R12 p xi) : g ^ (p ^ 12) = g := by
  have e : p ^ 12 = p ^ 6 * p ^ 6 := by rw [← Nat.pow_add]
  rw [e, pow_mul', D.pow_p6, D.pow_p6, conj_conj]

/-- An invertible f has f^(p^12 - 1) = 1. -/
theorem pow_sub_one {f u : R12 p xi} (h : u * f = 1) : f ^ (p ^ 12 - 1) = 1 := by
  have h1 : 1 ≤ p ^ 12 := Nat.le_trans Nat.one_le_two_pow (Nat.pow_le_pow_left D.prime.two_le 12)
  have e : f ^ (p ^ 12 - 1) * f = f := by
    rw [← Semiring.pow_succ, Nat.sub_add_cancel h1, D.pow_p12]
  calc f ^ (p ^ 12 - 1) = f ^ (p ^ 12 - 1) * f * u := by
        rw [Semiring.mul_assoc, CommSemiring.mul_comm f u, h, Semiring.mul_one]
    _ = 1 := by rw [e, CommSemiring.mul_comm, h]

omit D in
theorem phi_mul (p : Nat) : (p ^ 4 - p ^ 2 + 1) * (p ^ 2 + 1) = p ^ 6 + 1 := by
  have e4 : p ^ 4 = p ^ 2 * p ^ 2 := by rw [← Nat.pow_add]
  have e6 : p ^ 6 = p ^ 2 * p ^ 2 * p ^ 2 := by rw [← Nat.pow_add, ← Nat.pow_add]
  rw [e4, e6]
  generalize p ^ 2 = q
  have hq : q ≤ q * q := Nat.le_mul_self q
  obtain ⟨t, ht⟩ : ∃ t, q * q = t + q := ⟨q * q - q, by omega⟩
  rw [ht, Nat.add_sub_cancel]
  grind

/-- f^(p^4 - p^2 + 1) = 1 gives the cyclotomic-subgroup equations. -/
theorem cyc_of_pow {g : R12 p xi} (h : g ^ (p ^ 4 - p ^ 2 + 1) = 1) : Cyc D.z g := by
  have le : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right (by have := D.prime.two_le; omega) (by omega)
  constructor
  · calc g * conj g = g ^ (p ^ 6) * g ^ 1 := by rw [D.pow_p6, Semiring.pow_one, CommSemiring.mul_comm]
      _ = g ^ ((p ^ 4 - p ^ 2 + 1) * (p ^ 2 + 1)) := by rw [← Semiring.pow_add, phi_mul]
      _ = 1 := by rw [pow_mul', h, Semiring.one_pow]
  · calc sig D.z (sig D.z g) * g = g ^ (p ^ 2 * p ^ 2) * g ^ 1 := by
          rw [pow_mul', D.pow_p2, D.pow_p2, Semiring.pow_one]
      _ = g ^ ((p ^ 4 - p ^ 2 + 1) + p ^ 2) := by
          rw [← Semiring.pow_add]; congr 1; rw [← Nat.pow_add]; show p ^ 4 + 1 = _; omega
      _ = sig D.z g := by rw [Semiring.pow_add, h, Semiring.one_mul, D.pow_p2]

end FrobData

end Hyperdrive.PrecompileProof.FinalFrob
