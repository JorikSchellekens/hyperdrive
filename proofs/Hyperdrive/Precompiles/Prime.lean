/-!
# Primality certificates checked by the kernel

`IsPrime n`: n >= 2 and its only divisors are 1 and n. Two ways to prove
it for a literal n:

- `prime_of_trial`: no d in [2, k) divides n, and n < k * k (small n);
- `pocklington`: Pocklington's criterion. n - 1 = F * R with F the product
  of a list of primes (with multiplicity) and n < (F + 1)^2; a witness a
  with a^(n-1) = 1 mod n and gcd(a^((n-1)/q) - 1, n) = 1 for every q in
  the list. The modular powers are `powMod` (square and multiply), so the
  kernel's checks are a few hundred GMP-backed multiplications and
  remainders per prime.

Proof of `pocklington` (no group theory): for a prime p dividing n and
b = a^R, the residues b^0, ..., b^(F-1) mod p are distinct and nonzero (a
repeat gives b^g = 1 for g = gcd(j - i, F), a proper divisor of F, so
b^(F/q) = 1 for some q in the list, which the gcd condition rules out),
so F <= p - 1 by pigeonhole, and every prime factor of n exceeds sqrt(n).

The certificates for the bn254 base field prime P and scalar field order
R are at the end: `bn254_p_prime`, `bn254_r_prime`.
-/

namespace Hyperdrive.PrecompileProof.Prime

def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- `b^e % m` by square and multiply over the low `f` bits of e. -/
def powMod (b e m : Nat) : Nat → Nat
  | 0 => 1 % m
  | f + 1 => sqm (powMod b (e / 2) m f) (e % 2) b m
where
  sqm (r bit b m : Nat) : Nat := if bit = 1 then r * r % m * b % m else r * r % m

theorem powMod_eq (b m : Nat) : ∀ f e, e < 2 ^ f → powMod b e m f = b ^ e % m
  | 0, e, h => by
    have : e = 0 := by rw [Nat.pow_zero] at h; omega
    subst this; rfl
  | f + 1, e, h => by
    have ih := powMod_eq b m f (e / 2) (by rw [Nat.pow_succ] at h; omega)
    simp only [powMod, powMod.sqm, ih]
    have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    have sq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, Nat.two_mul, Nat.pow_add]
    split
    · rename_i h1
      rw [sq, Nat.mod_mul_mod, ← Nat.pow_succ]
      conv => rhs; rw [he, h1]
    · rename_i h1
      rw [sq]; conv => rhs; rw [he, show e % 2 = 0 by omega, Nat.add_zero]

/-! ## Primes -/

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.coprime {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with e | e
  · exact e
  · exact absurd (e ▸ Nat.gcd_dvd_right p a) h

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime ha).dvd_of_dvd_mul_left h)

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ k, p ∣ a ^ k → p ∣ a
  | 0, h => by
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.two_le; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h | h
    · exact IsPrime.dvd_pow hp k h
    · exact h

theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n, Nat.le_refl n⟩
    · have : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hc
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases d1 : d = 1
        · exact Or.inl d1
        · by_cases d2 : d = n
          · exact Or.inr d2
          · exact absurd ⟨d, hd, d1, d2⟩ hc
      obtain ⟨d, hd, d1, d2⟩ := this
      have dle := Nat.le_of_dvd (by omega) hd
      have d0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hd; omega
      obtain ⟨p, pp, pd, pl⟩ := ih d (by omega) (by omega)
      exact ⟨p, pp, Nat.dvd_trans pd hd, by omega⟩

/-- n >= 2 is prime if every prime factor p of n has p * p > n. -/
theorem prime_of_factors (n : Nat) (h2 : 2 ≤ n) (h : ∀ p, IsPrime p → p ∣ n → n < p * p) : IsPrime n := by
  refine ⟨h2, fun d hd => ?_⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨e, he⟩ := hd
  have d0 : d ≠ 0 := by rintro rfl; omega
  have e0 : e ≠ 0 := by rintro rfl; omega
  have d1 : d ≠ 1 := fun c => hne (Or.inl c)
  have e1 : e ≠ 1 := fun c => hne (Or.inr (by rw [he, c, Nat.mul_one]))
  -- the smaller of d, e has a prime factor p, and p * p <= n
  have key : ∀ m, m ∣ n → 2 ≤ m → m * m ≤ n → False := by
    intro m hm m2 mm
    obtain ⟨p, pp, pd, pl⟩ := exists_prime_dvd m m2
    have := h p pp (Nat.dvd_trans pd hm)
    have := Nat.mul_le_mul pl pl
    omega
  by_cases c : d ≤ e
  · exact key d ⟨e, he⟩ (by omega) (by rw [he]; exact Nat.mul_le_mul_left d c)
  · exact key e ⟨d, by rw [he, Nat.mul_comm]⟩ (by omega)
      (by rw [he, Nat.mul_comm d]; exact Nat.mul_le_mul_left e (by omega))

/-- Trial division up to k with n < k * k. -/
theorem prime_of_trial (n k : Nat) (h2 : 2 ≤ n) (hk : n < k * k)
    (h : ∀ d, d < k → 2 ≤ d → n % d ≠ 0) : IsPrime n := by
  apply prime_of_factors n h2
  intro p pp pd
  by_cases c : p < k
  · exact absurd (Nat.mod_eq_zero_of_dvd pd) (h p c pp.two_le)
  · have := Nat.mul_le_mul (Nat.le_of_not_lt c) (Nat.le_of_not_lt c); omega

/-! ## Pocklington -/

def prod : List Nat → Nat
  | [] => 1
  | q :: qs => q * prod qs

theorem dvd_prod : ∀ {qs : List Nat} {q : Nat}, q ∈ qs → q ∣ prod qs
  | _ :: _, _, .head _ => ⟨_, rfl⟩
  | r :: _, _, .tail _ h => Nat.dvd_trans (dvd_prod h) ⟨r, by simp only [prod]; rw [Nat.mul_comm]⟩

theorem prod_pos : ∀ {qs : List Nat}, (∀ q ∈ qs, IsPrime q) → 0 < prod qs
  | [], _ => by decide
  | q :: qs, h => by
    simp only [prod]
    have := (h q (.head _)).two_le
    have := prod_pos (fun r hr => h r (.tail _ hr))
    exact Nat.mul_pos (by omega) this

/-- A proper divisor g of a product of primes divides the product with one
of its factors removed. -/
theorem proper_dvd : ∀ (qs : List Nat), (∀ q ∈ qs, IsPrime q) → ∀ g, g ∣ prod qs → g < prod qs →
    ∃ q ∈ qs, g ∣ prod qs / q
  | [], _, g, hd, hl => by
    simp only [prod] at hd hl
    have : g = 0 := by omega
    subst this; rw [Nat.zero_dvd] at hd; omega
  | q :: qs, hp, g, hd, hl => by
    have pq := hp q (.head _)
    have pqs : ∀ r ∈ qs, IsPrime r := fun r hr => hp r (.tail _ hr)
    have q0 : 0 < q := by have := pq.two_le; omega
    simp only [prod] at hd hl ⊢
    by_cases c : q ∣ g
    · obtain ⟨g', rfl⟩ := c
      have h1 : g' ∣ prod qs := Nat.dvd_of_mul_dvd_mul_left q0 hd
      have h2 : g' < prod qs := Nat.lt_of_mul_lt_mul_left hl
      obtain ⟨r, hr, hg⟩ := proper_dvd qs pqs g' h1 h2
      refine ⟨r, .tail _ hr, ?_⟩
      rw [Nat.mul_div_assoc q (dvd_prod hr)]
      exact Nat.mul_dvd_mul_left q hg
    · refine ⟨q, .head _, ?_⟩
      rw [Nat.mul_div_cancel_left _ q0]
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm (pq.coprime c)) hd

/-- Pigeonhole: an injective map from [0, F) into [0, m) has F <= m. -/
theorem pigeon : ∀ (m F : Nat) (f : Nat → Nat), (∀ i, i < F → f i < m) →
    (∀ i j, i < F → j < F → f i = f j → i = j) → F ≤ m
  | 0, F, f, hr, _ => by
    by_cases h : F = 0
    · omega
    · have := hr 0 (by omega); omega
  | m + 1, F, f, hr, hi => by
    by_cases h : ∃ i, i < F ∧ f i = m
    · obtain ⟨i0, hi0, fi0⟩ := h
      let g := fun k => if k < i0 then f k else f (k + 1)
      have := pigeon m (F - 1) g
        (by
          intro k hk
          simp only [g]
          split
          · have := hr k (by omega)
            have : f k ≠ m := fun e => by have := hi k i0 (by omega) hi0 (by rw [e, fi0]); omega
            omega
          · have := hr (k + 1) (by omega)
            have : f (k + 1) ≠ m := fun e => by have := hi (k + 1) i0 (by omega) hi0 (by rw [e, fi0]); omega
            omega)
        (by
          intro a b ha hb e
          simp only [g] at e
          split at e <;> split at e
          · exact hi a b (by omega) (by omega) e
          · have := hi a (b + 1) (by omega) (by omega) e; omega
          · have := hi (a + 1) b (by omega) (by omega) e; omega
          · have := hi (a + 1) (b + 1) (by omega) (by omega) e; omega)
      omega
    · have := pigeon m F f
        (fun i hi' => by
          have := hr i hi'
          have : f i ≠ m := fun e => h ⟨i, hi', e⟩
          omega) hi
      omega

/-- If b^x = 1 and b^y = 1 mod p then b^gcd(x, y) = 1 mod p. -/
theorem pow_gcd (b p : Nat) (p1 : 1 < p) (x y : Nat) (hx : b ^ x % p = 1) (hy : b ^ y % p = 1) :
    b ^ Nat.gcd x y % p = 1 := by
  induction x, y using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hy
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hx
    have e : b ^ n = (b ^ m) ^ (n / m) * b ^ (n % m) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    rw [e, Nat.mul_mod, Nat.pow_mod, hx, Nat.one_pow] at hy
    rw [Nat.one_mod_eq_one.mpr (by omega), Nat.one_mul, Nat.mod_mod] at hy
    exact hy

/-- Pocklington's criterion. -/
theorem pocklington (n a f : Nat) (qs : List Nat) (hq : ∀ q ∈ qs, IsPrime q) (hn : 2 ≤ n)
    (hf : n < 2 ^ f) (hdiv : (n - 1) % prod qs = 0) (hsq : n < (prod qs + 1) * (prod qs + 1))
    (ha : powMod a (n - 1) n f = 1)
    (hc : ∀ q ∈ qs, Nat.gcd (powMod a ((n - 1) / q) n f + n - 1) n = 1) : IsPrime n := by
  apply prime_of_factors n hn
  intro p pp pn
  have p2 := pp.two_le
  let F := prod qs
  have F0 : 0 < F := prod_pos hq
  have hFd : F ∣ n - 1 := Nat.dvd_of_mod_eq_zero hdiv
  let R := (n - 1) / F
  have hRF : R * F = n - 1 := Nat.div_mul_cancel hFd
  have modp : ∀ x, x % n % p = x % p := fun x => Nat.mod_mod_of_dvd x pn
  -- a^(n-1) = 1 mod p
  have ha' : a ^ (n - 1) % p = 1 := by
    rw [powMod_eq _ _ _ _ (by omega)] at ha
    rw [← modp, ha]; exact Nat.mod_eq_of_lt (by omega)
  let b := a ^ R
  have bF : b ^ F % p = 1 := by simp only [b]; rw [← Nat.pow_mul, hRF]; exact ha'
  -- b^(F/q) is not 1 mod p
  have bq : ∀ q ∈ qs, b ^ (F / q) % p ≠ 1 := by
    intro q hqm e
    have hqF := dvd_prod hqm
    have ex : R * (F / q) = (n - 1) / q := by
      rw [← hRF, Nat.mul_div_assoc R hqF]
    have hx := hc q hqm
    rw [powMod_eq _ _ _ _ (by have := Nat.div_le_self (n - 1) q; omega)] at hx
    simp only [b] at e
    rw [← Nat.pow_mul, ex] at e
    let x := a ^ ((n - 1) / q) % n
    have x1 : x % p = 1 := by simp only [x]; rw [modp]; exact e
    have xpos : 1 ≤ x := by
      apply Classical.byContradiction; intro c
      have : x = 0 := by omega
      rw [this] at x1; simp at x1
    have d1 : p ∣ x + n - 1 := by
      have : x + n - 1 = (x - 1) + n := by omega
      rw [this]
      apply Nat.dvd_add _ pn
      apply Nat.dvd_of_mod_eq_zero
      have := Nat.sub_mod_eq_zero_of_mod_eq (show x % p = 1 % p by rw [x1, Nat.one_mod_eq_one.mpr (by omega)])
      exact this
    have := Nat.le_of_dvd (by decide) (hx ▸ Nat.dvd_gcd d1 pn)
    omega
  -- p does not divide b
  have pb : ¬ p ∣ b := by
    intro h
    have : p ∣ b ^ F := Nat.dvd_trans h (Nat.dvd_refl b |> fun _ => ⟨b ^ (F - 1), by
      rw [← Nat.pow_succ']; congr 1; omega⟩)
    rw [Nat.dvd_iff_mod_eq_zero, bF] at this
    omega
  have b0 : 0 < b := by
    apply Classical.byContradiction; intro c
    exact pb (by rw [show b = 0 by omega]; exact Nat.dvd_zero p)
  -- b^0 .. b^(F-1) are distinct mod p
  have dist : ∀ i j, i < j → j < F → b ^ i % p ≠ b ^ j % p := by
    intro i j hij hj e
    let c := b ^ (j - i)
    have ej : b ^ j = b ^ i * c := by simp only [c]; rw [← Nat.pow_add]; congr 1; omega
    have c1 : 1 ≤ c := Nat.pow_pos b0
    have h1 : p ∣ b ^ i * (c - 1) := by
      rw [Nat.mul_sub_one, ← ej]
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
    rcases pp.dvd_mul h1 with h | h
    · exact pb (pp.dvd_pow i h)
    · have hc1 : c % p = 1 := by
        have : c = (c - 1) + 1 := by omega
        rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod,
          Nat.one_mod_eq_one.mpr (by omega)]
      let g := Nat.gcd (j - i) F
      have hg := pow_gcd b p (by omega) _ _ hc1 bF
      have gF : g ∣ F := Nat.gcd_dvd_right _ _
      have gl : g < F := by
        have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (j - i) F); simp only [g]; omega
      obtain ⟨q, hqm, hgq⟩ := proper_dvd qs hq g gF gl
      obtain ⟨t, ht⟩ := hgq
      apply bq q hqm
      rw [ht, Nat.pow_mul, Nat.pow_mod, hg, Nat.one_pow, Nat.one_mod_eq_one.mpr (by omega)]
  -- pigeonhole: F <= p - 1
  have hF : F ≤ p - 1 := by
    apply pigeon (p - 1) F (fun i => b ^ i % p - 1)
    · intro i _
      have : b ^ i % p ≠ 0 := fun e => pb (pp.dvd_pow i (Nat.dvd_of_mod_eq_zero e))
      have := Nat.mod_lt (b ^ i) (show 0 < p by omega)
      omega
    · intro i j hi hj e
      have n1 : b ^ i % p ≠ 0 := fun e => pb (pp.dvd_pow i (Nat.dvd_of_mod_eq_zero e))
      have n2 : b ^ j % p ≠ 0 := fun e => pb (pp.dvd_pow j (Nat.dvd_of_mod_eq_zero e))
      have e' : b ^ i % p = b ^ j % p := by omega
      apply Classical.byContradiction; intro c
      rcases Nat.lt_or_gt_of_ne c with h | h
      · exact dist i j h hj e'
      · exact dist j i h hi e'.symm
  have := Nat.mul_le_mul (show F + 1 ≤ p by omega) (show F + 1 ≤ p by omega)
  have : n < (F + 1) * (F + 1) := hsq
  omega

/-! ## Certificates

Generated: each prime below 4 * 10^6 by trial division, each larger one by
`pocklington` with the smallest factors of n - 1 whose product F has
(F + 1)^2 > n, and the smallest witness a. -/

theorem all_nil : ∀ q ∈ ([] : List Nat), IsPrime q := fun _ h => nomatch h

theorem all_cons {q : Nat} {qs : List Nat} (h : IsPrime q) (t : ∀ r ∈ qs, IsPrime r) :
    ∀ r ∈ q :: qs, IsPrime r
  | _, .head _ => h
  | r, .tail _ hr => t r hr

theorem pr_2 : IsPrime 2 := prime_of_trial 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_67 : IsPrime 67 := prime_of_trial 67 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_3 : IsPrime 3 := prime_of_trial 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_229 : IsPrime 229 := prime_of_trial 229 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_7 : IsPrime 7 := prime_of_trial 7 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_17 : IsPrime 17 := prime_of_trial 17 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_109 : IsPrime 109 := prime_of_trial 109 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_4562087 : IsPrime 4562087 :=
  pocklington 4562087 5 23 [2, 17, 109]
    (all_cons pr_2 (all_cons pr_17 (all_cons pr_109 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1853641 : IsPrime 1853641 := prime_of_trial 1853641 1362 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_11 : IsPrime 11 := prime_of_trial 11 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_89 : IsPrime 89 := prime_of_trial 89 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_73 : IsPrime 73 := prime_of_trial 73 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_13327 : IsPrime 13327 := prime_of_trial 13327 116 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_173171039 : IsPrime 173171039 :=
  pocklington 173171039 13 28 [2, 73, 89, 13327]
    (all_cons pr_2 (all_cons pr_73 (all_cons pr_89 (all_cons pr_13327 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_13427688667394608761327070753331941386769 : IsPrime 13427688667394608761327070753331941386769 :=
  pocklington 13427688667394608761327070753331941386769 17 134 [2, 2, 2, 2, 3, 7, 11, 1853641, 4562087, 173171039]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_11 (all_cons pr_1853641 (all_cons pr_4562087 (all_cons pr_173171039 all_nil))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_327599 : IsPrime 327599 := prime_of_trial 327599 573 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_5 : IsPrime 5 := prime_of_trial 5 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_11465965001 : IsPrime 11465965001 :=
  pocklington 11465965001 3 34 [2, 2, 2, 5, 5, 5, 5, 7, 327599]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_7 (all_cons pr_327599 all_nil)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_13 : IsPrime 13 := prime_of_trial 13 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_983 : IsPrime 983 := prime_of_trial 983 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_311 : IsPrime 311 := prime_of_trial 311 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_11003 : IsPrime 11003 := prime_of_trial 11003 105 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_29 : IsPrime 29 := prime_of_trial 29 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_3691 : IsPrime 3691 := prime_of_trial 3691 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_405928799 : IsPrime 405928799 :=
  pocklington 405928799 22 29 [2, 11, 3691]
    (all_cons pr_2 (all_cons pr_11 (all_cons pr_3691 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bn254_p_prime : IsPrime 21888242871839275222246405745257275088696311157297823662689037894645226208583 :=
  pocklington 21888242871839275222246405745257275088696311157297823662689037894645226208583 3 254 [2, 3, 3, 13, 29, 67, 229, 311, 983, 11003, 405928799, 11465965001, 13427688667394608761327070753331941386769]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_13 (all_cons pr_29 (all_cons pr_67 (all_cons pr_229 (all_cons pr_311 (all_cons pr_983 (all_cons pr_11003 (all_cons pr_405928799 (all_cons pr_11465965001 (all_cons pr_13427688667394608761327070753331941386769 all_nil)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_237073 : IsPrime 237073 := prime_of_trial 237073 487 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_107 : IsPrime 107 := prime_of_trial 107 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_661 : IsPrime 661 := prime_of_trial 661 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_12048837557 : IsPrime 12048837557 :=
  pocklington 12048837557 2 34 [2, 2, 7, 7, 661]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 (all_cons pr_7 (all_cons pr_661 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_5156902474397 : IsPrime 5156902474397 :=
  pocklington 5156902474397 2 43 [2, 2, 107, 12048837557]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_107 (all_cons pr_12048837557 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1670836401704629 : IsPrime 1670836401704629 :=
  pocklington 1670836401704629 2 51 [2, 2, 3, 3, 3, 3, 5156902474397]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5156902474397 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bn254_r_prime : IsPrime 21888242871839275222246405745257275088548364400416034343698204186575808495617 :=
  pocklington 21888242871839275222246405745257275088548364400416034343698204186575808495617 5 254 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 29, 983, 11003, 237073, 405928799, 1670836401704629]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_13 (all_cons pr_29 (all_cons pr_983 (all_cons pr_11003 (all_cons pr_237073 (all_cons pr_405928799 (all_cons pr_1670836401704629 all_nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Hyperdrive.PrecompileProof.Prime
