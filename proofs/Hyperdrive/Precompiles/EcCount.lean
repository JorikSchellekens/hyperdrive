import Hyperdrive.Precompiles.EcModule

/-!
# Group orders by counting, endomorphisms by eigenvalues

No Frobenius theory and no Lagrange: the order of a curve group is pinned
down by one point of large order and a bound on the number of points.

- `Order P N`: N P = O and every m with m P = O is a multiple of N.
  `order_of_cert`: it holds when N is the product of a list of primes
  (with multiplicity, `Prime.prod`), N P = O and (N / l) P != O for each
  listed l (`Prime.proper_dvd`).
- `cyclic`: in a group whose elements have an injective code below B, a
  point P of order N with B < 2 N generates the group: every R is k P for
  some k < N. (Otherwise P's multiples and R plus them are 2 N distinct
  elements: `Prime.pigeon`.)
- `kill_all`, `eigen`: then N R = O for every R, and an additive map f
  with f P = l P is multiplication by l everywhere.
- `smul_gcd_iff`: if N kills everything and gcd(c, N) = r, then c R = O
  exactly when r R = O. This turns an endomorphism test (psi(q) = [x] q,
  say, with psi = [l]: (l - x) q = O) into the order-r test.
- `code`, `code_inj`, `code_lt`: the points of y^2 = x^3 + a x + b over a
  field with an injective code of its elements below q have an injective
  code below 2 q + 1 (each x has at most two y: (y1 - y2)(y1 + y2) = 0).
- `addC`, `smulC`: the affine law with the slope checked instead of an
  inverse proved (any candidate inverse `ci`; a wrong one makes the
  result None), and double-and-add over it; `smulC_eq`: a Some result is
  `EcGroup.smul`. This is what the kernel evaluates (`decide +kernel`).
-/

namespace Hyperdrive.PrecompileProof.EcCount

open Hyperdrive.PrecompileProof
open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## Orders in a Z-module -/

section Abstract
variable {M : Type} [IntModule M]
open AddCommMonoid AddCommGroup NatModule IntModule

theorem nsmul_mod {P : M} {N : Nat} (h : N • P = 0) (k : Nat) : k • P = (k % N) • P := by
  conv => lhs; rw [← Nat.div_add_mod k N]
  rw [add_nsmul, Nat.mul_comm, mul_nsmul, h, nsmul_zero, zero_add]

theorem nsmul_gcd {P : M} : ∀ m n, m • P = 0 → n • P = 0 → (Nat.gcd m n) • P = 0 := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h; rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    apply ih _ h1
    rw [nsmul_mod h1] at h2
    exact h2

theorem nsmul_dvd {P : M} {m n : Nat} (h : m • P = 0) (d : m ∣ n) : n • P = 0 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.mul_comm, mul_nsmul, h, nsmul_zero]

/-- P has exact order N. -/
structure Order (P : M) (N : Nat) : Prop where
  kill : N • P = 0
  dvd : ∀ m, m • P = 0 → N ∣ m

/-- The order from a factorization of N into primes. -/
theorem order_of_cert (P : M) (qs : List Nat) (hq : ∀ q ∈ qs, Prime.IsPrime q)
    (hO : Prime.prod qs • P = 0) (hl : ∀ q ∈ qs, (Prime.prod qs / q) • P ≠ 0) : Order P (Prime.prod qs) := by
  refine ⟨hO, fun m hm => ?_⟩
  have N0 := Prime.prod_pos hq
  have hg := nsmul_gcd m _ hm hO
  have gd : Nat.gcd m (Prime.prod qs) ∣ Prime.prod qs := Nat.gcd_dvd_right _ _
  by_cases e : Nat.gcd m (Prime.prod qs) = Prime.prod qs
  · rw [← e]; exact Nat.gcd_dvd_left _ _
  · have lt : Nat.gcd m (Prime.prod qs) < Prime.prod qs := by
      have := Nat.le_of_dvd N0 gd; omega
    obtain ⟨q, hq', hd⟩ := Prime.proper_dvd qs hq _ gd lt
    exact absurd (nsmul_dvd hg hd) (hl q hq')

theorem sub_nsmul_zero {P : M} {i j : Nat} (hij : i ≤ j) (e : i • P = j • P) : (j - i) • P = 0 := by
  have h : j • P = i • P + (j - i) • P := by rw [← add_nsmul, Nat.add_sub_cancel' hij]
  rw [h] at e
  have := (AddCommGroup.add_right_inj (i • P) 0 ((j - i) • P)).1 (by rw [add_zero]; exact e)
  exact this.symm

theorem Order.inj {P : M} {N : Nat} (h : Order P N) {i j : Nat} (hi : i < N) (hj : j < N)
    (e : i • P = j • P) : i = j := by
  by_cases c : i ≤ j
  · have d := h.dvd _ (sub_nsmul_zero c e)
    rcases Nat.eq_zero_or_pos (j - i) with z | z
    · omega
    · have := Nat.le_of_dvd z d; omega
  · have d := h.dvd _ (sub_nsmul_zero (Nat.le_of_not_le c) e.symm)
    rcases Nat.eq_zero_or_pos (i - j) with z | z
    · omega
    · have := Nat.le_of_dvd z d; omega

/-- A point of order N with 2 N above the number of codes generates the group. -/
theorem cyclic (code : M → Nat) (B : Nat) (hinj : ∀ x y, code x = code y → x = y) (hB : ∀ x, code x < B)
    {P : M} {N : Nat} (hP : Order P N) (hbig : B < 2 * N) (R : M) : ∃ k, k < N ∧ R = k • P := by
  apply Classical.byContradiction
  intro hR
  have hR' : ∀ k, R ≠ (k % N) • P := by
    intro k e
    have N0 : 0 < N := by omega
    exact hR ⟨k % N, Nat.mod_lt _ N0, e⟩
  let g : Nat → M := fun k => if k < N then k • P else R + (k - N) • P
  have ginj : ∀ i j, i < 2 * N → j < 2 * N → g i = g j → i = j := by
    intro i j hi hj e
    simp only [g] at e
    -- R + a P = b P puts R among the multiples
    have mixed : ∀ a b : Nat, a < N → R + a • P = b • P → False := by
      intro a b ha e'
      apply hR' (b + (N - a))
      rw [← nsmul_mod hP.kill, add_nsmul]
      have hN : (N - a) • P + a • P = 0 := by rw [← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt ha)]; exact hP.kill
      rw [← e', add_assoc, AddCommMonoid.add_comm (a • P), hN, add_zero]
    split at e <;> split at e
    · exact hP.inj (by assumption) (by assumption) e
    · exact (mixed (j - N) i (by omega) e.symm).elim
    · exact (mixed (i - N) j (by omega) e).elim
    · have e2 := (AddCommGroup.add_right_inj R _ _).1 e
      have := hP.inj (i := i - N) (j := j - N) (by omega) (by omega) e2
      omega
  have := Prime.pigeon B (2 * N) (fun k => code (g k)) (fun i _ => hB _)
    (fun i j hi hj e => ginj i j hi hj (hinj _ _ e))
  omega

theorem kill_all {P : M} {N : Nat} (hc : ∀ R : M, ∃ k, k < N ∧ R = k • P) (hO : N • P = 0) (R : M) :
    N • R = 0 := by
  obtain ⟨k, _, rfl⟩ := hc R
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, hO, nsmul_zero]

/-- An additive map that is multiplication by l on a generator is
multiplication by l everywhere. -/
theorem eigen {P : M} {N : Nat} (hc : ∀ R : M, ∃ k, k < N ∧ R = k • P) (f : M → M)
    (hf : ∀ (n : Nat) (x : M), f (n • x) = n • f x) (l : Nat) (hl : f P = l • P) (R : M) : f R = l • R := by
  obtain ⟨k, _, rfl⟩ := hc R
  rw [hf, hl, ← mul_nsmul, ← mul_nsmul, Nat.mul_comm]

/-- With N killing R and gcd(c, N) = r: c R = O exactly when r R = O. -/
theorem smul_gcd_iff {R : M} {N c r : Nat} (hN : N • R = 0) (hg : Nat.gcd c N = r) :
    c • R = 0 ↔ r • R = 0 := by
  constructor
  · intro h; rw [← hg]; exact nsmul_gcd c N h hN
  · intro h; exact nsmul_dvd h (hg ▸ Nat.gcd_dvd_left c N)

theorem eq_neg_of_add {a b : M} (h : a + b = 0) : b = -a := by
  have e : b = -a + (a + b) := by
    rw [← add_assoc, AddCommGroup.neg_add_cancel, zero_add]
  rw [e, h, add_zero]

/-- -(k P) is a multiple of P when N P = O. -/
theorem neg_mult {P : M} {N : Nat} (hN : 0 < N) (h : N • P = 0) (k : Nat) : -(k • P) = (N - k % N) • P := by
  symm; apply eq_neg_of_add
  rw [nsmul_mod h k, ← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt _ hN))]
  exact h

/-- The coset argument. S a subgroup containing K distinct elements, and
injective codes below B < m K: for every R some j R with 0 < j < m is in
S (otherwise R's multiples shift S to m disjoint copies). With m = 2: S
is everything. -/
theorem coset (code : M → Nat) (B : Nat) (hinj : ∀ x y, code x = code y → x = y) (hB : ∀ x, code x < B)
    (S : M → Prop) (hSadd : ∀ x y, S x → S y → S (x + y)) (hSneg : ∀ x, S x → S (-x))
    (K : Nat) (el : Nat → M) (hel : ∀ k, k < K → S (el k))
    (helinj : ∀ i j, i < K → j < K → el i = el j → i = j)
    (m : Nat) (hbig : B < m * K) (R : M) : ∃ j, 0 < j ∧ j < m ∧ S (j • R) := by
  apply Classical.byContradiction
  intro hR
  have K0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; rw [Nat.mul_zero] at hbig; omega
    · exact h
  have hd : ∀ a b, a < b → b < m → S ((b - a) • R) → False := by
    intro a b hab hb hs
    exact hR ⟨b - a, by omega, by omega, hs⟩
  let g : Nat → M := fun k => (k / K) • R + el (k % K)
  have key : ∀ a b, a < m * K → b < m * K → a / K < b / K → g a = g b → False := by
    intro a b ha hb hlt e
    simp only [g] at e
    have hbm : b / K < m := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact hb
    apply hd (a / K) (b / K) hlt hbm
    have e1 : (b / K) • R = (a / K) • R + (b / K - a / K) • R := by
      rw [← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    rw [e1, add_assoc] at e
    have e2 := (AddCommGroup.add_right_inj _ _ _).1 e
    have e3 : (b / K - a / K) • R = el (a % K) + -el (b % K) := by
      rw [e2, add_assoc, AddCommGroup.add_neg_cancel, add_zero]
    rw [e3]
    exact hSadd _ _ (hel _ (Nat.mod_lt _ K0)) (hSneg _ (hel _ (Nat.mod_lt _ K0)))
  have ginj : ∀ a b, a < m * K → b < m * K → g a = g b → a = b := by
    intro a b ha hb e
    rcases Nat.lt_trichotomy (a / K) (b / K) with h | h | h
    · exact (key a b ha hb h e).elim
    · simp only [g] at e
      rw [h] at e
      have e2 := (AddCommGroup.add_right_inj _ _ _).1 e
      have e3 := helinj _ _ (Nat.mod_lt _ K0) (Nat.mod_lt _ K0) e2
      rw [← Nat.div_add_mod a K, ← Nat.div_add_mod b K, h, e3]
    · exact (key b a hb ha h e.symm).elim
  have := Prime.pigeon B (m * K) (fun k => code (g k)) (fun i _ => hB _)
    (fun i j hi hj e => ginj i j hi hj (hinj _ _ e))
  omega

/-- The multiples of P, a subgroup when N P = O. -/
def Mult (P : M) (x : M) : Prop := ∃ k : Nat, x = k • P

theorem mult_add {P : M} (x y : M) : Mult P x → Mult P y → Mult P (x + y) := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, by rw [add_nsmul]⟩

theorem mult_neg {P : M} {N : Nat} (hN : 0 < N) (h : N • P = 0) (x : M) : Mult P x → Mult P (-x) := by
  rintro ⟨i, rfl⟩; exact ⟨_, neg_mult hN h i⟩

/-- A point of order N with B < 2 N generates everything. -/
theorem gen1 (code : M → Nat) (B : Nat) (hinj : ∀ x y, code x = code y → x = y) (hB : ∀ x, code x < B)
    {P : M} {N : Nat} (hP : Order P N) (m : Nat) (hbig : B < m * N) (R : M) :
    ∃ j, 0 < j ∧ j < m ∧ Mult P (j • R) :=
  coset code B hinj hB (Mult P) mult_add (mult_neg (by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; rw [Nat.mul_zero] at hbig; omega
    · exact h) hP.kill) N (fun k => k • P) (fun k _ => ⟨k, rfl⟩)
    (fun _ _ hi hj e => hP.inj hi hj e) m hbig R

/-- i P1 + j P2. -/
def Mult2 (P1 P2 : M) (x : M) : Prop := ∃ i j : Nat, x = i • P1 + j • P2

theorem mult2_add {P1 P2 : M} (x y : M) : Mult2 P1 P2 x → Mult2 P1 P2 y → Mult2 P1 P2 (x + y) := by
  rintro ⟨i, j, rfl⟩ ⟨i', j', rfl⟩
  refine ⟨i + i', j + j', ?_⟩
  rw [add_nsmul, add_nsmul, add_assoc, add_assoc, AddCommMonoid.add_left_comm (j • P2)]

theorem mult2_neg {P1 P2 : M} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2) (h1 : n1 • P1 = 0)
    (h2 : n2 • P2 = 0) (x : M) : Mult2 P1 P2 x → Mult2 P1 P2 (-x) := by
  rintro ⟨i, j, rfl⟩
  exact ⟨n1 - i % n1, n2 - j % n2, by rw [AddCommGroup.neg_add, neg_mult hn1 h1, neg_mult hn2 h2]⟩

/-- Independence from a certificate: if i P1 = j P2 then n2 | j, when P2
has order n2 = prod qs and for each l in qs, (n2 / l) P2 is none of the
points of order l of <P1>, k (n1 / l) P1 (k < l). -/
theorem indep {P1 P2 : M} {n1 : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, Prime.IsPrime q) (hn1 : 0 < n1)
    (h1 : Order P1 n1) (h2 : Order P2 (Prime.prod qs)) (hdvd : ∀ l ∈ qs, l ∣ n1)
    (hcert : ∀ l ∈ qs, ∀ k, k < l → (Prime.prod qs / l) • P2 ≠ (k * (n1 / l)) • P1)
    {i j : Nat} (e : i • P1 = j • P2) : Prime.prod qs ∣ j := by
  let H : Nat → Prop := fun m => ∃ k : Nat, m • P2 = k • P1
  have hmul : ∀ c m, H m → H (c * m) := by
    rintro c m ⟨k, hk⟩; exact ⟨c * k, by rw [mul_nsmul, hk, ← mul_nsmul]⟩
  have hmod : ∀ m n, H m → H n → H (n % m) := by
    rintro m n ⟨km, hm⟩ ⟨kn, hn⟩
    have e1 : n • P2 = (n / m * km) • P1 + (n % m) • P2 := by
      conv => lhs; rw [← Nat.div_add_mod n m]
      rw [add_nsmul, Nat.mul_comm, mul_nsmul, hm, ← mul_nsmul]
    rw [hn] at e1
    refine ⟨kn + (n1 - (n / m * km) % n1), ?_⟩
    rw [add_nsmul, ← neg_mult hn1 h1.kill, e1, AddCommMonoid.add_comm ((n / m * km) • P1), add_assoc,
      AddCommGroup.add_neg_cancel, add_zero]
  have hgcd : ∀ m n, H m → H n → H (Nat.gcd m n) := by
    intro m n
    induction m, n using Nat.gcd.induction with
    | H0 n => intro _ h; rwa [Nat.gcd_zero_left]
    | H1 m n _ ih => intro hm hn; rw [Nat.gcd_rec]; exact ih (hmod m n hm hn) hm
  have N0 := Prime.prod_pos hq
  have hd := hgcd j _ ⟨i, e.symm⟩ ⟨0, by rw [h2.kill, zero_nsmul]⟩
  have gd : Nat.gcd j (Prime.prod qs) ∣ Prime.prod qs := Nat.gcd_dvd_right _ _
  by_cases eq : Nat.gcd j (Prime.prod qs) = Prime.prod qs
  · rw [← eq]; exact Nat.gcd_dvd_left _ _
  · exfalso
    have lt : Nat.gcd j (Prime.prod qs) < Prime.prod qs := by
      have := Nat.le_of_dvd N0 gd; omega
    obtain ⟨l, hl, hdl⟩ := Prime.proper_dvd qs hq _ gd lt
    obtain ⟨c, hc⟩ := hdl
    obtain ⟨k, hk⟩ : H (Prime.prod qs / l) := by rw [hc, Nat.mul_comm]; exact hmul c _ hd
    have lpos := (hq l hl).two_le
    have ldvd : l ∣ Prime.prod qs := Prime.dvd_prod hl
    have hlk : (l * k) • P1 = 0 := by
      rw [mul_nsmul, ← hk, ← mul_nsmul, Nat.mul_div_cancel' ldvd]; exact h2.kill
    have d1 := h1.dvd _ hlk
    obtain ⟨n1', hn1⟩ := hdvd l hl
    have n1l : n1 / l = n1' := by rw [hn1, Nat.mul_div_cancel_left _ (by omega)]
    rw [hn1] at d1
    have d2 : n1' ∣ k := Nat.dvd_of_mul_dvd_mul_left (by omega) d1
    obtain ⟨c', hc'⟩ := d2
    apply hcert l hl (c' % l) (Nat.mod_lt _ (by omega))
    rw [hk, hc', n1l]
    have e2 : n1' * c' = (c' / l) * n1 + (c' % l) * n1' := by
      conv => lhs; rw [← Nat.div_add_mod c' l]
      rw [hn1]; simp only [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm n1' (l * (c' / l)), Nat.mul_comm (c' % l) n1', Nat.mul_comm l (c' / l), Nat.mul_assoc]
    rw [e2, add_nsmul, mul_nsmul, h1.kill, nsmul_zero, zero_add]

theorem sub_eq_sub {a b c d : M} (h : a + b = c + d) : a + -c = d + -b := by
  have e1 : a + -c = (a + b) + (-b + -c) := by
    rw [← add_assoc, add_assoc a b, AddCommGroup.add_neg_cancel, add_zero]
  rw [e1, h, AddCommMonoid.add_comm c d, add_assoc, ← add_assoc c, AddCommMonoid.add_comm c,
    add_assoc (-b), AddCommGroup.add_neg_cancel, add_zero]

/-- i P1 + j P2 with i < n1, j < n2 are distinct. -/
theorem span2_inj {P1 P2 : M} {n1 : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, Prime.IsPrime q) (hn1 : 0 < n1)
    (h1 : Order P1 n1) (h2 : Order P2 (Prime.prod qs)) (hdvd : ∀ l ∈ qs, l ∣ n1)
    (hcert : ∀ l ∈ qs, ∀ k, k < l → (Prime.prod qs / l) • P2 ≠ (k * (n1 / l)) • P1)
    {ia ib ja jb : Nat} (hia : ia < n1) (hib : ib < n1) (hja : ja < Prime.prod qs) (hjb : jb < Prime.prod qs)
    (e : ia • P1 + ja • P2 = ib • P1 + jb • P2) : ia = ib ∧ ja = jb := by
  have e1 := sub_eq_sub e
  have n2pos := Prime.prod_pos hq
  rw [neg_mult hn1 h1.kill, neg_mult n2pos h2.kill, ← add_nsmul, ← add_nsmul] at e1
  have d := indep hq hn1 h1 h2 hdvd hcert e1
  rw [Nat.mod_eq_of_lt hja] at d
  obtain ⟨c, hc⟩ := d
  have hj : ja = jb := by
    rcases c with _ | _ | c
    · rw [Nat.mul_zero] at hc; omega
    · rw [Nat.zero_add, Nat.mul_one] at hc; omega
    · have : Prime.prod qs * 2 ≤ Prime.prod qs * (c + 1 + 1) :=
        Nat.mul_le_mul_left (Prime.prod qs) (show 2 ≤ c + 1 + 1 by omega)
      omega
  subst hj
  exact ⟨h1.inj hia hib ((AddCommGroup.add_left_inj _).1 e), rfl⟩

/-- Two independent points of orders n1 and n2 = prod qs, with B < 2 n1 n2,
generate everything. -/
theorem gen2 (code : M → Nat) (B : Nat) (hinj : ∀ x y, code x = code y → x = y) (hB : ∀ x, code x < B)
    {P1 P2 : M} {n1 : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, Prime.IsPrime q) (hn1 : 0 < n1)
    (h1 : Order P1 n1) (h2 : Order P2 (Prime.prod qs)) (hdvd : ∀ l ∈ qs, l ∣ n1)
    (hcert : ∀ l ∈ qs, ∀ k, k < l → (Prime.prod qs / l) • P2 ≠ (k * (n1 / l)) • P1)
    (hbig : B < 2 * (n1 * Prime.prod qs)) (R : M) : Mult2 P1 P2 R := by
  have n2pos := Prime.prod_pos hq
  have K := coset code B hinj hB (Mult2 P1 P2) mult2_add (mult2_neg hn1 n2pos h1.kill h2.kill) (n1 * Prime.prod qs)
    (fun k => (k / Prime.prod qs) • P1 + (k % Prime.prod qs) • P2)
    (fun k _ => ⟨_, _, rfl⟩)
    (by
      intro a b ha hb e
      have r := span2_inj hq hn1 h1 h2 hdvd hcert (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb))
        (Nat.mod_lt a n2pos) (Nat.mod_lt b n2pos) e
      rw [← Nat.div_add_mod a (Prime.prod qs), ← Nat.div_add_mod b (Prime.prod qs), r.1, r.2])
    2 hbig R
  obtain ⟨j, j0, j2, hj⟩ := K
  have : j = 1 := by omega
  subst this
  rwa [one_nsmul] at hj

end Abstract

/-! ## Counting the points of a curve -/

section Count
variable {α : Type} [CommRing α] [DecidableEq α]
open EcGroup

/-- y = -y on a field with 2 != 0 is y = 0; with codes: which of y, -y
has the smaller code. -/
def ybit (enc : α → Nat) (y : α) : Nat := if enc y < enc (-y) then 0 else 1

/-- O is 2 q; (x, y) is 2 enc(x) + ybit(y). -/
def code (enc : α → Nat) (q : Nat) : Pt α → Nat
  | .O => 2 * q
  | .P x y => 2 * enc x + ybit enc y

theorem code_lt (enc : α → Nat) (q : Nat) (henc : ∀ x, enc x < q) (p : Pt α) : code enc q p < 2 * q + 1 := by
  cases p with
  | O => simp only [code]; omega
  | P x y =>
    simp only [code, ybit]
    have := henc x
    split <;> omega

theorem code_inj (F : Fld α) (a b : α) (enc : α → Nat) (q : Nat) (henc : ∀ x, enc x < q)
    (hinj : ∀ x y, enc x = enc y → x = y) (p p' : Pt α) (hp : OnC a b p) (hp' : OnC a b p')
    (e : code enc q p = code enc q p') : p = p' := by
  cases p with
  | O =>
    cases p' with
    | O => rfl
    | P x y => simp only [code, ybit] at e; have := henc x; split at e <;> omega
  | P x y =>
    cases p' with
    | O => simp only [code, ybit] at e; have := henc x; split at e <;> omega
    | P x' y' =>
      simp only [code] at e
      have bx : ybit enc y < 2 := by unfold ybit; split <;> omega
      have bx' : ybit enc y' < 2 := by unfold ybit; split <;> omega
      have ex : enc x = enc x' := by omega
      have eb : ybit enc y = ybit enc y' := by omega
      have hx := hinj _ _ ex
      subst hx
      simp only [OnC] at hp hp'
      have m : (y - y') * (y + y') = 0 := by lin_comb hp, (-1) * hp'
      by_cases hs : y + y' = 0
      · have hy' : y' = -y := by lin_comb hs
        subst hy'
        have nn : -(-y) = y := by ring_eq
        unfold ybit at eb
        rw [nn] at eb
        by_cases c : enc y = enc (-y)
        · exact congrArg (Pt.P x) (hinj _ _ c)
        · split at eb <;> split at eb <;> first | omega | (exfalso; omega)
      · have := EcGroup.no_zero_div F m hs
        rw [Ring.sub_eq_zero_iff this]

end Count

/-! ## The affine law with checked slopes, for the kernel -/

section Comp
variable {α : Type} [CommRing α] [DecidableEq α]
open EcGroup

/-- `add` with the slope l = n * ci(d), kept only when l d = n. -/
def addC (ci : α → α) (a : α) : Pt α → Pt α → Option (Pt α)
  | .O, q => some q
  | .P x y, .O => some (.P x y)
  | .P x1 y1, .P x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 then some .O
      else
        let n := 3 * (x1 * x1) + a
        let l := n * ci (y1 + y1)
        if l * (y1 + y1) = n then some (.P (tx l x1 x2) (ty l x1 y1 x2)) else none
    else
      let n := y2 - y1
      let l := n * ci (x2 - x1)
      if l * (x2 - x1) = n then some (.P (tx l x1 x2) (ty l x1 y1 x2)) else none

/-- k p by double-and-add over the bits of k (f bits of fuel). -/
def smulC (ci : α → α) (a : α) (p : Pt α) : Nat → Nat → Option (Pt α)
  | 0, k => if k = 0 then some .O else none
  | f + 1, k =>
    if k = 0 then some .O
    else
      match smulC ci a p f (k / 2) with
      | none => none
      | some h =>
        match addC ci a h h with
        | none => none
        | some d => if k % 2 = 1 then addC ci a d p else some d

theorem addC_eq (F : Fld α) (a b : α) (ci : α → α) (p q r : Pt α) (hp : OnC a b p) (hq : OnC a b q)
    (h : addC ci a p q = some r) : r = add F a p q := by
  cases p with
  | O => simp only [addC] at h; cases h; simp
  | P x1 y1 =>
    cases q with
    | O => simp only [addC] at h; cases h; rfl
    | P x2 y2 =>
      simp only [addC] at h
      by_cases e : x1 = x2
      · rw [ite_eq_left e] at h
        by_cases o : y1 + y2 = 0
        · rw [ite_eq_left o] at h; cases h; exact (add_opp F a e o).symm
        · rw [ite_eq_right o] at h
          split at h
          · rename_i hl
            cases h
            have ey := dbl_y F a b hp hq e o
            subst e ey
            exact (add_dbl_of F a o hl).symm
          · cases h
      · rw [ite_eq_right e] at h
        split at h
        · rename_i hl; cases h; exact (add_chord_of F a e hl).symm
        · cases h

theorem smulC_eq (F : Fld α) (a b : α) (hE : Ell a b) (ci : α → α) (p : Pt α) (hp : OnC a b p) :
    ∀ f k r, smulC ci a p f k = some r → r = smul F a p k
  | 0, k, r, h => by
    unfold smulC at h
    split at h
    · rename_i hk; cases h; subst hk; rfl
    · cases h
  | f + 1, k, r, h => by
    unfold smulC at h
    split at h
    · rename_i hk; cases h; subst hk; rfl
    · rename_i hk
      split at h
      · cases h
      · rename_i hh eh
        have ih := smulC_eq F a b hE ci p hp f (k / 2) hh eh
        have hon : OnC a b hh := ih ▸ smul_on F a b p hp (k / 2)
        split at h
        · cases h
        · rename_i d ed
          have ed' := addC_eq F a b ci _ _ _ hon hon ed
          rw [ih, ← smul_add F a b hE p hp] at ed'
          have don : OnC a b d := ed' ▸ smul_on F a b p hp _
          split at h
          · rename_i odd
            have e2 := addC_eq F a b ci _ _ _ don hp h
            rw [e2, ed']
            have : k = k / 2 + k / 2 + 1 := by omega
            conv => rhs; rw [this]
            rfl
          · rename_i ev
            cases h
            rw [ed']
            congr 1
            omega

end Comp

/-! ## Jacobian coordinates, for the kernel

On y^2 = x^3 + b (a = 0). A triple (X, Y, Z) stands for O when Z = 0 and
for (X / Z^2, Y / Z^3) otherwise (`JRep`). Doubling and adding an affine
point need no inverse, so a scalar multiplication costs a few dozen field
products per bit; the results are compared with the affine law once, at
the end. -/

section Jac
variable {α : Type} [CommRing α] [DecidableEq α]
open EcGroup

structure J (α : Type) where
  X : α
  Y : α
  Z : α

def JRep (j : J α) : Pt α → Prop
  | .O => j.Z = 0
  | .P x y => j.Z ≠ 0 ∧ j.X = x * (j.Z * j.Z) ∧ j.Y = y * (j.Z * j.Z * j.Z)

/-- Doubling (dbl-2009-l with a = 0). -/
def jdbl (j : J α) : J α :=
  let XX := j.X * j.X
  let YY := j.Y * j.Y
  let S := 4 * j.X * YY
  let M := 3 * XX
  let X3 := M * M - 2 * S
  ⟨X3, M * (S - X3) - 8 * (YY * YY), 2 * j.Y * j.Z⟩

/-- j + (x2, y2). -/
def jadd (j : J α) (x2 y2 : α) : J α :=
  if j.Z = 0 then ⟨x2, y2, 1⟩
  else
    let ZZ := j.Z * j.Z
    let H := x2 * ZZ - j.X
    let R := y2 * (ZZ * j.Z) - j.Y
    if H = 0 then (if R = 0 then jdbl j else ⟨1, 1, 0⟩)
    else
      let HH := H * H
      let HHH := H * HH
      let V := j.X * HH
      let X3 := R * R - HHH - 2 * V
      ⟨X3, R * (V - X3) - j.Y * HHH, j.Z * H⟩

/-- k (x, y) by double-and-add over the low f bits of k. -/
def smulJ (x y : α) : Nat → Nat → J α
  | 0, _ => ⟨1, 1, 0⟩
  | f + 1, k =>
    let d := jdbl (smulJ x y f (k / 2))
    if k % 2 = 1 then jadd d x y else d

variable (F : Fld α) (b : α)

theorem jdbl_rep (j : J α) (p : Pt α) (hj : JRep j p) : JRep (jdbl j) (add F 0 p p) := by
  cases p with
  | O =>
    show (2 * j.Y * j.Z : α) = 0
    have h : j.Z = 0 := hj
    rw [h]; ring_eq
  | P x y =>
    obtain ⟨hz, hx, hy⟩ := hj
    obtain ⟨X, Y, Z⟩ := j
    simp only at hz hx hy
    subst hx hy
    by_cases o : y + y = 0
    · rw [add_opp F 0 rfl o]
      show (2 * (y * (Z * Z * Z)) * Z : α) = 0
      lin_comb (Z * Z * Z * Z) * o
    · have z3 : (2 * (y * (Z * Z * Z)) * Z : α) ≠ 0 := by
        have e : (2 * (y * (Z * Z * Z)) * Z : α) = (y + y) * (Z * Z * Z * Z) := by ring_eq
        rw [e]
        exact mul_ne F o (mul_ne F (mul_ne F (mul_ne F hz hz) hz) hz)
      have hl := slopeT_rel F 0 (x1 := x) o rfl
      rw [add_dbl F 0 rfl o]
      generalize slopeT F 0 x y = l at hl
      refine ⟨z3, ?_, ?_⟩
      · dsimp only [jdbl, tx]
        lin_comb (-2*Z^8*l*y - 3*Z^8*x^2) * hl
      · dsimp only [jdbl, tx, ty]
        lin_comb (4*Z^12*l^2*y^2 + 6*Z^12*l*x^2*y + 9*Z^12*x^4 - 12*Z^12*x*y^2) * hl

theorem jadd_rep (j : J α) (p : Pt α) (x2 y2 : α) (hj : JRep j p) (hp : OnC 0 b p) (hq : OnC 0 b (.P x2 y2)) :
    JRep (jadd j x2 y2) (add F 0 p (.P x2 y2)) := by
  cases p with
  | O =>
    have h : j.Z = 0 := hj
    simp only [jadd, h, ite_true, add_O_left]
    exact ⟨F.one_ne, by dsimp only; ring_eq, by dsimp only; ring_eq⟩
  | P x y =>
    obtain ⟨hz, hx, hy⟩ := hj
    obtain ⟨X, Y, Z⟩ := j
    simp only at hz hx hy
    subst hx hy
    unfold jadd
    simp only [hz, ite_false]
    have zz : (Z * Z : α) ≠ 0 := mul_ne F hz hz
    have hH : (x2 * (Z * Z) - x * (Z * Z) : α) = (x2 - x) * (Z * Z) := by ring_eq
    have hR : (y2 * (Z * Z * Z) - y * (Z * Z * Z) : α) = (y2 - y) * (Z * Z * Z) := by ring_eq
    rw [hH, hR]
    by_cases ex : x = x2
    · subst ex
      have h0 : ((x - x) * (Z * Z) : α) = 0 := by ring_eq
      rw [ite_eq_left h0]
      by_cases ey : y = y2
      · subst ey
        have r0 : ((y - y) * (Z * Z * Z) : α) = 0 := by ring_eq
        rw [ite_eq_left r0]
        exact jdbl_rep F _ _ ⟨hz, rfl, rfl⟩
      · have r0 : ¬ ((y2 - y) * (Z * Z * Z) : α) = 0 := by
          intro h
          have := no_zero_div F h (mul_ne F zz hz)
          exact ey (Ring.sub_eq_zero_iff this).symm
        rw [ite_eq_right r0]
        have o : y + y2 = 0 := by
          simp only [OnC] at hp hq
          have m : (y - y2) * (y + y2) = 0 := by lin_comb hp, (-1) * hq
          exact no_zero_div F (by lin_comb m) (fun h => ey (Ring.sub_eq_zero_iff h))
        rw [add_opp F 0 rfl o]
        rfl
    · have h0 : ¬ ((x2 - x) * (Z * Z) : α) = 0 := mul_ne F (sub_ne ex) zz
      rw [ite_eq_right h0]
      have hl := slopeC_rel (y1 := y) (y2 := y2) F ex
      rw [add_chord F 0 ex]
      generalize slopeC F x y x2 y2 = l at hl
      refine ⟨mul_ne F hz h0, ?_, ?_⟩
      · dsimp only [tx]
        lin_comb (Z^6*y - Z^6*y2 + l*(Z^6*x - Z^6*x2)) * hl
      · dsimp only [tx, ty]
        lin_comb (-2*Z^9*x^3 + 3*Z^9*x^2*x2 - Z^9*x2^3 + Z^9*y^2 - 2*Z^9*y*y2 + Z^9*y2^2
          + l^2*(Z^9*x^2 - 2*Z^9*x*x2 + Z^9*x2^2) + l*(Z^9*x*y - Z^9*x*y2 - Z^9*x2*y + Z^9*x2*y2)) * hl

theorem smulJ_rep (hE : Ell 0 b) (x y : α) (hp : OnC 0 b (.P x y)) :
    ∀ f k, k < 2 ^ f → JRep (smulJ x y f k) (smul F 0 (.P x y) k)
  | 0, k, hk => by
    have : k = 0 := by rw [Nat.pow_zero] at hk; omega
    subst this; show (0 : α) = 0; rfl
  | f + 1, k, hk => by
    have ih := smulJ_rep hE x y hp f (k / 2) (by rw [Nat.pow_succ] at hk; omega)
    have hd := jdbl_rep F _ _ ih
    rw [← smul_add F 0 b hE _ hp] at hd
    simp only [smulJ]
    split
    · have e := jadd_rep F b _ _ x y hd (smul_on F 0 b _ hp _) hp
      have : k = k / 2 + k / 2 + 1 := by omega
      have e2 : smul F 0 (.P x y) k = add F 0 (smul F 0 (.P x y) (k / 2 + k / 2)) (.P x y) := by
        conv => lhs; rw [this]
        rfl
      rw [e2]
      exact e
    · have : k = k / 2 + k / 2 := by omega
      have e2 : smul F 0 (.P x y) k = smul F 0 (.P x y) (k / 2 + k / 2) := by
        conv => lhs; rw [this]
      rw [e2]
      exact hd

/-- Reading a Jacobian result: O. -/
theorem rep_O {j : J α} {p : Pt α} (h : JRep j p) (hz : j.Z = 0) : p = .O := by
  cases p with
  | O => rfl
  | P x y => exact absurd hz h.1

/-- Reading a Jacobian result: not O. -/
theorem rep_ne {j : J α} {p : Pt α} (h : JRep j p) (hz : j.Z ≠ 0) : p ≠ .O := by
  cases p with
  | O => exact absurd h hz
  | P x y => intro e; cases e

/-- Reading a Jacobian result: the affine point (x', y'). -/
theorem rep_pt (F : Fld α) {j : J α} {p : Pt α} {x' y' : α} (h : JRep j p) (hz : j.Z ≠ 0)
    (hx : j.X = x' * (j.Z * j.Z)) (hy : j.Y = y' * (j.Z * j.Z * j.Z)) : p = .P x' y' := by
  cases p with
  | O => exact absurd h hz
  | P x y =>
    obtain ⟨_, ex, ey⟩ := h
    have zz := mul_ne F hz hz
    have e1 : x = x' := cancelN F zz (by lin_comb (-1) * ex, hx)
    have e2 : y = y' := cancelN F (mul_ne F zz hz) (by lin_comb (-1) * ey, hy)
    rw [e1, e2]

/-- (x, y) as the triple (x, y, 1). -/
theorem rep_one (F : Fld α) (x y : α) : JRep (⟨x, y, 1⟩ : J α) (.P x y) :=
  ⟨F.one_ne, by dsimp only; ring_eq, by dsimp only; ring_eq⟩

/-- j stands for (x, y). -/
def JIs (j : J α) (x y : α) : Prop := j.Z ≠ 0 ∧ j.X = x * (j.Z * j.Z) ∧ j.Y = y * (j.Z * j.Z * j.Z)
/-- j does not stand for (x, y). -/
def JNot (j : J α) (x y : α) : Prop := j.Z = 0 ∨ ¬ (j.X = x * (j.Z * j.Z) ∧ j.Y = y * (j.Z * j.Z * j.Z))

instance (j : J α) (x y : α) : Decidable (JIs j x y) := by unfold JIs; infer_instance
instance (j : J α) (x y : α) : Decidable (JNot j x y) := by unfold JNot; infer_instance

theorem rep_not (F : Fld α) {j : J α} {p : Pt α} {x' y' : α} (h : JRep j p) (hn : JNot j x' y') : p ≠ .P x' y' := by
  intro e
  subst e
  obtain ⟨hz, hx, hy⟩ := h
  rcases hn with h0 | h1
  · exact hz h0
  · exact h1 ⟨by rw [hx], by rw [hy]⟩

end Jac

/-! ## Kernel checks as statements about the group -/

section Group
open EcGroup EcModule
variable {α : Type} [CommRing α] [DecidableEq α] (F : Fld α) (b : α) (hE : Ell 0 b)

/-- A point of the curve as an element of the group. -/
abbrev mkP {a : α} (x y : α) (h : OnC a b (.P x y)) : E F a b := ⟨.P x y, h⟩

include hE in
theorem nsmulJ_O {x y : α} (hp : OnC 0 b (.P x y)) (f k : Nat) (hk : k < 2 ^ f)
    (h : (smulJ x y f k).Z = 0) : k • mkP F b x y hp = 0 :=
  EcModule.ext (rep_O (smulJ_rep F b hE x y hp f k hk) h)

include hE in
theorem nsmulJ_ne {x y : α} (hp : OnC 0 b (.P x y)) (f k : Nat) (hk : k < 2 ^ f)
    (h : (smulJ x y f k).Z ≠ 0) : k • mkP F b x y hp ≠ 0 := fun e =>
  rep_ne (smulJ_rep F b hE x y hp f k hk) h (congrArg Subtype.val e)

include hE in
theorem nsmulJ_pt {x y x' y' : α} (hp : OnC 0 b (.P x y)) (hq : OnC 0 b (.P x' y')) (f k : Nat) (hk : k < 2 ^ f)
    (h : JIs (smulJ x y f k) x' y') : k • mkP F b x y hp = ⟨.P x' y', hq⟩ :=
  EcModule.ext (rep_pt F (smulJ_rep F b hE x y hp f k hk) h.1 h.2.1 h.2.2)

include hE in
theorem nsmulJ_not {x y x' y' : α} (hp : OnC 0 b (.P x y)) (hq : OnC 0 b (.P x' y')) (f k : Nat) (hk : k < 2 ^ f)
    (h : JNot (smulJ x y f k) x' y') : k • mkP F b x y hp ≠ ⟨.P x' y', hq⟩ := fun e =>
  rep_not F (smulJ_rep F b hE x y hp f k hk) h (congrArg Subtype.val e)

theorem addJ_pt {x1 y1 x2 y2 x3 y3 : α} (h1 : OnC 0 b (.P x1 y1)) (h2 : OnC 0 b (.P x2 y2))
    (h3 : OnC 0 b (.P x3 y3)) (h : JIs (jadd ⟨x1, y1, 1⟩ x2 y2) x3 y3) :
    mkP F b x1 y1 h1 + mkP F b x2 y2 h2 = mkP F b x3 y3 h3 :=
  EcModule.ext (rep_pt F (jadd_rep F b _ _ x2 y2 (rep_one F x1 y1) h1 h2) h.1 h.2.1 h.2.2)

/-- The points of E F a b have codes below 2 q + 1. -/
def codeE {a : α} (enc : α → Nat) (q : Nat) (p : E F a b) : Nat := code enc q p.1

theorem codeE_inj {a : α} (enc : α → Nat) (q : Nat) (henc : ∀ x, enc x < q) (hinj : ∀ x y, enc x = enc y → x = y)
    (p p' : E F a b) (e : codeE F b enc q p = codeE F b enc q p') : p = p' :=
  EcModule.ext (code_inj F a b enc q henc hinj p.1 p'.1 p.2 p'.2 e)

theorem codeE_lt {a : α} (enc : α → Nat) (q : Nat) (henc : ∀ x, enc x < q) (p : E F a b) :
    codeE F b enc q p < 2 * q + 1 := code_lt enc q henc p.1

end Group

/-! ## Codes of Fp and Fp2 -/

section Enc
variable {n : Nat} [NeZero n]

def enc1 (z : Fin n) : Nat := z.val
theorem enc1_lt (z : Fin n) : enc1 z < n := z.isLt
theorem enc1_inj (x y : Fin n) (h : enc1 x = enc1 y) : x = y := Fin.ext h

def enc2 (z : Circuit.F2 (Fin n)) : Nat := z.a.val * n + z.b.val
theorem enc2_lt (z : Circuit.F2 (Fin n)) : enc2 z < n * n := by
  unfold enc2
  have h1 := z.a.isLt
  have h2 := z.b.isLt
  have : z.a.val * n + n ≤ n * n := by
    rw [Nat.mul_comm n n]
    have := Nat.mul_le_mul_right n (show z.a.val + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  omega
theorem enc2_inj (x y : Circuit.F2 (Fin n)) (h : enc2 x = enc2 y) : x = y := by
  unfold enc2 at h
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have m : ∀ z : Circuit.F2 (Fin n), (z.a.val * n + z.b.val) % n = z.b.val ∧ (z.a.val * n + z.b.val) / n = z.a.val := by
    intro z
    have hz := z.b.isLt
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt hz, Nat.zero_add]
  have e1 := congrArg (· % n) h
  have e2 := congrArg (· / n) h
  simp only [(m x).1, (m y).1] at e1
  simp only [(m x).2, (m y).2] at e2
  apply Circuit.F2.ext
  · exact Fin.ext e2
  · exact Fin.ext e1

end Enc

end Hyperdrive.PrecompileProof.EcCount
