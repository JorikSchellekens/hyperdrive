import Hyperdrive.Precompiles.BlsMapRef
import Hyperdrive.Precompiles.Field

/-!
# Fermat's little theorem, fast powers, and polynomial identities by computation

Tools for BlsMap.lean, independent of the curve:

- `Fermat.fermat`: a^(p - 1) = 1 in `Fin p` for p prime and a != 0 (the
  product of the nonzero residues is unchanged when each is multiplied by
  a: a permutation, `List.Perm.foldl_eq'`). `Fermat.mul_eq_zero`: no zero
  divisors. `Fermat.fpow`: x^e by square and multiply over the bits of e,
  equal to `x ^ e` (`fpow_eq`), so the kernel can evaluate a power of a
  constant with a 381-bit exponent.
- `BlsPoly`: univariate polynomials as coefficient lists, lowest degree
  first, over Fp (`List Nat`, `pmul`, `padd`, `pscale`) and over Fp2
  (`List (Nat × Nat)`, `pmul2`, ...), with `peval`/`peval2` (k0 + x (k1 +
  x (...)) = sum of k_i x^i) a ring homomorphism (`peval_pmul`, ...). A
  polynomial identity between products is then one list equality that
  the kernel decides (`decide +kernel`, Nat arithmetic is GMP-backed).
  For the 11-isogeny's degree-63 identity this takes seconds; `ring_eq` on
  the same goal did not finish in six minutes (measured, then stopped).
- `ev_eq`, `ev2_eq`: the generator's Horner evaluation (`BlsMapRef.ev`)
  is `peval`; `rfcPoly_eq`: `peval` is RFC 9380's sum of k_i x^i.
-/

namespace Hyperdrive.PrecompileProof.Fermat

open Hyperdrive.PrecompileProof Circuit
open Lean.Grind

variable {p : Nat} [NeZero p]

theorem pow_mul' {α : Type} [CommRing α] (a : α) (m k : Nat) : a ^ (m * k) = (a ^ m) ^ k := by
  induction k with
  | zero => simp [Semiring.pow_zero]
  | succ k ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem zero_pow' {α : Type} [CommRing α] (k : Nat) : (0 : α) ^ (k + 1) = 0 := by
  rw [Semiring.pow_succ]; grind

/-- No zero divisors in Fin p, p prime. -/
theorem mul_eq_zero (hp : Prime.IsPrime p) {x y : Fin p} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hi := mul_inv hp x hx
    have : y = inv x * (x * y) := by
      have : inv x * (x * y) = (x * inv x) * y := by grind
      rw [this, hi]; grind
    rw [this, h]; grind

theorem mul_ne_zero (hp : Prime.IsPrime p) {x y : Fin p} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h; rcases mul_eq_zero hp h with h | h <;> contradiction

/-- The nonzero residues. -/
def units (p : Nat) [NeZero p] : List (Fin p) := (List.finRange p).filter (fun x => decide (x ≠ 0))

theorem mem_units (x : Fin p) : x ∈ units p ↔ x ≠ 0 := by
  simp [units, List.mem_filter, List.mem_finRange]

theorem units_nodup : (units p).Nodup := (List.nodup_finRange p).filter _

theorem units_length : (units p).length = p - 1 := by
  have h := List.length_eq_countP_add_countP (fun x : Fin p => decide (x ≠ 0)) (l := List.finRange p)
  rw [List.length_finRange, List.countP_eq_length_filter] at h
  have h0 : List.countP (fun x : Fin p => ¬ decide (x ≠ 0)) (List.finRange p) = 1 := by
    have : List.countP (fun x : Fin p => ¬ decide (x ≠ 0)) (List.finRange p) = (List.finRange p).count 0 := by
      unfold List.count
      apply List.countP_congr
      intro x _
      simp
    rw [this, (List.nodup_finRange p).count_of_mem (List.mem_finRange 0)]
  unfold units
  omega

/-- The product of a list. -/
def prod (l : List (Fin p)) : Fin p := l.foldl (· * ·) 1

theorem foldl_mul (l : List (Fin p)) (z : Fin p) : l.foldl (· * ·) z = z * prod l := by
  induction l generalizing z with
  | nil => simp [prod]; grind
  | cons x l ih =>
    simp only [List.foldl, prod]
    rw [ih, ih (1 * x)]; grind

theorem prod_cons (x : Fin p) (l : List (Fin p)) : prod (x :: l) = x * prod l := by
  show l.foldl (· * ·) (1 * x) = x * prod l
  rw [foldl_mul]; grind

theorem prod_map_mul (a : Fin p) (l : List (Fin p)) : prod (l.map (a * ·)) = a ^ l.length * prod l := by
  induction l with
  | nil => show (1 : Fin p) = a ^ 0 * 1; rw [Semiring.pow_zero]; grind
  | cons x l ih =>
    rw [List.map_cons, prod_cons, prod_cons, ih, List.length_cons, Semiring.pow_succ]; grind

theorem one_ne_zero (hp : Prime.IsPrime p) : (1 : Fin p) ≠ 0 := by
  intro h1
  have h := congrArg Fin.val h1
  have : ((1 : Fin p) : Nat) = 1 % p := rfl
  have h2 := hp.two_le
  rw [this, Nat.mod_eq_of_lt (by omega)] at h
  exact absurd h (by simp)

theorem prod_ne_zero (hp : Prime.IsPrime p) (l : List (Fin p)) (h : ∀ x ∈ l, x ≠ 0) : prod l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero hp
  | cons x l ih =>
    rw [prod_cons]
    have hx := h x (List.mem_cons_self ..)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact mul_ne_zero hp hx hl

/-- Fermat's little theorem in Fin p: a^(p - 1) = 1 for a ≠ 0. -/
theorem fermat (hp : Prime.IsPrime p) (a : Fin p) (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  have hai := mul_inv hp a ha
  have inj : ∀ x y : Fin p, a * x = a * y → x = y := by
    intro x y h
    have : inv a * (a * x) = inv a * (a * y) := by rw [h]
    have e : ∀ z : Fin p, inv a * (a * z) = z := by intro z; grind
    rwa [e, e] at this
  have perm : List.Perm ((units p).map (a * ·)) (units p) := by
    rw [List.perm_iff_count]
    intro b
    have nd : ((units p).map (a * ·)).Nodup := List.Pairwise.map _ (fun x y h e => h (inj x y e)) units_nodup
    rw [nd.count, units_nodup.count]
    congr 1
    apply propext
    rw [mem_units, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_units] at hx
      exact mul_ne_zero hp ha hx
    · intro hb
      refine ⟨inv a * b, (mem_units _).2 ?_, ?_⟩
      · intro h0
        have : b = a * (inv a * b) := by grind
        rw [h0] at this; apply hb; rw [this]; grind
      · grind
  have e1 : prod ((units p).map (a * ·)) = prod (units p) := by
    unfold prod
    exact perm.foldl_eq' (fun x _ y _ z => by grind) 1
  rw [prod_map_mul, units_length] at e1
  have hP := prod_ne_zero hp (units p) (fun x hx => (mem_units x).1 hx)
  have hPi := mul_inv hp _ hP
  have : a ^ (p - 1) = a ^ (p - 1) * prod (units p) * inv (prod (units p)) := by grind
  rw [this, e1, hPi]


/-- x^e by square and multiply over the low f bits of e. -/
def fpow (x : Fin p) : Nat → Nat → Fin p
  | 0, _ => 1
  | f + 1, e =>
    let r := fpow x f (e / 2)
    if e % 2 = 1 then r * r * x else r * r

theorem fpow_eq (x : Fin p) (f e : Nat) (h : e < 2 ^ f) : fpow x f e = x ^ e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simp at h; omega
    subst this
    show (1 : Fin p) = x ^ 0
    rw [Semiring.pow_zero]
  | succ f ih =>
    have h2 : e / 2 < 2 ^ f := by rw [Nat.pow_succ] at h; omega
    have hx : x ^ e = x ^ (e / 2) * x ^ (e / 2) * x ^ (e % 2) := by
      rw [← Semiring.pow_add, ← Semiring.pow_add]
      congr 1; omega
    simp only [fpow]
    rw [ih _ h2, hx]
    split
    · rename_i h1; rw [h1, Semiring.pow_one]
    · rename_i h1
      have : e % 2 = 0 := by omega
      rw [this, Semiring.pow_zero]; grind

end Hyperdrive.PrecompileProof.Fermat

namespace Hyperdrive.PrecompileProof.BlsPoly

open Hyperdrive.PrecompileProof Circuit
open Lean.Grind

set_option linter.unusedSectionVars false

variable {n : Nat} [NeZero n]

/-! ## Univariate polynomials as coefficient lists (lowest degree first) -/

def padd (n : Nat) : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) % n :: padd n p q

def pscale (n : Nat) (c : Nat) (q : List Nat) : List Nat := q.map (fun b => c * b % n)

def pmul (n : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => padd n (pscale n a q) (0 :: pmul n p q)

/-- k0 + x (k1 + x (k2 + ...)) = sum of k_i x^i. -/
def peval (l : List Nat) (x : Fin n) : Fin n :=
  match l with
  | [] => 0
  | a :: l => cst a + x * peval l x

theorem cst_add (a b : Nat) : (cst ((a + b) % n) : Fin n) = cst a + cst b := by
  apply Fin.ext; simp [cst, Fin.val_add, Fin.ofNat, Nat.add_mod]

theorem cst_mul (a b : Nat) : (cst (a * b % n) : Fin n) = cst a * cst b := by
  apply Fin.ext; simp [cst, Fin.val_mul, Fin.ofNat, Nat.mul_mod]

theorem cst_zero : (cst 0 : Fin n) = 0 := rfl

theorem peval_padd (p q : List Nat) (x : Fin n) : peval (padd n p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil => simp only [padd, peval]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [padd, peval]; grind
    | cons b q => simp only [padd, peval]; rw [cst_add, ih]; grind

theorem peval_pscale (c : Nat) (q : List Nat) (x : Fin n) : peval (pscale n c q) x = cst c * peval q x := by
  induction q with
  | nil => simp only [pscale, List.map, peval]; grind
  | cons b q ih =>
    simp only [pscale, List.map, peval] at *
    rw [cst_mul, ih]; grind

theorem peval_pmul (p q : List Nat) (x : Fin n) : peval (pmul n p q) x = peval p x * peval q x := by
  induction p with
  | nil => simp only [pmul, peval]; grind
  | cons a p ih =>
    simp only [pmul, peval]
    rw [peval_padd, peval_pscale]
    simp only [peval]
    rw [ih, cst_zero]; grind


/-! ## The generator's Horner evaluation is the polynomial -/

open BlsMapRef

theorem horner_append (acc : Fin n) (l : List Nat) (k : Nat) (x : Fin n) :
    horner acc (l ++ [k]) x = horner acc l x * x + cst k := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => exact ih _

theorem ev_cons (k : Nat) (ks : List Nat) (x : Fin n) : ev (k :: ks) x = ev ks x * x + cst k := by
  unfold ev
  rw [List.reverse_cons]
  cases h : ks.reverse with
  | nil => simp only [List.nil_append, horner, cst_zero]; grind
  | cons t r => simp only [List.cons_append, horner_append]

theorem ev_eq (ks : List Nat) (x : Fin n) : ev ks x = peval ks x := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [ev_cons, ih]; simp only [peval]; grind


/-- The 11-isogeny's defining identity, as coefficient lists (RFC 9380 E.2
constants): g'(x) y_num^2 x_den^3 = (x_num^3 + 4 x_den^3) y_den^2, with
g'(x) = x^3 + A' x + B'. -/
theorem g1_iso_poly :
    pmul blsP [B1, A1, 0, 1] (pmul blsP g1yn (pmul blsP g1yn (pmul blsP (g1xd ++ [1]) (pmul blsP (g1xd ++ [1]) (g1xd ++ [1]))))) =
    pmul blsP (padd blsP (pmul blsP g1xn (pmul blsP g1xn g1xn)) (pscale blsP 4 (pmul blsP (g1xd ++ [1]) (pmul blsP (g1xd ++ [1]) (g1xd ++ [1])))))
      (pmul blsP (g1yd ++ [1]) (g1yd ++ [1])) := by decide +kernel


/-! ## RFC 9380's form: the sum of k_i x^i -/

/-- k_i x^i + k_(i+1) x^(i+1) + ... -/
def psum (ks : List Nat) (i : Nat) (x : Fin n) : Fin n :=
  match ks with
  | [] => 0
  | k :: ks => cst k * x ^ i + psum ks (i + 1) x

/-- RFC 9380's polynomial sum of k_i x^i over i. -/
def rfcPoly (ks : List Nat) (x : Fin n) : Fin n := psum ks 0 x

theorem psum_eq (ks : List Nat) (i : Nat) (x : Fin n) : psum ks i x = x ^ i * peval ks x := by
  induction ks generalizing i with
  | nil => simp only [psum, peval]; grind
  | cons k ks ih =>
    simp only [psum, peval]
    rw [ih, Semiring.pow_succ]; ring_eq

theorem rfcPoly_eq (ks : List Nat) (x : Fin n) : rfcPoly ks x = peval ks x := by
  unfold rfcPoly; rw [psum_eq, Semiring.pow_zero]; grind

/-- A monic polynomial: x^m + sum of k_i x^i for i < m = length ks. -/
theorem peval_monic (ks : List Nat) (x : Fin n) : peval (ks ++ [1]) x = x ^ ks.length + peval ks x := by
  induction ks with
  | nil => show cst 1 + x * 0 = x ^ 0 + 0; rw [Semiring.pow_zero]; rw [cst_ofNat]; grind
  | cons k ks ih =>
    simp only [List.cons_append, peval, List.length_cons]
    rw [ih, Semiring.pow_succ]; ring_eq

/-! ## Polynomials over Fp2 -/

open Field

def c2add (n : Nat) (a b : Nat × Nat) : Nat × Nat := ((a.1 + b.1) % n, (a.2 + b.2) % n)
def c2mul (n : Nat) (a b : Nat × Nat) : Nat × Nat :=
  ((a.1 * b.1 + (n - a.2 * b.2 % n)) % n, (a.1 * b.2 + a.2 * b.1) % n)

def padd2 (n : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => c2add n a b :: padd2 n p q

def pscale2 (n : Nat) (c : Nat × Nat) (q : List (Nat × Nat)) : List (Nat × Nat) := q.map (c2mul n c)

def pmul2 (n : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | a :: p, q => padd2 n (pscale2 n a q) ((0, 0) :: pmul2 n p q)

def peval2 (l : List (Nat × Nat)) (x : F2 (Fin n)) : F2 (Fin n) :=
  match l with
  | [] => 0
  | a :: l => Ref.cst2 a + x * peval2 l x

theorem cst_mod (v : Nat) : (cst (v % n) : Fin n) = cst v := by
  apply Fin.ext; simp [cst, Fin.ofNat]

theorem cst_negmod (v : Nat) : (cst (n - v % n) : Fin n) = -cst v := by
  apply Fin.ext; simp [cst, Fin.ofNat, Fin.neg_def]

theorem cst2_add (a b : Nat × Nat) : (Ref.cst2 (c2add n a b) : F2 (Fin n)) = Ref.cst2 a + Ref.cst2 b := by
  simp only [Ref.cst2, c2add, cst_add, add_def]

theorem cst2_mul (a b : Nat × Nat) : (Ref.cst2 (c2mul n a b) : F2 (Fin n)) = Ref.cst2 a * Ref.cst2 b := by
  simp only [Ref.cst2, c2mul, cst_add, mul_def, cst_negmod]
  rw [← cst_mod (a.2 * b.2), cst_mul, ← cst_mod (a.1 * b.1), cst_mul, ← cst_mod (a.1 * b.2), cst_mul,
    ← cst_mod (a.2 * b.1), cst_mul]
  congr 1; grind

theorem cst2_zero : (Ref.cst2 (0, 0) : F2 (Fin n)) = 0 := rfl

theorem peval2_padd (p q : List (Nat × Nat)) (x : F2 (Fin n)) :
    peval2 (padd2 n p q) x = peval2 p x + peval2 q x := by
  induction p generalizing q with
  | nil => simp only [padd2, peval2]; ring_eq
  | cons a p ih =>
    cases q with
    | nil => simp only [padd2, peval2]; ring_eq
    | cons b q => simp only [padd2, peval2]; rw [cst2_add, ih]; ring_eq

theorem peval2_pscale (c : Nat × Nat) (q : List (Nat × Nat)) (x : F2 (Fin n)) :
    peval2 (pscale2 n c q) x = Ref.cst2 c * peval2 q x := by
  induction q with
  | nil => simp only [pscale2, List.map, peval2]; ring_eq
  | cons b q ih =>
    simp only [pscale2, List.map, peval2] at *
    rw [cst2_mul, ih]; ring_eq

theorem peval2_pmul (p q : List (Nat × Nat)) (x : F2 (Fin n)) :
    peval2 (pmul2 n p q) x = peval2 p x * peval2 q x := by
  induction p with
  | nil => simp only [pmul2, peval2]; ring_eq
  | cons a p ih =>
    simp only [pmul2, peval2]
    rw [peval2_padd, peval2_pscale]
    simp only [peval2]
    rw [ih, cst2_zero]; ring_eq

theorem peval2_pad (l : List (Nat × Nat)) (x : F2 (Fin n)) : peval2 (l ++ [(0, 0)]) x = peval2 l x := by
  induction l with
  | nil => simp only [List.nil_append, peval2]; rw [cst2_zero]; ring_eq
  | cons a l ih => simp only [List.cons_append, peval2]; rw [ih]

theorem horner2_append (acc : F2 (Fin n)) (l : List (Nat × Nat)) (k : Nat × Nat) (x : F2 (Fin n)) :
    horner2 acc (l ++ [k]) x = horner2 acc l x * x + Ref.cst2 k := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => exact ih _

theorem ev2_cons (k : Nat × Nat) (ks : List (Nat × Nat)) (x : F2 (Fin n)) :
    ev2 (k :: ks) x = ev2 ks x * x + Ref.cst2 k := by
  unfold ev2
  rw [List.reverse_cons]
  cases h : ks.reverse with
  | nil => simp only [List.nil_append, horner2, cst2_zero]; ring_eq
  | cons t r => simp only [List.cons_append, horner2_append]

theorem ev2_eq (ks : List (Nat × Nat)) (x : F2 (Fin n)) : ev2 ks x = peval2 ks x := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [ev2_cons, ih]; simp only [peval2]; ring_eq


/-- RFC 9380's sum of k_i x^i over Fp2. -/
def psum2 (ks : List (Nat × Nat)) (i : Nat) (x : F2 (Fin n)) : F2 (Fin n) :=
  match ks with
  | [] => 0
  | k :: ks => Ref.cst2 k * x ^ i + psum2 ks (i + 1) x

def rfcPoly2 (ks : List (Nat × Nat)) (x : F2 (Fin n)) : F2 (Fin n) := psum2 ks 0 x

theorem psum2_eq (ks : List (Nat × Nat)) (i : Nat) (x : F2 (Fin n)) : psum2 ks i x = x ^ i * peval2 ks x := by
  induction ks generalizing i with
  | nil => simp only [psum2, peval2]; ring_eq
  | cons k ks ih =>
    simp only [psum2, peval2]
    rw [ih, Semiring.pow_succ]; ring_eq

theorem rfcPoly2_eq (ks : List (Nat × Nat)) (x : F2 (Fin n)) : rfcPoly2 ks x = peval2 ks x := by
  unfold rfcPoly2; rw [psum2_eq, Semiring.pow_zero]; ring_eq

theorem peval2_monic (ks : List (Nat × Nat)) (x : F2 (Fin n)) :
    peval2 (ks ++ [(1, 0)]) x = x ^ ks.length + peval2 ks x := by
  induction ks with
  | nil =>
    show Ref.cst2 (1, 0) + x * 0 = x ^ 0 + 0
    rw [Semiring.pow_zero]
    show (1 : F2 (Fin n)) + x * 0 = 1 + 0
    ring_eq
  | cons k ks ih =>
    simp only [List.cons_append, peval2, List.length_cons]
    rw [ih, Semiring.pow_succ]; ring_eq

/-- The 3-isogeny's identity (RFC 9380 E.3): g'(x) y_num^2 x_den^3 =
(x_num^3 + 4 (1 + I) x_den^3) y_den^2. -/
theorem g2_iso_poly :
    pmul2 blsP [B2, A2, (0, 0), (1, 0)] (pmul2 blsP g2yn (pmul2 blsP g2yn (pmul2 blsP (g2xd ++ [(1, 0)])
      (pmul2 blsP (g2xd ++ [(1, 0)]) (g2xd ++ [(1, 0)]))))) =
    pmul2 blsP (padd2 blsP (pmul2 blsP g2xn (pmul2 blsP g2xn g2xn)) (pscale2 blsP (4, 4)
      (pmul2 blsP (g2xd ++ [(1, 0)]) (pmul2 blsP (g2xd ++ [(1, 0)]) (g2xd ++ [(1, 0)])))))
      (pmul2 blsP (g2yd ++ [(1, 0)]) (g2yd ++ [(1, 0)])) := by decide +kernel


end Hyperdrive.PrecompileProof.BlsPoly
