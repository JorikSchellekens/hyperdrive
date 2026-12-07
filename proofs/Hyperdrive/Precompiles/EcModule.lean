import Hyperdrive.Precompiles.EcScalar
import Hyperdrive.Precompiles.BlsMapField

/-!
# The points of a curve as a Z-module, and linear certificates

Tools for the G2 files (BlsG2.lean, G2Subgroup.lean), independent of the
curve:

- `E F a b`: the points of y^2 = x^3 + a x + b (O included) as a subtype
  of `EcGroup.Pt`, with `+` the affine law `EcGroup.add`, `-` its
  negation, `n • p` EcScalar's `smul`, and k • p for k an integer
  (-k • p = -(k • p)). Given associativity (`EcGroup.Assoc`, a
  hypothesis), `intModule hA` makes it a `Lean.Grind.IntModule` (an
  abelian group), so Lean core's module lemmas (`IntModule.mul_zsmul`,
  `zsmul_add`, `neg_zsmul`, ...) apply.
- `ev v A` = sum of v_i • A i for an integer vector v; `vadd`, `vsmul`,
  `lin` the vector operations it turns into the group's (`ev_vadd`,
  `ev_vsmul`, `ev_lin`). `cert`: if every relation vector evaluates to 0
  and g is a combination of them (an equation of integer lists that the
  kernel decides), g evaluates to 0. This is how an identity between
  endomorphisms (a polynomial identity in psi with 600-bit coefficients)
  is checked: one list equality, no group algebra by hand.
- `map_add`: a map (x, y) -> (s(x) u, s(y) v) with s an injective ring
  map and v^2 = u^3, u invertible, is a homomorphism of the affine law of
  y^2 = x^3 + b (a = 0). psi of RFC 9380 G.3 (s = Frobenius, BlsG2.lean)
  is one.
- `fld2`: Fp2 = Fp[u]/(u^2 + 1) is a field (`EcGroup.Fld`, inverse
  (a - b u)/(a^2 + b^2)) when p is prime and -1 is not a square mod p
  (p = 3 mod 4: bn254 and bls12-381).
-/

namespace Hyperdrive.PrecompileProof.EcModule

open Hyperdrive.PrecompileProof
open Lean.Grind EcGroup

set_option linter.unusedSectionVars false

section
variable {α : Type} [CommRing α] [DecidableEq α] (F : Fld α) (a b : α)

/-- The points of y^2 = x^3 + a x + b. (`F` only selects the inverse the
law uses.) -/
abbrev E (_F : Fld α) (a b : α) : Type := {p : EcGroup.Pt α // OnC a b p}

instance : Zero (E F a b) := ⟨⟨.O, trivial⟩⟩
instance : Add (E F a b) := ⟨fun p q => ⟨add F a p.1 q.1, add_on F a b _ _ p.2 q.2⟩⟩
instance : Neg (E F a b) := ⟨fun p => ⟨neg p.1, neg_on a b _ p.2⟩⟩
instance : Sub (E F a b) := ⟨fun p q => p + -q⟩
instance : SMul Nat (E F a b) := ⟨fun n p => ⟨smul F a p.1 n, smul_on F a b _ p.2 n⟩⟩

/-- k • p for an integer k. -/
def zsm : Int → E F a b → E F a b
  | .ofNat n, p => n • p
  | .negSucc n, p => -((n + 1) • p)

instance : SMul Int (E F a b) := ⟨zsm F a b⟩

variable {F a b}

theorem ext {p q : E F a b} (h : p.1 = q.1) : p = q := Subtype.ext h

@[simp] theorem zero_val : (0 : E F a b).1 = .O := rfl
@[simp] theorem add_val (p q : E F a b) : (p + q).1 = add F a p.1 q.1 := rfl
@[simp] theorem neg_val (p : E F a b) : (-p).1 = neg p.1 := rfl
@[simp] theorem nsmul_val (n : Nat) (p : E F a b) : (n • p).1 = smul F a p.1 n := rfl

theorem e_add_zero (p : E F a b) : p + 0 = p := ext (add_O_right F a p.1)
theorem e_add_comm (p q : E F a b) : p + q = q + p := ext (EcGroup.add_comm F a b p.1 q.1 p.2 q.2)
theorem e_neg_add_cancel (p : E F a b) : -p + p = 0 := by
  rw [e_add_comm]; exact ext (add_neg F a p.1)

theorem e_add_assoc (hA : Assoc F a b) (p q r : E F a b) : p + q + r = p + (q + r) :=
  ext (hA p.1 q.1 r.1 p.2 q.2 r.2)

/-- The abelian group, given associativity. -/
abbrev group (hA : Assoc F a b) : AddCommGroup (E F a b) where
  add_zero := e_add_zero
  add_comm := e_add_comm
  add_assoc := e_add_assoc hA
  neg_add_cancel := e_neg_add_cancel
  sub_eq_add_neg _ _ := rfl

theorem nsmul_zero' (p : E F a b) : (0 : Nat) • p = 0 := rfl
theorem nsmul_succ (n : Nat) (p : E F a b) : (n + 1) • p = n • p + p := rfl

theorem zsmul_ofNat (n : Nat) (p : E F a b) : ((n : Int) • p) = n • p := rfl
theorem zsmul_negSucc (n : Nat) (p : E F a b) : ((Int.negSucc n) • p) = -((n + 1) • p) := rfl

theorem zsmul_succ (hA : Assoc F a b) (k : Int) (p : E F a b) : (k + 1) • p = k • p + p := by
  letI := group hA
  match k with
  | .ofNat n => rfl
  | .negSucc 0 =>
    show (0 : Int) • p = -((0 + 1) • p) + p
    rw [Nat.zero_add, nsmul_succ, nsmul_zero', AddCommMonoid.zero_add, e_neg_add_cancel]; rfl
  | .negSucc (n + 1) =>
    show -((n + 1) • p) = -((n + 1 + 1) • p) + p
    rw [show (n + 1 + 1) • p = (n + 1) • p + p from rfl, AddCommGroup.neg_add, AddCommMonoid.add_assoc,
      e_neg_add_cancel, e_add_zero]

theorem zsmul_pred (hA : Assoc F a b) (k : Int) (p : E F a b) : (k - 1) • p = k • p + -p := by
  letI := group hA
  have h := zsmul_succ hA (k - 1) p
  rw [Int.sub_add_cancel] at h
  rw [h, AddCommMonoid.add_assoc, AddCommGroup.add_neg_cancel, e_add_zero]

theorem add_zsmul' (hA : Assoc F a b) (n m : Int) (p : E F a b) : (n + m) • p = n • p + m • p := by
  letI := group hA
  match m with
  | .ofNat j =>
    induction j with
    | zero => show (n + 0) • p = n • p + 0; rw [Int.add_zero, e_add_zero]
    | succ j ih =>
      have e : n + Int.ofNat (j + 1) = (n + Int.ofNat j) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [e, zsmul_succ hA, ih, AddCommMonoid.add_assoc, ← zsmul_succ hA]
      rfl
  | .negSucc j =>
    induction j with
    | zero =>
      have e : n + Int.negSucc 0 = n - 1 := by omega
      rw [e, zsmul_pred hA]
      show n • p + -p = n • p + -((0 + 1) • p)
      rw [Nat.zero_add, nsmul_succ, nsmul_zero', AddCommMonoid.zero_add]
    | succ j ih =>
      have e : n + Int.negSucc (j + 1) = (n + Int.negSucc j) - 1 := by omega
      have e2 : Int.negSucc (j + 1) = Int.negSucc j - 1 := by omega
      rw [e, zsmul_pred hA, ih, AddCommMonoid.add_assoc, ← zsmul_pred hA, ← e2]

/-- The Z-module, given associativity. -/
abbrev intModule (hA : Assoc F a b) : IntModule (E F a b) where
  toAddCommGroup := group hA
  zero_zsmul _ := rfl
  one_zsmul p := by
    show (0 + 1 : Nat) • p = p
    rw [nsmul_succ, nsmul_zero']; exact (e_add_comm _ _).trans (e_add_zero p)
  add_zsmul n m p := add_zsmul' hA n m p
  zsmul_natCast_eq_nsmul _ _ := rfl

end

/-! ## Integer vectors and certificates -/

section
variable {M : Type} [IntModule M]

open AddCommMonoid AddCommGroup IntModule

/-- sum of v_i • A i. -/
def ev : List Int → (Nat → M) → M
  | [], _ => 0
  | k :: v, A => k • A 0 + ev v (fun i => A (i + 1))

def vadd : List Int → List Int → List Int
  | [], w => w
  | v, [] => v
  | x :: v, y :: w => (x + y) :: vadd v w

def vsmul (c : Int) (v : List Int) : List Int := v.map (c * ·)

/-- c_1 v_1 + ... + c_k v_k. -/
def lin : List Int → List (List Int) → List Int
  | c :: cs, v :: vs => vadd (vsmul c v) (lin cs vs)
  | _, _ => []

theorem ev_nil' (A : Nat → M) : ev [] A = 0 := rfl

theorem ev_vadd : ∀ (v w : List Int) (A : Nat → M), ev (vadd v w) A = ev v A + ev w A
  | [], w, A => by simp [vadd, ev, zero_add]
  | x :: v, [], A => by simp [vadd, ev, add_zero]
  | x :: v, y :: w, A => by
    simp only [vadd, ev]
    rw [ev_vadd v w, add_zsmul]
    rw [add_assoc, add_assoc, add_left_comm (y • A 0)]

theorem ev_vsmul (c : Int) : ∀ (v : List Int) (A : Nat → M), ev (vsmul c v) A = c • ev v A
  | [], A => by simp [vsmul, ev, zsmul_zero]
  | x :: v, A => by
    have ih := ev_vsmul c v (fun i => A (i + 1))
    simp only [vsmul, List.map, ev] at *
    rw [ih, zsmul_add, mul_zsmul]

theorem ev_lin (A : Nat → M) : ∀ (cs : List Int) (vs : List (List Int)), (∀ v ∈ vs, ev v A = 0) →
    ev (lin cs vs) A = 0
  | c :: cs, v :: vs, h => by
    simp only [lin]
    rw [ev_vadd, ev_vsmul, h v (List.mem_cons_self ..), zsmul_zero, zero_add]
    exact ev_lin A cs vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- A linear certificate: g is a combination of vectors that evaluate to 0. -/
theorem cert (A : Nat → M) (vs : List (List Int)) (h : ∀ v ∈ vs, ev v A = 0) (g : List Int) (cs : List Int)
    (hg : g = lin cs vs) : ev g A = 0 := by
  rw [hg]; exact ev_lin A cs vs h

/-- ev (0 :: v) A = ev v (A shifted). -/
theorem ev_shift (v : List Int) (A : Nat → M) : ev (0 :: v) A = ev v (fun i => A (i + 1)) := by
  simp only [ev, zero_zsmul, zero_add]

/-- A map that commutes with + and with k • commutes with ev. -/
theorem ev_map (f : M → M) (hadd : ∀ x y, f (x + y) = f x + f y) (h0 : f 0 = 0)
    (hz : ∀ (k : Int) x, f (k • x) = k • f x) : ∀ (v : List Int) (A : Nat → M), f (ev v A) = ev v (fun i => f (A i))
  | [], _ => h0
  | k :: v, A => by simp only [ev]; rw [hadd, hz, ev_map f hadd h0 hz v]

theorem ev_single (A : Nat → M) : ev [1] A = A 0 := by
  simp only [ev, one_zsmul, add_zero]

theorem ev_one_nat (n : Nat) (A : Nat → M) : ev [(n : Int)] A = n • A 0 := by
  simp only [ev, add_zero, zsmul_natCast_eq_nsmul]

end

/-! ## Maps (x, y) -> (s(x) u, s(y) v) are homomorphisms of the law (a = 0) -/

section
variable {α : Type} [CommRing α] [DecidableEq α]

/-- (x, y) -> (s(x) u, s(y) v), O -> O. -/
def mapPt (s : α → α) (u v : α) : EcGroup.Pt α → EcGroup.Pt α
  | .O => .O
  | .P x y => .P (s x * u) (s y * v)

/-- s is an injective ring map. -/
structure RingMap (s : α → α) : Prop where
  add : ∀ x y, s (x + y) = s x + s y
  sub : ∀ x y, s (x - y) = s x - s y
  mul : ∀ x y, s (x * y) = s x * s y
  three : s 3 = 3
  inj : ∀ x y, s x = s y → x = y

theorem RingMap.zero {s : α → α} (hs : RingMap s) : s 0 = 0 := by
  have h := hs.sub 0 0
  have e : (0 : α) - 0 = 0 := by ring_eq
  rw [e] at h; lin_comb h

theorem map_on {s : α → α} (hs : RingMap s) {b b' u v : α} (hb : s b * (v * v) = b') (huv : v * v = u * u * u)
    (p : EcGroup.Pt α) (hp : OnC 0 b p) : OnC 0 b' (mapPt s u v p) := by
  cases p with
  | O => trivial
  | P x y =>
    have h := congrArg s (show y * y = x * x * x + 0 * x + b from hp)
    simp only [hs.mul, hs.add, hs.zero] at h
    show s y * v * (s y * v) = s x * u * (s x * u) * (s x * u) + 0 * (s x * u) + b'
    lin_comb (v * v) * h, (s x * s x * s x) * huv, hb

theorem map_add (F : Fld α) {s : α → α} (hs : RingMap s) {b u v w : α} (hw : u * w = 1)
    (huv : v * v = u * u * u) (hv : v ≠ 0) (p q : EcGroup.Pt α) (hp : OnC 0 b p) (hq : OnC 0 b q) :
    mapPt s u v (add F 0 p q) = add F 0 (mapPt s u v p) (mapPt s u v q) := by
  have hsinj : ∀ {x y : α}, s x * u = s y * u → x = y := by
    intro x y h
    apply hs.inj
    lin_comb w * h, (s y - s x) * hw
  cases p with
  | O => rfl
  | P x1 y1 =>
    cases q with
    | O => rfl
    | P x2 y2 =>
      simp only [mapPt]
      by_cases e : x1 = x2
      · have e' : s x1 * u = s x2 * u := by rw [e]
        by_cases o : y1 + y2 = 0
        · have o' : s y1 * v + s y2 * v = 0 := by
            have := congrArg s o
            rw [hs.add, hs.zero] at this
            lin_comb v * this
          rw [add_opp F 0 e o, add_opp F 0 e' o']
        · have ey := dbl_y F 0 b hp hq e o
          subst e ey
          have o1 : ¬ y1 + y1 = 0 := o
          have o' : ¬ s y1 * v + s y1 * v = 0 := by
            intro h
            apply o1
            apply hs.inj
            rw [hs.add, hs.zero]
            exact no_zero_div F (by lin_comb h) hv
          have r := slopeT_rel (x1 := x1) F 0 o1 rfl
          rw [add_dbl F 0 rfl o1]
          generalize slopeT F 0 x1 y1 = l at r
          have r' := congrArg s r
          simp only [hs.mul, hs.add, hs.three, hs.zero] at r'
          rw [add_dbl_of F 0 (l := s l * v * w) o' (by
            lin_comb (v * v * w) * r', (3 * (s x1 * s x1) * w) * huv, (3 * (s x1 * s x1) * (u * u)) * hw)]
          simp only [tx, ty, hs.mul, hs.sub]
          congr 1
          · lin_comb (-(s l * s l * (w * w))) * huv, (-(s l * s l * u * (u * w + 1))) * hw
          · lin_comb (s l ^ 3 * v * w ^ 3) * huv,
              (s l ^ 3 * v * w * u * (u * w + 1) - s l * v * (s x1 - (s l * s l - s x1 - s x1))) * hw
      · have e' : ¬ s x1 * u = s x2 * u := fun h => e (hsinj h)
        have r := slopeC_rel (y1 := y1) (y2 := y2) F e
        rw [add_chord F 0 e]
        generalize slopeC F x1 y1 x2 y2 = l at r
        have r' := congrArg s r
        simp only [hs.mul, hs.sub] at r'
        rw [add_chord_of F 0 (l := s l * v * w) e' (by lin_comb (v * w * u) * r', (v * (s y2 - s y1)) * hw)]
        simp only [tx, ty, hs.mul, hs.sub]
        congr 1
        · lin_comb (-(s l * s l * (w * w))) * huv, (-(s l * s l * u * (u * w + 1))) * hw
        · lin_comb (s l ^ 3 * v * w ^ 3) * huv,
            (s l ^ 3 * v * w * u * (u * w + 1) - s l * v * (s x1 - (s l * s l - s x1 - s x2))) * hw

theorem map_neg {s : α → α} (hs : RingMap s) (u v : α) (p : EcGroup.Pt α) :
    mapPt s u v (neg p) = neg (mapPt s u v p) := by
  cases p with
  | O => rfl
  | P x y =>
    simp only [neg, mapPt]
    have h := hs.sub 0 y
    rw [hs.zero] at h
    congr 1
    have e1 : (-y : α) = 0 - y := by ring_eq
    rw [e1, h]; ring_eq

end

/-! ## Fp2 is a field when -1 is not a square -/

section
open Circuit Field

variable {p : Nat} [NeZero p]

theorem norm_ne_zero (hp : Prime.IsPrime p) (h3 : p % 4 = 3) (hne : (-1 : Fin p) ≠ 1)
    (v : F2 (Fin p)) (hv : v ≠ 0) : v.a * v.a + v.b * v.b ≠ 0 := by
  obtain ⟨a, b⟩ := v
  intro h
  dsimp only at h
  by_cases hb : b = 0
  · subst hb
    have : a * a = 0 := by lin_comb h
    rcases Fermat.mul_eq_zero hp this with ha | ha <;> (subst ha; exact hv rfl)
  · have hi := mul_inv hp b hb
    have hs : (a * inv b) * (a * inv b) = -1 := by lin_comb (inv b * inv b) * h, (-1 - inv b * b) * hi
    have s0 : a * inv b ≠ 0 := by
      intro h0; rw [h0] at hs; apply hne
      lin_comb (-2) * hs
    have f := Fermat.fermat hp _ s0
    have e : p - 1 = 2 * (2 * ((p - 1) / 2 / 2) + 1) := by omega
    rw [e, Fermat.pow_mul', Semiring.pow_two, hs, Semiring.pow_add, Fermat.pow_mul', Semiring.pow_one] at f
    have : (-1 : Fin p) ^ 2 = 1 := by rw [Semiring.pow_two]; ring_eq
    rw [this, Semiring.one_pow] at f
    exact hne (by lin_comb f)

/-- Fp2 as an `EcGroup.Fld`: the inverse of a + b u is (a - b u)/(a^2 + b^2). -/
noncomputable def fld2 (hp : Prime.IsPrime p) (h3 : p % 4 = 3) (hne : (-1 : Fin p) ≠ 1) :
    Fld (F2 (Fin p)) where
  inv := Ref.inv2
  mul_inv z hz := by
    have hi := mul_inv hp _ (norm_ne_zero hp h3 hne z hz)
    obtain ⟨a, b⟩ := z
    simp only [Ref.inv2, Ref.fneg]
    dsimp only at hi
    generalize inv (a * a + b * b) = i at *
    apply F2.ext
    · show a * (a * i) - b * (cst 0 - b * i) = 1
      have : (cst 0 : Fin p) = 0 := rfl
      rw [this]; lin_comb hi
    · show a * (cst 0 - b * i) + b * (a * i) = 0
      have : (cst 0 : Fin p) = 0 := rfl
      rw [this]; ring_eq
  one_ne := by
    intro h
    have h1 : (1 : Fin p) = 0 := congrArg F2.a h
    apply hne
    rw [h1]; ring_eq

end

end Hyperdrive.PrecompileProof.EcModule
