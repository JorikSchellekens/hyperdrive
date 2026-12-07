import Hyperdrive.Precompiles.BlsMap
import Hyperdrive.Precompiles.Guards

/-!
# MAP_FP_TO_G1 and MAP_FP2_TO_G2 up to the cofactor clearing, against RFC 9380

The drivers `map_g1`, `map_g2`, `f2_sqrt`, `sgn0`, `sgn0_f2` of
`runtime/rt/bls.cairo`, transcribed 1:1 over the circuits of BlsMap.lean
(a circuit call is its `.out`; a tuple binding is written with
projections; `.unwrap()` is `getD 0`, shown never to meet None):

- `sgn0`, `sgn0F2`: parity of the canonical representative; for Fp2
  sign_0 OR (zero_0 AND sign_1), RFC 9380 4.1. The Cairo reads the low
  word of the u384 limbs (`Rt.sgn0`, `Rt.sgn0F2`); `sgn0_rep`,
  `sgn0F2_rep`, `zero_rep`: on reduced limbs (`Rep`) these and
  `== zero()` equal the model's. Every u384 reaching them is reduced:
  the input by the `read_fp` guard (`read_fp_rep`), `zero()`
  (`rep_zero`), circuit outputs by the trusted `get_output` fact of
  Circuit.lean. `sgn0_unreduced`: an unreduced u384 would flip the sign.
- `f2Sqrt`: `f2_sqrt`. `f2Sqrt_sound`: a returned y has y^2 = v.
  `f2Sqrt_complete`: it returns a root whenever N(v) = a^2 + b^2 is a
  square in Fp; `f2Sqrt_some_iff`: it returns Some exactly when v is a
  square in Fp2; `isSq2_iff`: v square in Fp2 iff N(v) square in Fp.
- `mapSwu1`, `mapSwu2`: `map_g1`, `map_g2` from u to the point (x, y) on
  E' handed to the isogeny. `mapSwu1_spec`, `mapSwu2_spec`: for every u,
  (x, y) is RFC 9380 6.6.2's map_to_curve_simple_swu(u) (`SWU1`, `SWU2`:
  x1 from inv0, is_square selection, a square root with step 9's sign
  rule), it lies on E', and each inverse gate on the way gets a nonzero
  argument. This includes the branch where g'(x1) is not a square: there
  g'(x2) is (G1 does not check it; G2 `.unwrap()`s it), from
  g'(x2) = (Z u^2)^3 g'(x1), chi(Z) = -1 (G2: chi(N(Z)) = chi(5) = -1),
  chi(g'(B/(Z A))) = 1 for the tv1 = 0 case, and Euler's criterion.
- `mapIso1`, `mapIso2`: then `iso1_den`/`iso2_den` (None when a
  denominator vanishes, `mapIso1_none`) and `iso1`/`iso2`.
  `mapIso1_spec`, `mapIso2_spec`: Some q is RFC 9380's iso_map
  (x_num/x_den, y y_num/y_den) of the SWU point, the isogeny circuit does
  not panic, and q is on E: y^2 = x^3 + 4 (G2: the twist, 4 (1 + I)).
- `clearG2`: the tail of `map_g2` with the group operations as
  parameters; `clearG2_rfc`: it is RFC 9380 G.3
  clear_cofactor_bls12381_g2 step for step, with c1 P = -([|x|] P) and
  psi2 = psi o psi.

Not covered: that `g1_xmul`, `g2_xmul_any`, `g1_add`, `g2_add`, `g1_mul`
compute [|x|] and + of the group, hence that the cofactor clearing equals
h_eff P (scalar multiplication over the affine group law needs its
associativity, which these files do not have).
-/

namespace Hyperdrive.PrecompileProof.BlsMapDriver

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls BlsMapRef BlsPoly Fermat Field BlsMap
open Lean.Grind

noncomputable section

open Classical

set_option maxRecDepth 100000

/-! ## sgn0 (RFC 9380 4.1) -/

/-- `sgn0`: the parity of the canonical representative (x mod 2). -/
def sgn0 (v : Fp) : Bool := v.val % 2 == 1

/-- `sgn0_f2`: sign_0 OR (zero_0 AND sign_1). -/
def sgn0F2 (v : F2 Fp) : Bool := sgn0 v.a || (decide (v.a = 0) && sgn0 v.b)

/-! ## `f2_sqrt` -/

/-- `f2_sqrt`, 1:1. -/
def f2Sqrt (v : F2 Fp) : Option (F2 Fp) :=
  if v.b = 0 then
    if (fp_sqrt v.a).out.2 = 0 then some ⟨(fp_sqrt v.a).out.1, 0⟩
    else if (fp_sqrt (fp_neg v.a).out).out.2 = 0 then some ⟨0, (fp_sqrt (fp_neg v.a).out).out.1⟩
    else none
  else
    let n := (fp_sqrt (f2_norm v).out).out
    if n.2 ≠ 0 then none
    else
      let x := (fp_sqrt (half_sum v.a n.1).out).out
      if x.2 = 0 ∧ x.1 ≠ 0 then some ⟨x.1, (f2_im v.b x.1).out⟩
      else
        let x := (fp_sqrt (half_sum v.a (fp_neg n.1).out).out).out
        if x.2 = 0 ∧ x.1 ≠ 0 then some ⟨x.1, (f2_im v.b x.1).out⟩
        else none

theorem chalf : (cst half : Fp) + cst half = 1 := by decide +kernel

theorem fp_neg_eq (v : Fp) : (fp_neg v).out = -v := by
  rw [fp_neg_ref]; simp only [fneg, BlsTower.cst0]; grind

theorem half_sum_eq (a s : Fp) : (half_sum a s).out = (a + s) * cst half := half_sum_ref a s

theorem two_ne (x : Fp) (h : x ≠ 0) : x + x ≠ 0 := by
  have : x + x = 2 * x := by grind
  rw [this]; exact mul_ne_zero blsP_prime (by decide) h

/-- One branch of the b != 0 case: x0^2 = (a + n)/2, n^2 = a^2 + b^2. -/
theorem sqrt_step_ring {α : Type} [CommRing α] (a b n x0 h K : α) (hn : n * n = a * a + b * b)
    (hx : x0 * x0 = (a + n) * h) (hh : h + h = 1) (hk : (x0 + x0) * K = 1) :
    x0 * x0 - b * K * (b * K) = a ∧ x0 * (b * K) + b * K * x0 = b := by
  constructor
  · lin_comb (1 + 2 * (n - a) * K ^ 2) * hx, K ^ 2 * hn, (-(n - a) * h - (n - a) * x0 * K) * hk,
      (a + (n - a) * x0 * K + (n - a) * (a + n) * K ^ 2) * hh
  · lin_comb b * hk

theorem f2_im_eq (b x0 : Fp) (h : x0 ≠ 0) :
    (f2_im b x0).ok ∧ (x0 + x0) * inv (x0 + x0) = 1 ∧ (f2_im b x0).out = b * inv (x0 + x0) :=
  ⟨by rw [f2_im_ok]; exact two_ne x0 h, inv_mul' _ (two_ne x0 h), f2_im_ref b x0⟩

theorem branch_sound (v : F2 Fp) (n : Fp) (hn : n * n = v.a * v.a + v.b * v.b)
    (h : (fp_sqrt (half_sum v.a n).out).out.2 = 0 ∧ (fp_sqrt (half_sum v.a n).out).out.1 ≠ 0) :
    let x := (fp_sqrt (half_sum v.a n).out).out
    (⟨x.1, (f2_im v.b x.1).out⟩ : F2 Fp) * ⟨x.1, (f2_im v.b x.1).out⟩ = v ∧ (f2_im v.b x.1).ok := by
  intro x
  have hx := fp_sqrt_root _ h.1
  rw [half_sum_eq] at hx
  obtain ⟨hok, hk, e⟩ := f2_im_eq v.b x.1 h.2
  refine ⟨?_, hok⟩
  rw [e]
  obtain ⟨r1, r2⟩ := sqrt_step_ring v.a v.b n x.1 (cst half) (inv (x.1 + x.1)) hn hx chalf hk
  apply F2.ext
  · exact r1
  · exact r2

/-- A returned value is a square root. -/
theorem f2Sqrt_sound (v y : F2 Fp) (h : f2Sqrt v = some y) : y * y = v := by
  unfold f2Sqrt at h
  by_cases hb : v.b = 0
  · rw [ite_eq_left hb] at h
    by_cases hc : (fp_sqrt v.a).out.2 = 0
    · rw [ite_eq_left hc] at h
      have e := Option.some.inj h; subst e
      have r := fp_sqrt_root _ hc
      apply F2.ext
      · show _ * _ - 0 * 0 = v.a; lin_comb r
      · show _ * 0 + 0 * _ = v.b; lin_comb (-1) * hb
    · rw [ite_eq_right hc] at h
      by_cases hc' : (fp_sqrt (fp_neg v.a).out).out.2 = 0
      · rw [ite_eq_left hc'] at h
        have e := Option.some.inj h; subst e
        have r : (fp_sqrt (fp_neg v.a).out).out.1 * (fp_sqrt (fp_neg v.a).out).out.1 = -v.a :=
          (fp_sqrt_root _ hc').trans (fp_neg_eq _)
        apply F2.ext
        · show 0 * 0 - (fp_sqrt (fp_neg v.a).out).out.1 * (fp_sqrt (fp_neg v.a).out).out.1 = v.a
          lin_comb (-1) * r
        · show 0 * _ + _ * 0 = v.b; lin_comb (-1) * hb
      · rw [ite_eq_right hc'] at h; exact absurd h (by simp)
  · rw [ite_eq_right hb] at h
    dsimp only at h
    by_cases hn : (fp_sqrt (f2_norm v).out).out.2 = 0
    · rw [ite_eq_right (by simpa using hn)] at h
      have hn' : (fp_sqrt (f2_norm v).out).out.1 * (fp_sqrt (f2_norm v).out).out.1 = v.a * v.a + v.b * v.b :=
        (fp_sqrt_root _ hn).trans (f2_norm_eq v)
      generalize (fp_sqrt (f2_norm v).out).out.1 = n at h hn'
      by_cases hx : (fp_sqrt (half_sum v.a n).out).out.2 = 0 ∧ (fp_sqrt (half_sum v.a n).out).out.1 ≠ 0
      · rw [ite_eq_left hx] at h
        have e := Option.some.inj h; subst e
        exact (branch_sound v _ hn' hx).1
      · rw [ite_eq_right hx] at h
        by_cases hx' : (fp_sqrt (half_sum v.a (fp_neg n).out).out).out.2 = 0 ∧
            (fp_sqrt (half_sum v.a (fp_neg n).out).out).out.1 ≠ 0
        · rw [ite_eq_left hx'] at h
          have e := Option.some.inj h; subst e
          rw [fp_neg_eq] at hx' ⊢
          exact (branch_sound v _ (by rw [← hn']; ring_eq) hx').1
        · rw [ite_eq_right hx'] at h; exact absurd h (by simp)
    · rw [ite_eq_left hn] at h; exact absurd h (by simp)

/-- -1 times a non-square is a square. -/
theorem chi_neg (a : Fp) (h : chi a = -1) : chi (-a) = 1 := by
  have : -a = -1 * a := by grind
  rw [this, chi_mul, chi_neg_one, h]; grind

theorem chi_eq_one_of (a b : Fp) (hab : chi (a * b) = -1) (ha : chi a = -1) : chi b = 1 := by
  rw [chi_mul, ha] at hab
  have : chi b = -1 * (-1 * chi b) := by grind
  rw [this, hab]; decide

/-- Returns a root whenever N(v) is a square in Fp. -/
theorem f2Sqrt_complete (v : F2 Fp) (hN : ∃ r, r * r = v.a * v.a + v.b * v.b) : ∃ y, f2Sqrt v = some y := by
  unfold f2Sqrt
  split
  · rename_i hb
    split
    · exact ⟨_, rfl⟩
    · rename_i hc
      obtain ⟨-, hchi⟩ := fp_sqrt_chi _ hc
      rw [ite_eq_left]
      · exact ⟨_, rfl⟩
      · rw [fp_neg_eq]; exact fp_sqrt_of_chi _ (chi_neg _ hchi)
  · rename_i hb
    dsimp only
    have hn0 : (fp_sqrt (f2_norm v).out).out.2 = 0 := by
      rw [fp_sqrt_iff, f2_norm_eq]; exact hN
    rw [ite_eq_right (by simpa using hn0)]
    have hn : (fp_sqrt (f2_norm v).out).out.1 * (fp_sqrt (f2_norm v).out).out.1 = v.a * v.a + v.b * v.b :=
      (fp_sqrt_root _ hn0).trans (f2_norm_eq v)
    generalize (fp_sqrt (f2_norm v).out).out.1 = n at *
    split
    · exact ⟨_, rfl⟩
    · rename_i h1
      have hb' : v.b * cst half ≠ 0 := mul_ne_zero blsP_prime hb (by decide +kernel)
      -- h+ h- = -(b/2)^2
      have hprod : ((v.a + n) * cst half) * ((v.a + -n) * cst half) = -1 * ((v.b * cst half) * (v.b * cst half)) := by
        generalize (cst half : Fp) = h at *; lin_comb (-(h * h)) * hn
      have hchiP : chi (((v.a + n) * cst half) * ((v.a + -n) * cst half)) = -1 := by
        rw [hprod, chi_mul, chi_neg_one, chi_sq _ hb']; grind
      have hnz : ∀ w : Fp, (fp_sqrt w).out.2 = 0 → (fp_sqrt w).out.1 = 0 → w = 0 := by
        intro w h0 h1; have := fp_sqrt_root _ h0; rw [h1] at this; rw [← this]; grind
      have hprod0 : ∀ a b : Fp, a * b = -1 * ((v.b * cst half) * (v.b * cst half)) → a = 0 ∨ b = 0 → False := by
        intro a b e hz
        have : (v.b * cst half) * (v.b * cst half) = 0 := by
          rcases hz with hz | hz <;> (rw [hz] at e; lin_comb e)
        exact hb' (by rcases mul_eq_zero blsP_prime this with h | h <;> exact h)
      rw [half_sum_eq] at h1
      have hc1 : (fp_sqrt ((v.a + n) * cst half)).out.2 ≠ 0 := by
        intro hc; apply h1; refine ⟨hc, fun hx => hprod0 _ _ hprod (Or.inl (hnz _ hc hx))⟩
      obtain ⟨-, hchi1⟩ := fp_sqrt_chi _ hc1
      have hchi2 := chi_eq_one_of _ _ hchiP hchi1
      have hc2 := fp_sqrt_of_chi _ hchi2
      rw [ite_eq_left]
      · exact ⟨_, rfl⟩
      · rw [half_sum_eq, fp_neg_eq]
        exact ⟨hc2, fun hx => hprod0 _ _ hprod (Or.inr (hnz _ hc2 hx))⟩

theorem f2Sqrt_some_iff (v : F2 Fp) : (∃ y, f2Sqrt v = some y) ↔ ∃ s, s * s = v := by
  constructor
  · rintro ⟨y, h⟩; exact ⟨y, f2Sqrt_sound v y h⟩
  · rintro ⟨s, rfl⟩
    apply f2Sqrt_complete
    refine ⟨s.a * s.a + s.b * s.b, ?_⟩
    simp only [mul_def]; ring_eq

/-! ## inv0 -/

theorem ifp_zero : ifp 0 = 0 := by
  unfold ifp inv
  rw [dite_eq_right]
  rintro ⟨b, hb⟩
  have : (0 : Fp) * b = 0 := by grind
  rw [this] at hb; exact one_ne_zero' hb.symm

theorem ifp_eq_zero (d : Fp) : ifp d = 0 ↔ d = 0 := by
  constructor
  · intro h; apply Classical.byContradiction; intro hd
    have := ifp_mul d hd; rw [h] at this; exact one_ne_zero' (by rw [← this]; grind)
  · intro h; rw [h, ifp_zero]

theorem div_of (x w b i : Fp) (h1 : x * w = b) (h2 : w * i = 1) : x = b * i := by
  lin_comb i * h1, (-x) * h2

/-- The Cairo literal for x1 at tv1 = 0 is B'/(Z A'). -/
theorem x0_1_div : x0_1 = b1 * ifp (z1 * a1) :=
  div_of _ _ _ _ x0_1_eq (ifp_mul _ (by unfold z1 a1; decide +kernel))

/-! ## `map_g1` up to the isogeny -/

def IsSq (a : Fp) : Prop := ∃ s, s * s = a

/-- RFC 9380 6.6.2 steps 1-3: x1 = B/(Z A) if tv1 = inv0(Z^2 u^4 + Z u^2)
is 0, else (-B/A)(1 + tv1). -/
def swuX1rfc (u : Fp) : Fp :=
  let tv1 := ifp (z1 ^ 2 * u ^ 4 + z1 * u ^ 2)
  if tv1 = 0 then b1 * ifp (z1 * a1) else -(b1 * ifp a1) * (1 + tv1)

/-- RFC 9380 6.6.2 map_to_curve_simple_swu(u) for E1' (Z = 11): x is
x1 if g(x1) is square, else x2 = Z u^2 x1; y is a square root s of g(x),
negated when sgn0(u) != sgn0(s). -/
def SWU1 (u x y : Fp) : Prop :=
  let x1 := swuX1rfc u
  let x2 := z1 * u ^ 2 * x1
  (x = if IsSq (g1' x1) then x1 else x2) ∧
    ∃ s, s * s = g1' x ∧ y = if sgn0 u != sgn0 s then -s else s

/-- The selection and sign steps of `map_g1`, 1:1. -/
def pick1 (u x1 gx1 x2 gx2 : Fp) : Fp × Fp :=
  let yc := (fp_sqrt gx1).out
  let y2 := if yc.2 = 0 then yc else (fp_sqrt gx2).out
  let xy := if yc.2 = 0 then (x1, yc.1) else (x2, y2.1)
  let y := if sgn0 u != sgn0 xy.2 then (fp_neg xy.2).out else xy.2
  (xy.1, y)

/-- `map_g1` from u to the point on E1' handed to `iso1_den`/`iso1`. -/
def mapSwu1 (u : Fp) : Fp × Fp :=
  let d := (swu1_den u).out
  let x1 := if d = 0 then x0_1 else (swu1_x1 d).out
  let g := (swu1_g x1 u).out
  pick1 u x1 g.1 g.2.1 g.2.2

theorem pick1_spec (u x1 gx1 x2 gx2 : Fp) (hc : ¬ IsSq gx1 → IsSq gx2) :
    (pick1 u x1 gx1 x2 gx2).1 = (if IsSq gx1 then x1 else x2) ∧
    ∃ s, s * s = (if IsSq gx1 then gx1 else gx2) ∧
      (pick1 u x1 gx1 x2 gx2).2 = if sgn0 u != sgn0 s then -s else s := by
  unfold pick1
  by_cases h : (fp_sqrt gx1).out.2 = 0
  · have hs : IsSq gx1 := (fp_sqrt_iff _).1 h
    simp only [ite_eq_left h, ite_eq_left hs, fp_neg_eq]
    exact ⟨trivial, _, fp_sqrt_root _ h, rfl⟩
  · have hs : ¬ IsSq gx1 := fun h' => h ((fp_sqrt_iff _).2 h')
    have h2 := (fp_sqrt_iff _).2 (hc hs)
    simp only [ite_eq_right h, ite_eq_right hs, fp_neg_eq]
    exact ⟨trivial, _, fp_sqrt_root _ h2, rfl⟩

theorem chi_pow2 (u : Fp) (hu : u ≠ 0) : chi (u ^ 2) = 1 := by
  rw [Semiring.pow_two]; exact chi_sq u hu

theorem cube_split (t G : Fp) : t ^ 3 * G = t * G * (t * t) := by ring_eq
theorem zero_den (Z : Fp) : Z ^ 2 * 0 ^ 4 + Z * 0 ^ 2 = 0 := by ring_eq
theorem chi_z1' : chi z1 = -1 := chi_z1
theorem m1m1 : (-1 : Fp) * 1 * -1 * 1 = 1 := by decide +kernel
theorem neg_mul_neg' (s : Fp) : -s * -s = s * s := by ring_eq

theorem not_sq_chi (g : Fp) (h : ¬ IsSq g) : chi g = -1 :=
  (fp_sqrt_chi _ (fun h0 => h ((fp_sqrt_iff _).1 h0))).2

/-- If g'(x1) is not a square then g'(x2) is (RFC 9380 6.6.2's case
analysis, from Z non-square and g'(B/(Z A)) square). -/
theorem swu1_comp (u : Fp) :
    ¬ IsSq (g1' (if (swu1_den u).out = 0 then x0_1 else (swu1_x1 (swu1_den u).out).out)) →
      IsSq (g1' (z1 * u ^ 2 * (if (swu1_den u).out = 0 then x0_1 else (swu1_x1 (swu1_den u).out).out))) := by
  intro hn
  by_cases hd : (swu1_den u).out = 0
  · exfalso; apply hn; rw [ite_eq_left hd]; exact (fp_sqrt_iff _).1 (fp_sqrt_of_chi _ chi_gx0_1)
  · rw [ite_eq_right hd] at hn ⊢
    have hu : u ≠ 0 := by intro hu; apply hd; rw [swu1_den_eq, hu]; exact zero_den z1
    have ht : z1 * u ^ 2 ≠ 0 :=
      mul_ne_zero blsP_prime (by unfold z1; decide +kernel) (by rw [Semiring.pow_two]; exact mul_ne_zero blsP_prime hu hu)
    rw [swu1_gx2 u _ hd rfl]
    apply (fp_sqrt_iff _).1; apply fp_sqrt_of_chi
    rw [cube_split, chi_mul, chi_mul, chi_sq _ ht, not_sq_chi _ hn, chi_mul, chi_z1', chi_pow2 u hu]
    exact m1m1

/-- The driver's x1 is RFC 9380's. -/
theorem swu1_x1rfc (u : Fp) :
    (if (swu1_den u).out = 0 then x0_1 else (swu1_x1 (swu1_den u).out).out) = swuX1rfc u := by
  simp only [swuX1rfc]
  rw [← swu1_den_eq]
  by_cases hd : (swu1_den u).out = 0
  · rw [ite_eq_left hd, ite_eq_left (by rw [hd]; exact ifp_zero), x0_1_div]
  · rw [ite_eq_right hd, ite_eq_right (by rwa [ifp_eq_zero]), (swu1_x1_eq _ hd).2]

theorem mapSwu1_eq (u : Fp) : mapSwu1 u =
    pick1 u (swuX1rfc u) (g1' (swuX1rfc u)) (z1 * u ^ 2 * swuX1rfc u) (g1' (z1 * u ^ 2 * swuX1rfc u)) := by
  simp only [mapSwu1, swu1_g_eq]; rw [swu1_x1rfc]

/-- `map_g1` up to the isogeny is RFC 9380's map_to_curve_simple_swu(u)
for every u, the point is on E1', and the one inverse gate on the way
(`swu1_x1`, called only for d != 0) has a nonzero argument. -/
theorem mapSwu1_spec (u : Fp) :
    SWU1 u (mapSwu1 u).1 (mapSwu1 u).2 ∧ (mapSwu1 u).2 * (mapSwu1 u).2 = g1' (mapSwu1 u).1 ∧
      ((swu1_den u).out ≠ 0 → (swu1_x1 (swu1_den u).out).ok) := by
  have hc := swu1_comp u
  rw [swu1_x1rfc] at hc
  refine ⟨?_, ?_, fun hd => (swu1_x1_eq _ hd).1⟩
  · simp only [mapSwu1_eq, SWU1]
    generalize swuX1rfc u = X at *
    obtain ⟨h1, s, hs, h2⟩ := pick1_spec u X (g1' X) (z1 * u ^ 2 * X) (g1' (z1 * u ^ 2 * X)) hc
    refine ⟨h1, s, ?_, h2⟩
    rw [h1, apply_ite g1', hs]
  · rw [mapSwu1_eq]
    generalize swuX1rfc u = X at *
    obtain ⟨h1, s, hs, h2⟩ := pick1_spec u X (g1' X) (z1 * u ^ 2 * X) (g1' (z1 * u ^ 2 * X)) hc
    rw [h2, h1, apply_ite g1', ← hs]
    split
    · exact neg_mul_neg' s
    · rfl

/-! ## `map_g1`: the isogeny -/

/-- `map_g1` through `iso1_den` and `iso1`: None when a denominator of the
isogeny vanishes (RFC 9380's exceptional case, the identity). -/
def mapIso1 (u : Fp) : Option (G1 Fp) :=
  let p := mapSwu1 u
  let dd := (iso1_den p.1).out
  if dd.1 = 0 ∨ dd.2 = 0 then none else some (iso1 ⟨p.1, p.2⟩).out

/-- A returned point is RFC 9380's iso_map of the SWU point
(x_num/x_den, y y_num/y_den), `iso1` does not panic, and the point is on
E: y^2 = x^3 + 4. -/
theorem mapIso1_spec (u : Fp) (q : G1 Fp) (h : mapIso1 u = some q) :
    (iso1 ⟨(mapSwu1 u).1, (mapSwu1 u).2⟩).ok ∧
    q = ⟨xNum1 (mapSwu1 u).1 * inv (xDen1 (mapSwu1 u).1),
      (mapSwu1 u).2 * (yNum1 (mapSwu1 u).1 * inv (yDen1 (mapSwu1 u).1))⟩ ∧
    q.y * q.y = q.x * q.x * q.x + 4 := by
  have hc := (mapSwu1_spec u).2.1
  unfold mapIso1 at h
  simp only [iso1_den_eq] at h
  generalize mapSwu1 u = p at h hc ⊢
  obtain ⟨x, y⟩ := p
  dsimp only at h hc ⊢
  by_cases hz : xDen1 x = 0 ∨ yDen1 x = 0
  · rw [ite_eq_left hz] at h; exact absurd h (by simp)
  · rw [ite_eq_right hz] at h
    have e := Option.some.inj h; subst e
    have hok : (iso1 ⟨x, y⟩).ok := by
      rw [iso1_ok_iff]; exact ⟨fun h0 => hz (Or.inl h0), fun h0 => hz (Or.inr h0)⟩
    exact ⟨hok, iso1_eq _, iso1_on_curve ⟨x, y⟩ hc hok⟩

/-- None exactly when a denominator vanishes; otherwise the point. -/
theorem mapIso1_none (u : Fp) :
    mapIso1 u = none ↔ (xDen1 (mapSwu1 u).1 = 0 ∨ yDen1 (mapSwu1 u).1 = 0) := by
  unfold mapIso1
  simp only [iso1_den_eq]
  generalize mapSwu1 u = p
  by_cases hz : xDen1 p.1 = 0 ∨ yDen1 p.1 = 0
  · rw [ite_eq_left hz]; exact ⟨fun _ => hz, fun _ => rfl⟩
  · rw [ite_eq_right hz]; exact ⟨fun h => absurd h (by simp), fun h => absurd h hz⟩

/-! ## Squares in Fp2 -/

def IsSq2 (a : F2 Fp) : Prop := ∃ s, s * s = a

/-- v is a square in Fp2 exactly when its norm is a square in Fp. -/
theorem isSq2_iff (v : F2 Fp) : IsSq2 v ↔ IsSq (norm2 v) := by
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨norm2 s, (norm2_mul s s).symm⟩
  · rintro ⟨r, hr⟩
    obtain ⟨y, hy⟩ := f2Sqrt_complete v ⟨r, hr⟩
    exact ⟨y, f2Sqrt_sound v y hy⟩

theorem chiN_mul (x y : F2 Fp) : chi (norm2 (x * y)) = chi (norm2 x) * chi (norm2 y) := by
  rw [norm2_mul, chi_mul]

theorem inv2_zero : Ref.inv2 (0 : F2 Fp) = 0 := by
  show Ref.inv2 (⟨0, 0⟩ : F2 Fp) = ⟨0, 0⟩
  apply F2.ext <;> simp only [Ref.inv2, Ref.fneg, BlsTower.cst0] <;> ring_eq

theorem one_ne_zero2 : (1 : F2 Fp) ≠ 0 := by decide

theorem inv2_eq_zero (d : F2 Fp) : Ref.inv2 d = 0 ↔ d = 0 := by
  constructor
  · intro h; apply Classical.byContradiction; intro hd
    have := mul_inv2 d (fun h0 => hd ((norm2_eq_zero d).1 h0))
    rw [h] at this; exact one_ne_zero2 (by rw [← this]; ring_eq)
  · intro h; rw [h, inv2_zero]

theorem div_of2 (x w b i : F2 Fp) (h1 : x * w = b) (h2 : w * i = 1) : x = b * i := by
  lin_comb i * h1, (-x) * h2

/-- The Cairo literal for x1 at tv1 = 0 is B'/(Z A'). -/
theorem x0_2_div : x0_2 = b2' * Ref.inv2 (z2 * a2) :=
  div_of2 _ _ _ _ x0_2_eq (mul_inv2 _ (by unfold z2 a2; decide +kernel))

/-! ## `map_g2` up to the isogeny -/

/-- RFC 9380 6.6.2 steps 1-3 over Fp2 (inv0 = `inv2`, inv2 0 = 0). -/
def swuX1rfc2 (u : F2 Fp) : F2 Fp :=
  let tv1 := Ref.inv2 (z2 ^ 2 * u ^ 4 + z2 * u ^ 2)
  if tv1 = 0 then b2' * Ref.inv2 (z2 * a2) else -(b2' * Ref.inv2 a2) * (1 + tv1)

/-- RFC 9380 6.6.2 map_to_curve_simple_swu(u) for E2' (Z = -(2 + I)),
with sgn0 of 4.1 for m = 2. -/
def SWU2 (u x y : F2 Fp) : Prop :=
  let x1 := swuX1rfc2 u
  let x2 := z2 * u ^ 2 * x1
  (x = if IsSq2 (g2' x1) then x1 else x2) ∧
    ∃ s, s * s = g2' x ∧ y = if sgn0F2 u != sgn0F2 s then -s else s

/-- The selection and sign steps of `map_g2`, 1:1 (`.unwrap()` is
`getD 0`; `pick2_spec` shows it is never reached with None). -/
def pick2 (u x1 gx1 x2 gx2 : F2 Fp) : F2 Fp × F2 Fp :=
  let xy := match f2Sqrt gx1 with
    | some y => (x1, y)
    | none => (x2, (f2Sqrt gx2).getD 0)
  let y := if sgn0F2 u != sgn0F2 xy.2 then (f2_neg xy.2).out else xy.2
  (xy.1, y)

/-- `map_g2` from u to the point on E2' handed to `iso2_den`/`iso2`. -/
def mapSwu2 (u : F2 Fp) : F2 Fp × F2 Fp :=
  let d := (swu2_den u).out
  let x1 := if d = 0 then x0_2 else (swu2_x1 d).out
  let g := (swu2_g x1 u).out
  pick2 u x1 g.1 g.2.1 g.2.2

theorem f2Sqrt_none (v : F2 Fp) (h : f2Sqrt v = none) : ¬ IsSq2 v := by
  rintro ⟨s, hs⟩
  obtain ⟨y, hy⟩ := (f2Sqrt_some_iff v).2 ⟨s, hs⟩
  rw [h] at hy; exact absurd hy (by simp)

theorem pick2_spec (u x1 gx1 x2 gx2 : F2 Fp) (hc : ¬ IsSq2 gx1 → IsSq2 gx2) :
    (pick2 u x1 gx1 x2 gx2).1 = (if IsSq2 gx1 then x1 else x2) ∧
    (f2Sqrt gx1 = none → ∃ y, f2Sqrt gx2 = some y) ∧
    ∃ s, s * s = (if IsSq2 gx1 then gx1 else gx2) ∧
      (pick2 u x1 gx1 x2 gx2).2 = if sgn0F2 u != sgn0F2 s then -s else s := by
  unfold pick2
  cases h : f2Sqrt gx1 with
  | some y =>
    have hs : IsSq2 gx1 := ⟨y, f2Sqrt_sound _ _ h⟩
    refine ⟨?_, fun h0 => absurd h0 (by simp), y, ?_, ?_⟩
    · simp only [ite_eq_left hs]
    · rw [ite_eq_left hs]; exact f2Sqrt_sound _ _ h
    · simp only [f2_neg_ref, rneg]
  | none =>
    have hs := f2Sqrt_none _ h
    obtain ⟨y, hy⟩ := (f2Sqrt_some_iff gx2).2 (hc hs)
    refine ⟨?_, fun _ => ⟨y, hy⟩, y, ?_, ?_⟩
    · simp only [ite_eq_right hs]
    · rw [ite_eq_right hs]; exact f2Sqrt_sound _ _ hy
    · simp only [hy, Option.getD_some, f2_neg_ref, rneg]

theorem cube_split2 (t G : F2 Fp) : t ^ 3 * G = t * G * (t * t) := by ring_eq
theorem zero_den2 (Z : F2 Fp) : Z ^ 2 * 0 ^ 4 + Z * 0 ^ 2 = 0 := by ring_eq
theorem neg_mul_neg2 (s : F2 Fp) : -s * -s = s * s := by ring_eq

/-- If g'(x1) is not a square in Fp2 then g'(x2) is: norms, N(Z) = 5 not a
square, and N(g'(B/(Z A))) a square. -/
theorem swu2_comp (u : F2 Fp) :
    ¬ IsSq2 (g2' (if (swu2_den u).out = 0 then x0_2 else (swu2_x1 (swu2_den u).out).out)) →
      IsSq2 (g2' (z2 * u ^ 2 * (if (swu2_den u).out = 0 then x0_2 else (swu2_x1 (swu2_den u).out).out))) := by
  intro hn
  by_cases hd : (swu2_den u).out = 0
  · exfalso; apply hn; rw [ite_eq_left hd, isSq2_iff]
    exact (fp_sqrt_iff _).1 (fp_sqrt_of_chi _ chi_gx0_2)
  · rw [ite_eq_right hd] at hn ⊢
    have hdn : norm2 (swu2_den u).out ≠ 0 := fun h0 => hd ((norm2_eq_zero _).1 h0)
    have hu : u ≠ 0 := by intro hu; apply hd; rw [swu2_den_eq, hu]; exact zero_den2 z2
    have hnu : norm2 u ≠ 0 := fun h0 => hu ((norm2_eq_zero _).1 h0)
    have hNt : norm2 (z2 * u ^ 2) ≠ 0 := by
      rw [norm2_mul, norm_z2, Semiring.pow_two, norm2_mul]
      exact mul_ne_zero blsP_prime (by decide) (mul_ne_zero blsP_prime hnu hnu)
    rw [isSq2_iff] at hn ⊢
    rw [swu2_gx2 u _ hdn rfl]
    apply (fp_sqrt_iff _).1; apply fp_sqrt_of_chi
    generalize g2' (swu2_x1 (swu2_den u).out).out = G at hn ⊢
    rw [cube_split2, chiN_mul (z2 * u ^ 2 * G), chiN_mul (z2 * u ^ 2) G, norm2_mul (z2 * u ^ 2) (z2 * u ^ 2),
      chi_sq _ hNt, not_sq_chi _ hn, chiN_mul z2 (u ^ 2), norm_z2, chi_n5, Semiring.pow_two, norm2_mul u u,
      chi_sq _ hnu]
    exact m1m1

/-- The driver's x1 is RFC 9380's. -/
theorem swu2_x1rfc (u : F2 Fp) :
    (if (swu2_den u).out = 0 then x0_2 else (swu2_x1 (swu2_den u).out).out) = swuX1rfc2 u := by
  simp only [swuX1rfc2]
  rw [← swu2_den_eq]
  by_cases hd : (swu2_den u).out = 0
  · rw [ite_eq_left hd, ite_eq_left (by rw [hd]; exact inv2_zero), x0_2_div]
  · rw [ite_eq_right hd, ite_eq_right (fun h0 => hd ((inv2_eq_zero _).1 h0)),
      (swu2_x1_eq _ (fun h0 => hd ((norm2_eq_zero _).1 h0))).2]

theorem mapSwu2_eq (u : F2 Fp) : mapSwu2 u =
    pick2 u (swuX1rfc2 u) (g2' (swuX1rfc2 u)) (z2 * u ^ 2 * swuX1rfc2 u) (g2' (z2 * u ^ 2 * swuX1rfc2 u)) := by
  simp only [mapSwu2, swu2_g_eq]; rw [swu2_x1rfc]

/-- `map_g2` up to the isogeny is RFC 9380's map_to_curve_simple_swu(u)
for every u, the point is on E2', the `.unwrap()` never meets None, and
`swu2_x1` (called only for d != 0) has a nonzero inverse argument. -/
theorem mapSwu2_spec (u : F2 Fp) :
    SWU2 u (mapSwu2 u).1 (mapSwu2 u).2 ∧ (mapSwu2 u).2 * (mapSwu2 u).2 = g2' (mapSwu2 u).1 ∧
      (f2Sqrt (g2' (swuX1rfc2 u)) = none → ∃ y, f2Sqrt (g2' (z2 * u ^ 2 * swuX1rfc2 u)) = some y) ∧
      ((swu2_den u).out ≠ 0 → (swu2_x1 (swu2_den u).out).ok) := by
  have hc := swu2_comp u
  rw [swu2_x1rfc] at hc
  refine ⟨?_, ?_, ?_, fun hd => (swu2_x1_eq _ (fun h0 => hd ((norm2_eq_zero _).1 h0))).1⟩
  · simp only [mapSwu2_eq, SWU2]
    generalize swuX1rfc2 u = X at *
    obtain ⟨h1, -, s, hs, h2⟩ := pick2_spec u X (g2' X) (z2 * u ^ 2 * X) (g2' (z2 * u ^ 2 * X)) hc
    refine ⟨h1, s, ?_, h2⟩
    rw [h1, apply_ite g2', hs]
  · rw [mapSwu2_eq]
    generalize swuX1rfc2 u = X at *
    obtain ⟨h1, -, s, hs, h2⟩ := pick2_spec u X (g2' X) (z2 * u ^ 2 * X) (g2' (z2 * u ^ 2 * X)) hc
    rw [h2, h1, apply_ite g2', ← hs]
    split
    · exact neg_mul_neg2 s
    · rfl
  · generalize swuX1rfc2 u = X at *
    exact (pick2_spec u X (g2' X) (z2 * u ^ 2 * X) (g2' (z2 * u ^ 2 * X)) hc).2.1

/-! ## `map_iso2`: the isogeny -/

/-- `map_iso2(u)` (the head of `map_g2` and `map_g2_heff`), 1:1: through
`iso2_den` and `iso2(mk_g2(x, y))`. -/
def mapIso2 (u : F2 Fp) : Option (G2 Fp) :=
  let p := mapSwu2 u
  let dd := (iso2_den p.1).out
  if dd.1 = 0 ∨ dd.2 = 0 then none else some (iso2 ⟨p.1, p.2⟩).out

/-- A returned point is RFC 9380's iso_map of the SWU point, `iso2` does
not panic, and the point is on the twist y^2 = x^3 + 4 (1 + I). -/
theorem mapIso2_spec (u : F2 Fp) (q : G2 Fp) (h : mapIso2 u = some q) :
    (iso2 ⟨(mapSwu2 u).1, (mapSwu2 u).2⟩).ok ∧
    q = ⟨xNum2 (mapSwu2 u).1 * inv2 (xDen2 (mapSwu2 u).1),
      (mapSwu2 u).2 * (yNum2 (mapSwu2 u).1 * inv2 (yDen2 (mapSwu2 u).1))⟩ ∧
    BlsTwist.OnTwist q := by
  have hc := (mapSwu2_spec u).2.1
  unfold mapIso2 at h
  simp only [iso2_den_eq] at h
  generalize mapSwu2 u = p at h hc ⊢
  obtain ⟨x, y⟩ := p
  dsimp only at h hc ⊢
  by_cases hz : xDen2 x = 0 ∨ yDen2 x = 0
  · rw [ite_eq_left hz] at h; exact absurd h (by simp)
  · rw [ite_eq_right hz] at h
    have e := Option.some.inj h; subst e
    have hok : (iso2 ⟨x, y⟩).ok := by
      rw [iso2_ok_iff]; exact ⟨fun h0 => hz (Or.inl h0), fun h0 => hz (Or.inr h0)⟩
    exact ⟨hok, iso2_eq _, iso2_on_curve ⟨x, y⟩ hc hok⟩

theorem mapIso2_none (u : F2 Fp) :
    mapIso2 u = none ↔ (xDen2 (mapSwu2 u).1 = 0 ∨ yDen2 (mapSwu2 u).1 = 0) := by
  unfold mapIso2
  simp only [iso2_den_eq]
  generalize mapSwu2 u = p
  by_cases hz : xDen2 p.1 = 0 ∨ yDen2 p.1 = 0
  · rw [ite_eq_left hz]; exact ⟨fun _ => hz, fun _ => rfl⟩
  · rw [ite_eq_right hz]; exact ⟨fun h => absurd h (by simp), fun h => absurd h hz⟩

/-! ## Cofactor clearing (RFC 9380 G.3) -/

/-- RFC 9380 G.3 clear_cofactor_bls12381_g2, steps 1-10, over any group
given by its operations: `c1mul` is multiplication by c1 = x (the BLS
parameter, negative), `psi2` is RFC's psi2. -/
def clearRfc {P : Type} (add : P → P → P) (neg : P → P) (c1mul psi psi2 : P → P) (p : P) : P :=
  let t1 := c1mul p
  let t2 := psi p
  let t3 := add p p
  let t3 := psi2 t3
  let t3 := add t3 (neg t2)
  let t2 := add t1 t2
  let t2 := c1mul t2
  let t3 := add t3 t2
  let t3 := add t3 (neg t1)
  add t3 (neg p)

/-- The tail of `map_g2`, 1:1, with the runtime's `g2_add`, `g2_neg`,
`g2_xmul_any` ([|x|]) and `psi_opt` as parameters. -/
def clearG2 {P : Type} (add : P → P → P) (neg : P → P) (xmul psi : P → P) (q : P) : P :=
  let t1 := neg (xmul q)
  let t2 := psi q
  let t3 := psi (psi (add q q))
  let t3 := add t3 (neg t2)
  let t2 := neg (xmul (add t1 t2))
  let t3 := add t3 t2
  let t3 := add t3 (neg t1)
  add t3 (neg q)

/-- `map_g2`'s tail is RFC 9380's clear_cofactor with c1 P = -([|x|] P)
(x < 0) and psi2 = psi o psi (`BlsMap.psi_psi` shows psi o psi is RFC's
psi2 formula (c x, -y) on affine points). -/
theorem clearG2_rfc {P : Type} (add : P → P → P) (neg : P → P) (xmul psi : P → P) (q : P) :
    clearG2 add neg xmul psi q = clearRfc add neg (fun p => neg (xmul p)) psi (fun p => psi (psi p)) q := rfl



/-! ## `sgn0` and `== zero()` on the u384 limbs

The model's `sgn0` reads `v.val`; the Cairo `sgn0(v: u384)` reads
`from_u384(v).1 % 2` (`Guards.Bls.Rt.fromU384` on the four limbs), and
`sgn0_f2` compares `v.a == zero()` with the derived limbwise equality.
They agree exactly when the limbs hold the canonical representative:
`Rep x v` (each limb below 2^96, value `v.val` < p). Every u384 that
reaches `sgn0`/`sgn0_f2` in `map_g1`, `map_g2` (and every `== zero()` in
them and in `f2_sqrt`) is either

- the input u, from `read_fp`: `read_fp_rep` (Rep by the `read_fp` guard);
- `zero()`: `rep_zero`;
- a circuit output (`fp_sqrt`, `f2_im`): Rep by the trusted corelib fact of
  Circuit.lean (`get_output` returns the reduced residue: corelib's
  `get_circuit_output` returns the u384 with a `U96LimbsLtGuarantee<4>`
  that it is below the modulus, verified with RangeCheck96 when dropped).

So no runtime change is needed. `sgn0_unreduced` shows the hypothesis is
needed: a u384 holding v + p has the other parity. -/

set_option exponentiation.threshold 300

/-- The four limbs `(limb0, limb1, limb2, limb3)` of a u384. -/
abbrev Limbs := Nat × Nat × Nat × Nat

/-- The limbs x are the canonical (reduced) representation of v. -/
def Rep (x : Limbs) (v : Fp) : Prop :=
  x.1 < 2 ^ 96 ∧ x.2.1 < 2 ^ 96 ∧ x.2.2.1 < 2 ^ 96 ∧ x.2.2.2 < 2 ^ 96 ∧ Guards.Bls.limbsVal x = v.val

namespace Rt

/-- Cairo `sgn0(v)`: `let (_, lo) = from_u384(v); lo % 2 == 1`. -/
def sgn0 (x : Limbs) : Bool := (Guards.Bls.Rt.fromU384 x).2 % 2 == 1

/-- Cairo `sgn0_f2(v)`: `sgn0(v.a) || (v.a == zero() && sgn0(v.b))`. -/
def sgn0F2 (a b : Limbs) : Bool := sgn0 a || (a == (0, 0, 0, 0) && sgn0 b)

end Rt

theorem fromU384_lo_mod2 (x : Limbs) :
    (Guards.Bls.Rt.fromU384 x).2 % 2 = Guards.Bls.limbsVal x % 2 := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [Guards.Bls.Rt.fromU384, Guards.Bls.limbsVal, Nat.reducePow]
  omega

/-- `from_u384` on reduced limbs does not panic: lo fits u256 (no overflow
in its u256 arithmetic) and hi fits u128 (`try_into().unwrap()`). -/
theorem fromU384_ok {x : Limbs} {v : Fp} (h : Rep x v) :
    (Guards.Bls.Rt.fromU384 x).1 < 2 ^ 128 ∧ (Guards.Bls.Rt.fromU384 x).2 < 2 ^ 256 := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨ha, hb, hc, hd, -⟩ := h
  simp only [Guards.Bls.Rt.fromU384, Nat.reducePow] at *
  omega

/-- On reduced limbs the Cairo `sgn0` is the model's `sgn0`. -/
theorem sgn0_rep {x : Limbs} {v : Fp} (h : Rep x v) : Rt.sgn0 x = sgn0 v := by
  unfold Rt.sgn0 sgn0
  rw [fromU384_lo_mod2, h.2.2.2.2]

/-- On reduced limbs `x == zero()` is `v = 0`. -/
theorem zero_rep {x : Limbs} {v : Fp} (h : Rep x v) : (x == (0, 0, 0, 0)) = decide (v = 0) := by
  obtain ⟨a, b, c, d⟩ := x
  have hv := h.2.2.2.2
  simp only [Guards.Bls.limbsVal] at hv
  have e : v = 0 ↔ v.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq, e]
  omega

/-- On reduced limbs the Cairo `sgn0_f2` is the model's `sgn0F2`. -/
theorem sgn0F2_rep {a b : Limbs} {va vb : Fp} (ha : Rep a va) (hb : Rep b vb) :
    Rt.sgn0F2 a b = sgn0F2 ⟨va, vb⟩ := by
  unfold Rt.sgn0F2 sgn0F2
  rw [sgn0_rep ha, sgn0_rep hb, zero_rep ha]

/-- `zero()` is the reduced representation of 0. -/
theorem rep_zero : Rep (0, 0, 0, 0) 0 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- `read_fp` (accepted words hi, lo: `fpBad` false) returns
`to_u384(hi.low, lo)`, the reduced representation of hi * 2^256 + lo. -/
theorem read_fp_rep (hi lo : Nat) (hh : hi < 2 ^ 256) (hl : lo < 2 ^ 256)
    (hok : Guards.Bls.Rt.fpBad hi lo = false) :
    ∃ v : Fp, Rep (Guards.Bls.Rt.toU384 (hi % 2 ^ 128) lo) v ∧ v.val = hi * 2 ^ 256 + lo := by
  have hlt := (Guards.Bls.read_fp_eq hi lo hh hl).mp hok
  have hp : Guards.Kzg.BLS_P = blsP := by decide
  rw [hp] at hlt
  have hhi : hi % 2 ^ 128 = hi := by
    apply Nat.mod_eq_of_lt
    apply Classical.byContradiction; intro c
    have : 2 ^ 128 * 2 ^ 256 ≤ hi * 2 ^ 256 := Nat.mul_le_mul_right _ (by omega)
    have : blsP < 2 ^ 128 * 2 ^ 256 := by decide
    omega
  obtain ⟨h0, h1, h2, h3, hv⟩ := Guards.Bls.to_u384_eq (hi % 2 ^ 128) lo (Nat.mod_lt _ (by decide)) hl
  rw [hhi] at hv h0 h1 h2 h3 ⊢
  exact ⟨⟨hi * 2 ^ 256 + lo, hlt⟩, ⟨h0, h1, h2, h3, hv⟩, rfl⟩

/-- `map_g1`'s sign choice `sgn0(u) != sgn0(y)` on reduced limbs is the
model's (`pick1`). -/
theorem sign1_rep {xu xy : Limbs} {u y : Fp} (hu : Rep xu u) (hy : Rep xy y) :
    (Rt.sgn0 xu != Rt.sgn0 xy) = (sgn0 u != sgn0 y) := by
  rw [sgn0_rep hu, sgn0_rep hy]

/-- `map_g2`'s sign choice `sgn0_f2(u) != sgn0_f2(y)` on reduced limbs is
the model's (`pick2`). -/
theorem sign2_rep {ua ub ya yb : Limbs} {u y : F2 Fp} (hua : Rep ua u.a) (hub : Rep ub u.b)
    (hya : Rep ya y.a) (hyb : Rep yb y.b) :
    (Rt.sgn0F2 ua ub != Rt.sgn0F2 ya yb) = (sgn0F2 u != sgn0F2 y) := by
  rw [sgn0F2_rep hua hub, sgn0F2_rep hya hyb]

/-- The hypothesis is needed: limbs holding v + p (a u384 congruent to v
but not reduced) give the other parity, as p is odd. -/
theorem sgn0_unreduced (x : Limbs) (v : Fp) (h : Guards.Bls.limbsVal x = v.val + blsP) :
    Rt.sgn0 x ≠ sgn0 v := by
  unfold Rt.sgn0 sgn0
  rw [fromU384_lo_mod2, h]
  have hp : blsP % 2 = 1 := by decide
  have key : (v.val + blsP) % 2 ≠ v.val % 2 := by omega
  revert key
  cases Nat.mod_two_eq_zero_or_one v.val <;> cases Nat.mod_two_eq_zero_or_one (v.val + blsP) <;> simp_all

end

end Hyperdrive.PrecompileProof.BlsMapDriver
