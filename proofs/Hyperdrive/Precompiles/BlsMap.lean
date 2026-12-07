import Hyperdrive.Precompiles.BlsMapField
import Hyperdrive.Precompiles.Twist

/-!
# The bls12-381 map-to-curve and endomorphism circuits, against RFC 9380

Specs for the circuits of BlsMapRef.lean (MAP_FP_TO_G1 0x10,
MAP_FP2_TO_G2 0x11 of EIP-2537, and the psi/phi checks of the subgroup
tests), with the constants of RFC 9380 (BlsMapRef.lean: A', B', Z of
section 8.8, k_(i,j) of appendix E):

- `fp_sqrt_pow`: `fp_sqrt` computes v^((p + 1)/4) (RFC 9380 I.1, p = 3
  mod 4; the chain's exponent is checked by the kernel); `fp_sqrt_iff`:
  its check output is 0 exactly when v is a square (Euler's criterion,
  from Fermat's little theorem, BlsMapField.lean); `fp_sqrt_chi`: when the
  check fails, chi(v) = v^((p - 1)/2) = -1. `chi_neg_one`, `chi_z1`,
  `chi_n5`: -1, Z = 11 and 5 = N(-(2 + I)) are non-squares.
- `swu1_den_eq`, `swu1_x1_eq`, `swu1_g_eq` (and `swu2_*` over Fp2):
  Z^2 u^4 + Z u^2, x1 = (-B'/A')(1 + tv1), (g'(x1), Z u^2 x1, g'(x2)),
  RFC 9380 6.6.2 steps 1-6; `swu1_gx2`, `swu2_gx2`: g'(x2) = (Z u^2)^3
  g'(x1) when tv1 != 0 (why one of g'(x1), g'(x2) is a square);
  `x0_1_eq`, `x0_2_eq`: the drivers' constant for tv1 = 0 is B'/(Z A').
- `iso1_eq`, `iso2_eq`: the isogeny circuits are RFC 9380's rational maps
  (x_num/x_den, y' y_num/y_den with the E.2/E.3 constants);
  `iso1_on_curve`, `iso2_on_curve`: they map E' to E (y^2 = x^3 + 4,
  resp. the twist y^2 = x^3 + 4 (1 + I)), by the polynomial identities of
  BlsMapField.lean.
- `psi_c1`, `psi_c2`: psi's constants are 1/(1 + I)^((p - 1)/3) and
  1/(1 + I)^((p - 1)/2) (RFC 9380 G.3); `psi_on_twist`: psi maps the
  twist to itself; `psi_psi`: psi^2(x, y) = (c x, -y) with c =
  1/2^((p - 1)/3) (RFC's psi2); `g2_psis_eq`: `g2_psis` is (-psi q,
  psi^2 q, -psi^3 q).
- `g1_endo_zero`, `g2_endo_zero`: the subgroup checks' final circuits
  are zero exactly when phi(p) = -t, resp. psi(q) = -t, with phi(x, y) =
  (BETA x, y), BETA a primitive cube root of unity (`beta_cube`), so phi
  maps E to itself (`phi_on_curve`).
-/

namespace Hyperdrive.PrecompileProof.BlsMap

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls BlsMapRef BlsPoly Fermat Field
open Lean.Grind

noncomputable section

set_option maxRecDepth 100000
set_option exponentiation.threshold 512

/-! ## Fp: square roots and the Legendre symbol -/

theorem inv_mul' (a : Fp) (h : a ≠ 0) : a * inv a = 1 := mul_inv blsP_prime a h

/-- The Legendre symbol as a power: chi(v) = v^((p - 1)/2). -/
def chi (v : Fp) : Fp := v ^ ((blsP - 1) / 2)

theorem chi_mul (a b : Fp) : chi (a * b) = chi a * chi b := CommSemiring.mul_pow a b _

theorem sq_eq_one {e : Fp} (h : e * e = 1) : e = 1 ∨ e = -1 := by
  have : (e - 1) * (e + 1) = 0 := by lin_comb h
  rcases mul_eq_zero blsP_prime this with h | h
  · left; lin_comb h
  · right; lin_comb h

theorem chi_sq_one (v : Fp) (h : v ≠ 0) : chi v * chi v = 1 := by
  unfold chi
  rw [← Semiring.pow_add]
  have : (blsP - 1) / 2 + (blsP - 1) / 2 = blsP - 1 := by decide
  rw [this]
  exact fermat blsP_prime v h

theorem chi_pm (v : Fp) (h : v ≠ 0) : chi v = 1 ∨ chi v = -1 := sq_eq_one (chi_sq_one v h)

theorem chi_zero : chi 0 = 0 := by
  unfold chi
  have : (blsP - 1) / 2 = ((blsP - 1) / 2 - 1) + 1 := by decide
  rw [this]; exact zero_pow' _

theorem chi_sq (s : Fp) (hs : s ≠ 0) : chi (s * s) = 1 := by
  rw [chi_mul]; exact chi_sq_one s hs

theorem one_ne_zero' : (1 : Fp) ≠ 0 := by decide

theorem neg_one_ne_one : (-1 : Fp) ≠ 1 := by decide

/-- -1 is not a square (p = 3 mod 4). -/
theorem chi_neg_one : chi (-1) = -1 := by
  unfold chi
  have : (blsP - 1) / 2 = 2 * ((blsP - 3) / 4) + 1 := by decide
  rw [this, Semiring.pow_add, pow_mul', Semiring.pow_one]
  have : (-1 : Fp) ^ 2 = 1 := by rw [Semiring.pow_two]; decide
  rw [this, Semiring.one_pow]; grind

/-! ## `fp_sqrt`: v^((p + 1)/4) -/

/-- The exponent of a square-and-multiply chain from exponent a. -/
def bitsVal (a : Nat) (bs : List Bool) : Nat := bs.foldl (fun a b => 2 * a + cond b 1 0) a

theorem chain_pow (v r : Fp) (a : Nat) (bs : List Bool) (h : r = v ^ a) :
    bs.foldl (sqStep v) r = v ^ bitsVal a bs := by
  induction bs generalizing r a with
  | nil => exact h
  | cons b bs ih =>
    simp only [List.foldl, bitsVal] at *
    apply ih
    subst h
    cases b
    · show v ^ a * v ^ a = v ^ (2 * a + 0)
      rw [← Semiring.pow_add]; congr 1; omega
    · show v ^ a * v ^ a * v = v ^ (2 * a + 1)
      rw [← Semiring.pow_add, Semiring.pow_succ]; congr 2; omega

theorem sqrtBits_val : bitsVal 1 sqrtBits = (blsP + 1) / 4 := by decide

/-- `fp_sqrt` computes v^((p + 1)/4) (RFC 9380 I.1). -/
theorem fp_sqrt_pow (v : Fp) : (fp_sqrt v).out.1 = v ^ ((blsP + 1) / 4) := by
  rw [fp_sqrt_ref]
  show sqrtBits.foldl (sqStep v) v = _
  rw [chain_pow v v 1 sqrtBits (Semiring.pow_one v).symm, sqrtBits_val]

theorem fp_sqrt_res (v : Fp) : (fp_sqrt v).out.2 = (fp_sqrt v).out.1 * (fp_sqrt v).out.1 - v := by
  rw [fp_sqrt_ref]

theorem fp_sqrt_sq (v : Fp) : (fp_sqrt v).out.1 * (fp_sqrt v).out.1 = v * chi v := by
  rw [fp_sqrt_pow, ← Semiring.pow_add]
  have : (blsP + 1) / 4 + (blsP + 1) / 4 = 1 + (blsP - 1) / 2 := by decide
  rw [this, Semiring.pow_add, Semiring.pow_one]; rfl

theorem fp_sqrt_root (v : Fp) (h : (fp_sqrt v).out.2 = 0) : (fp_sqrt v).out.1 * (fp_sqrt v).out.1 = v := by
  rw [fp_sqrt_res] at h; lin_comb h

/-- The check output is 0 exactly when v is a square (Euler's criterion). -/
theorem fp_sqrt_iff (v : Fp) : (fp_sqrt v).out.2 = 0 ↔ ∃ s, s * s = v := by
  constructor
  · intro h; exact ⟨_, fp_sqrt_root v h⟩
  · rintro ⟨s, rfl⟩
    rw [fp_sqrt_res, fp_sqrt_sq]
    by_cases hs : s = 0
    · subst hs; grind
    · rw [chi_sq s hs]; grind

/-- A failed check means chi(v) = -1. -/
theorem fp_sqrt_chi (v : Fp) (h : (fp_sqrt v).out.2 ≠ 0) : v ≠ 0 ∧ chi v = -1 := by
  have hv : v ≠ 0 := by
    intro hv; apply h; rw [fp_sqrt_iff]; exact ⟨0, by rw [hv]; grind⟩
  refine ⟨hv, ?_⟩
  rcases chi_pm v hv with e | e
  · exfalso; apply h; rw [fp_sqrt_res, fp_sqrt_sq, e]; grind
  · exact e

theorem fp_sqrt_of_chi (v : Fp) (h : chi v = 1) : (fp_sqrt v).out.2 = 0 := by
  rw [fp_sqrt_res, fp_sqrt_sq, h]; grind

/-- chi of a constant, by the kernel (`fpow`). -/
theorem chi_fpow (v : Fp) : chi v = fpow v 384 ((blsP - 1) / 2) := by
  rw [fpow_eq _ _ _ (by decide)]; rfl

/-- Z = 11 is not a square. -/
theorem chi_z1 : chi (cst Z1) = -1 := by rw [chi_fpow]; decide +kernel

/-- 5 = N(-(2 + I)) is not a square. -/
theorem chi_n5 : chi 5 = -1 := by rw [chi_fpow]; decide +kernel


/-! ## Simplified SWU onto E1' (RFC 9380 6.6.2, constants of 8.8.1) -/

def a1 : Fp := cst A1
def b1 : Fp := cst B1
def z1 : Fp := cst Z1
theorem ca1 : (cst A1 : Fp) = a1 := rfl
theorem cb1 : (cst B1 : Fp) = b1 := rfl
theorem cz1 : (cst Z1 : Fp) = z1 := rfl

/-- g'(x) = x^3 + A' x + B' of E1'. -/
def g1' (x : Fp) : Fp := x ^ 3 + a1 * x + b1

theorem cst1 : (cst 1 : Fp) = 1 := rfl

theorem a1_ne : a1 ≠ 0 := by decide +kernel
theorem z1_eq : z1 = 11 := rfl

/-- Step 1's denominator: Z^2 u^4 + Z u^2. -/
theorem swu1_den_eq (u : Fp) : (swu1_den u).out = z1 ^ 2 * u ^ 4 + z1 * u ^ 2 := by
  rw [swu1_den_ref]; simp only [swuDen1, cz1]; generalize z1 = Z; ring_eq

theorem zsub (x : Fp) : (0 : Fp) - x = -x := by ring_eq

/-- inv at type Fp: `inv` returns `Fin n`, and a product `x * inv y` then
elaborates with mixed type arguments (Fp, Fin blsP) whose unification
unfolds Nat.mod; stating the specs with `ifp` keeps every term uniform. -/
def ifp (x : Fp) : Fp := inv x

theorem ifp_mul (a : Fp) (h : a ≠ 0) : a * ifp a = 1 := inv_mul' a h

theorem x1_form (B A d : Fp) : fneg (B * inv A) * (cst 1 + inv d) = -(B * ifp A) * (1 + ifp d) := by
  simp only [fneg, BlsTower.cst0, cst1]; rw [zsub]; rfl

/-- Step 2: x1 = (-B'/A')(1 + tv1), tv1 = 1/d; succeeds for d != 0. -/
theorem swu1_x1_eq (d : Fp) (hd : d ≠ 0) :
    (swu1_x1 d).ok ∧ (swu1_x1 d).out = -(b1 * ifp a1) * (1 + ifp d) := by
  refine ⟨by rw [swu1_x1_ok]; exact ⟨a1_ne, hd⟩, ?_⟩
  rw [swu1_x1_ref, swuX1_1, ca1, cb1]; exact x1_form b1 a1 d

/-- Steps 4-6: (g'(x1), x2 = Z u^2 x1, g'(x2)). -/
theorem swu1_g_eq (x1 u : Fp) :
    (swu1_g x1 u).out = (g1' x1, z1 * u ^ 2 * x1, g1' (z1 * u ^ 2 * x1)) := by
  rw [swu1_g_ref]; simp only [swuG1, gx, g1', Prod.mk.injEq, ca1, cb1, cz1]
  generalize a1 = A; generalize b1 = B; generalize z1 = Z
  refine ⟨?_, ?_, ?_⟩ <;> ring_eq

/-- The SWU identity: for x1 = (-B/A)(1 + 1/(t^2 + t)), g(t x1) = t^3 g(x1). -/
theorem swu_gx2_ring {α : Type} [CommRing α] (A B t J I : α) (hJ : A * J = 1) (hI : (t * t + t) * I = 1) :
    (t * (-(B * J) * (1 + I))) ^ 3 + A * (t * (-(B * J) * (1 + I))) + B =
      t ^ 3 * ((-(B * J) * (1 + I)) ^ 3 + A * (-(B * J) * (1 + I)) + B) := by
  lin_comb (B * I * t ^ 3 - B * I * t + B * t ^ 3 - B * t) * hJ, (B * t - B) * hI

theorem swu_gx2_fp (A B t J I : Fp) (hJ : A * J = 1) (hI : (t * t + t) * I = 1) :
    (t * (-(B * J) * (1 + I))) ^ 3 + A * (t * (-(B * J) * (1 + I))) + B =
      t ^ 3 * ((-(B * J) * (1 + I)) ^ 3 + A * (-(B * J) * (1 + I)) + B) := by
  lin_comb (B * I * t ^ 3 - B * I * t + B * t ^ 3 - B * t) * hJ, (B * t - B) * hI

theorem den_form_fp (Z u : Fp) :
    Z * u ^ 2 * (Z * u ^ 2) + Z * u ^ 2 = Z ^ 2 * u ^ 4 + Z * u ^ 2 := by ring_eq

/-- g'(x2) = (Z u^2)^3 g'(x1) when tv1 != 0. -/
theorem swu1_gx2 (u x1 : Fp) (hd : (swu1_den u).out ≠ 0) (hx : x1 = (swu1_x1 (swu1_den u).out).out) :
    g1' (z1 * u ^ 2 * x1) = (z1 * u ^ 2) ^ 3 * g1' x1 := by
  obtain ⟨_, e⟩ := swu1_x1_eq _ hd
  have hI : (z1 * u ^ 2 * (z1 * u ^ 2) + z1 * u ^ 2) * ifp (swu1_den u).out = 1 := by
    rw [den_form_fp, ← swu1_den_eq]; exact ifp_mul _ hd
  rw [hx, e]; unfold g1'
  exact swu_gx2_fp a1 b1 (z1 * u ^ 2) (ifp a1) _ (ifp_mul _ a1_ne) hI

/-- The drivers' x1 for tv1 = 0 (the Cairo literal) is B'/(Z A'). -/
def x0_1 : Fp := cst (u384N 0xbe8e2c4ff7d4816af76d2814 0x310d5ce1d27d1aadf79a5d5c 0x591ea140683bca0c62efb105
  0x123939a31626a32de772bc7a)

theorem x0_1_eq : x0_1 * (z1 * a1) = b1 := by decide +kernel

/-- RFC 9380's condition 4 on Z: g'(B'/(Z A')) is a square. -/
theorem chi_gx0_1 : chi (g1' x0_1) = 1 := by rw [chi_fpow]; decide +kernel

/-! ## The 11-isogeny (RFC 9380 E.2) -/

/-- x_num = sum of k_(1,i) x^i. -/
def xNum1 (x : Fp) : Fp := rfcPoly g1xn x
/-- x_den = x^10 + sum of k_(2,i) x^i. -/
def xDen1 (x : Fp) : Fp := x ^ 10 + rfcPoly g1xd x
def yNum1 (x : Fp) : Fp := rfcPoly g1yn x
/-- y_den = x^15 + sum of k_(4,i) x^i. -/
def yDen1 (x : Fp) : Fp := x ^ 15 + rfcPoly g1yd x

theorem ev_xn1 (x : Fp) : ev g1xn x = xNum1 x := by rw [ev_eq, xNum1, rfcPoly_eq]
theorem ev_yn1 (x : Fp) : ev g1yn x = yNum1 x := by rw [ev_eq, yNum1, rfcPoly_eq]
theorem ev_xd1 (x : Fp) : ev (g1xd ++ [1]) x = xDen1 x := by
  rw [ev_eq, peval_monic, xDen1, rfcPoly_eq]; rfl
theorem ev_yd1 (x : Fp) : ev (g1yd ++ [1]) x = yDen1 x := by
  rw [ev_eq, peval_monic, yDen1, rfcPoly_eq]; rfl

theorem iso1_den_eq (x : Fp) : (iso1_den x).out = (xDen1 x, yDen1 x) := by
  rw [iso1_den_ref, iso1Den, ev_xd1, ev_yd1]

theorem iso1_ok_iff (p : G1 Fp) : (iso1 p).ok ↔ xDen1 p.x ≠ 0 ∧ yDen1 p.x ≠ 0 := by
  rw [iso1_ok, iso1Den, ev_xd1, ev_yd1]

/-- `iso1` is RFC 9380's (x_num/x_den, y' y_num/y_den). -/
theorem iso1_eq (p : G1 Fp) :
    (iso1 p).out = ⟨xNum1 p.x * inv (xDen1 p.x), p.y * (yNum1 p.x * inv (yDen1 p.x))⟩ := by
  rw [iso1_ref, iso1Map, ev_xn1, ev_xd1, ev_yn1, ev_yd1]

theorem iso1_identity (x : Fp) :
    g1' x * yNum1 x ^ 2 * xDen1 x ^ 3 = (xNum1 x ^ 3 + 4 * xDen1 x ^ 3) * yDen1 x ^ 2 := by
  have h := congrArg (fun l => peval l x) g1_iso_poly
  simp only [peval_pmul, peval_padd, peval_pscale] at h
  have e0 : peval [B1, A1, 0, 1] x = g1' x := by
    simp only [peval, g1', BlsTower.cst0, cst1, ca1, cb1]; generalize a1 = A; generalize b1 = B; ring_eq
  have e1 : peval g1xn x = xNum1 x := (rfcPoly_eq _ _).symm
  have e2 : peval g1yn x = yNum1 x := (rfcPoly_eq _ _).symm
  have e3 : peval (g1xd ++ [1]) x = xDen1 x := by rw [peval_monic, xDen1, rfcPoly_eq]; rfl
  have e4 : peval (g1yd ++ [1]) x = yDen1 x := by rw [peval_monic, yDen1, rfcPoly_eq]; rfl
  have e5 : (cst 4 : Fp) = 4 := rfl
  rw [e0, e1, e2, e3, e4, e5] at h
  lin_comb h

/-- An isogeny-shaped rational map sends y^2 = G to y^2 = x^3 + b when
G y_num^2 x_den^3 = (x_num^3 + b x_den^3) y_den^2 and the denominators
are units. -/
theorem iso_on_curve_ring {α : Type} [CommRing α] (y G XN XD YN YD Ix Iy b : α)
    (hc : y * y = G) (H : G * YN ^ 2 * XD ^ 3 = (XN ^ 3 + b * XD ^ 3) * YD ^ 2) (hx : XD * Ix = 1)
    (hy : YD * Iy = 1) :
    (y * (YN * Iy)) * (y * (YN * Iy)) = (XN * Ix) * (XN * Ix) * (XN * Ix) + b := by
  lin_comb (YN ^ 2 * Iy ^ 2) * hc, (Iy ^ 2 * Ix ^ 3) * H,
    (-G * YN ^ 2 * Iy ^ 2 * ((XD * Ix) ^ 2 + XD * Ix + 1) + b * ((XD * Ix) ^ 2 + XD * Ix + 1) * (YD * Iy) ^ 2) * hx,
    (XN ^ 3 * Ix ^ 3 * (YD * Iy + 1) + b * (YD * Iy + 1)) * hy

/-- `iso1` maps a point of E1' to a point of E: y^2 = x^3 + 4. -/
theorem iso1_on_curve (p : G1 Fp) (hc : p.y * p.y = g1' p.x) (h : (iso1 p).ok) :
    (iso1 p).out.y * (iso1 p).out.y = (iso1 p).out.x * (iso1 p).out.x * (iso1 p).out.x + 4 := by
  rw [iso1_ok_iff] at h
  rw [iso1_eq]
  exact iso_on_curve_ring p.y (g1' p.x) _ _ _ _ _ _ 4 hc (iso1_identity p.x) (inv_mul' _ h.1)
    (inv_mul' _ h.2)

/-! ## Fp2 -/

theorem rmul (x y : F2 Fp) : Ref.mul x y = x * y := rfl
theorem radd (x y : F2 Fp) : Ref.add x y = x + y := rfl
theorem rsub (x y : F2 Fp) : Ref.sub x y = x - y := rfl
theorem rneg (x : F2 Fp) : Ref.neg x = -x := by
  apply F2.ext <;> simp only [Ref.neg, Ref.fneg, BlsTower.cst0, neg_def] <;> grind
theorem cst2_one : (cst2 (1, 0) : F2 Fp) = 1 := rfl

theorem mul_inv2 (d : F2 Fp) (h : norm2 d ≠ 0) : d * Ref.inv2 d = 1 := by
  have hi := inv_mul' _ h
  obtain ⟨a, b⟩ := d
  simp only [norm2] at hi
  simp only [Ref.inv2, Ref.fneg, BlsTower.cst0]
  generalize inv (a * a + b * b) = i at *
  apply F2.ext
  · show a * (a * i) - b * (0 - b * i) = 1; lin_comb hi
  · show a * (0 - b * i) + b * (a * i) = 0; ring_eq

/-- The norm a^2 + b^2 vanishes only at 0 (-1 is not a square). -/
theorem norm2_eq_zero (v : F2 Fp) : norm2 v = 0 ↔ v = 0 := by
  obtain ⟨a, b⟩ := v
  simp only [norm2]
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      have : a * a = 0 := by lin_comb h
      rcases mul_eq_zero blsP_prime this with ha | ha <;> (subst ha; rfl)
    · exfalso
      have hi := inv_mul' b hb
      have : (a * inv b) * (a * inv b) = -1 := by lin_comb (inv b * inv b) * h, (-1 - inv b * b) * hi
      have h2 := chi_sq (a * inv b) (by intro h0; rw [h0] at this; exact neg_one_ne_one.symm (by grind))
      rw [this, chi_neg_one] at h2
      exact neg_one_ne_one h2
  · intro h; cases h; rfl

/-- `f2_norm` is the norm. -/
theorem f2_norm_eq (v : F2 Fp) : (f2_norm v).out = v.a * v.a + v.b * v.b := by rw [f2_norm_ref]; rfl

theorem norm2_mul (x y : F2 Fp) : norm2 (x * y) = norm2 x * norm2 y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [norm2, mul_def]; ring_eq

/-! ## Simplified SWU onto E2' (constants of 8.8.2) -/

def a2 : F2 Fp := cst2 A2
def b2' : F2 Fp := cst2 B2
def z2 : F2 Fp := cst2 Z2
theorem ca2 : (cst2 A2 : F2 Fp) = a2 := rfl
theorem cb2 : (cst2 B2 : F2 Fp) = b2' := rfl
theorem cz2 : (cst2 Z2 : F2 Fp) = z2 := rfl
/-- I, with I^2 = -1. -/
def I2 : F2 Fp := ⟨0, 1⟩

theorem a2_eq : a2 = 240 * I2 := by decide +kernel
theorem b2_eq : b2' = 1012 * (1 + I2) := by decide +kernel
theorem z2_eq : z2 = -(2 + I2) := by decide +kernel
theorem norm_a2 : norm2 a2 ≠ 0 := by decide +kernel
theorem norm_z2 : norm2 z2 = 5 := by decide +kernel

def g2' (x : F2 Fp) : F2 Fp := x ^ 3 + a2 * x + b2'

theorem swu2_den_eq (u : F2 Fp) : (swu2_den u).out = z2 ^ 2 * u ^ 4 + z2 * u ^ 2 := by
  rw [swu2_den_ref]; simp only [swuDen2, rmul, radd, cz2]; generalize z2 = Z; ring_eq

theorem swu2_x1_eq (d : F2 Fp) (hd : norm2 d ≠ 0) :
    (swu2_x1 d).ok ∧ (swu2_x1 d).out = -(b2' * inv2 a2) * (1 + inv2 d) := by
  refine ⟨by rw [swu2_x1_ok]; exact ⟨norm_a2, hd⟩, ?_⟩
  rw [swu2_x1_ref]; simp only [swuX1_2, rmul, radd, rneg, cst2_one, ca2, cb2]

theorem swu2_g_eq (x1 u : F2 Fp) :
    (swu2_g x1 u).out = (g2' x1, z2 * u ^ 2 * x1, g2' (z2 * u ^ 2 * x1)) := by
  rw [swu2_g_ref]; simp only [swuG2, gx2, g2', rmul, radd, Prod.mk.injEq, ca2, cb2, cz2]
  generalize a2 = A; generalize b2' = B; generalize z2 = Z
  refine ⟨?_, ?_, ?_⟩ <;> ring_eq

theorem swu2_gx2 (u x1 : F2 Fp) (hd : norm2 (swu2_den u).out ≠ 0) (hx : x1 = (swu2_x1 (swu2_den u).out).out) :
    g2' (z2 * u ^ 2 * x1) = (z2 * u ^ 2) ^ 3 * g2' x1 := by
  obtain ⟨_, e⟩ := swu2_x1_eq _ hd
  have hI := mul_inv2 _ hd
  have hJ := mul_inv2 _ norm_a2
  rw [hx, e]
  generalize inv2 (swu2_den u).out = I at *
  generalize inv2 a2 = J at *
  rw [swu2_den_eq] at hI
  have hI2 : (z2 * u ^ 2 * (z2 * u ^ 2) + z2 * u ^ 2) * I = 1 := by
    generalize z2 = Z at *; lin_comb hI
  clear hI e hd hx
  unfold g2'
  generalize a2 = A at *; generalize b2' = B at *; generalize z2 = Z at *
  lin_comb (B * I * (Z * u ^ 2) ^ 3 - B * I * (Z * u ^ 2) + B * (Z * u ^ 2) ^ 3 - B * (Z * u ^ 2)) * hJ,
    (B * (Z * u ^ 2) - B) * hI2

/-- The drivers' x1 for tv1 = 0 is B'/(Z A'). -/
def x0_2 : F2 Fp :=
  ⟨cst (u384N 0x5edb81b4e3ac4f5c28f5bd27 0x66f64ac7a265a9305e1a40da 0x28e2deeebe8d5d97ca64b6d 0x1a59d4b6bbf912a32d63b43),
   cst (u384N 0x94c17ae10efa11eb851e7336 0x324df24a0f7ffa93045d3d6f 0x3ba1230aa0bcc9f87d923077 0x15103a07f641331bb298f5ed)⟩

theorem x0_2_eq : x0_2 * (z2 * a2) = b2' := by decide +kernel

/-- g'(B'/(Z A')) has a square norm (so it is a square in Fp2, `f2_sqrt`). -/
theorem chi_gx0_2 : chi (norm2 (g2' x0_2)) = 1 := by rw [chi_fpow]; decide +kernel

/-! ## The 3-isogeny (RFC 9380 E.3) -/

def xNum2 (x : F2 Fp) : F2 Fp := rfcPoly2 g2xn x
def xDen2 (x : F2 Fp) : F2 Fp := x ^ 2 + rfcPoly2 g2xd x
def yNum2 (x : F2 Fp) : F2 Fp := rfcPoly2 g2yn x
def yDen2 (x : F2 Fp) : F2 Fp := x ^ 3 + rfcPoly2 g2yd x

theorem ev2_xn2 (x : F2 Fp) : ev2 g2xn x = xNum2 x := by rw [ev2_eq, xNum2, rfcPoly2_eq]
theorem ev2_yn2 (x : F2 Fp) : ev2 g2yn x = yNum2 x := by rw [ev2_eq, yNum2, rfcPoly2_eq]
theorem ev2_xd2 (x : F2 Fp) : ev2 (g2xd ++ [(1, 0), (0, 0)]) x = xDen2 x := by
  rw [ev2_eq, show g2xd ++ [(1, 0), (0, 0)] = (g2xd ++ [(1, 0)]) ++ [(0, 0)] from rfl, peval2_pad, peval2_monic,
    xDen2, rfcPoly2_eq]; rfl
theorem ev2_yd2 (x : F2 Fp) : ev2 (g2yd ++ [(1, 0)]) x = yDen2 x := by
  rw [ev2_eq, peval2_monic, yDen2, rfcPoly2_eq]; rfl

theorem iso2_den_eq (x : F2 Fp) : (iso2_den x).out = (xDen2 x, yDen2 x) := by
  rw [iso2_den_ref, iso2Den, ev2_xd2, ev2_yd2]

theorem iso2_ok_iff (p : G2 Fp) : (iso2 p).ok ↔ xDen2 p.x ≠ 0 ∧ yDen2 p.x ≠ 0 := by
  rw [iso2_ok, iso2Den, ev2_xd2, ev2_yd2, Ne, Ne, Ne, Ne, norm2_eq_zero, norm2_eq_zero]

theorem iso2_eq (p : G2 Fp) :
    (iso2 p).out = ⟨xNum2 p.x * inv2 (xDen2 p.x), p.y * (yNum2 p.x * inv2 (yDen2 p.x))⟩ := by
  rw [iso2_ref, iso2Map, ev2_xn2, ev2_xd2, ev2_yn2, ev2_yd2]; rfl

theorem iso2_identity (x : F2 Fp) :
    g2' x * yNum2 x ^ 2 * xDen2 x ^ 3 = (xNum2 x ^ 3 + cst2 (4, 4) * xDen2 x ^ 3) * yDen2 x ^ 2 := by
  have h := congrArg (fun l => peval2 l x) g2_iso_poly
  simp only [peval2_pmul, peval2_padd, peval2_pscale] at h
  have e0 : peval2 [B2, A2, (0, 0), (1, 0)] x = g2' x := by
    simp only [peval2, g2', cst2_one, cst2_zero, ca2, cb2]; generalize a2 = A; generalize b2' = B; ring_eq
  have e1 : peval2 g2xn x = xNum2 x := (rfcPoly2_eq _ _).symm
  have e2 : peval2 g2yn x = yNum2 x := (rfcPoly2_eq _ _).symm
  have e3 : peval2 (g2xd ++ [(1, 0)]) x = xDen2 x := by rw [peval2_monic, xDen2, rfcPoly2_eq]; rfl
  have e4 : peval2 (g2yd ++ [(1, 0)]) x = yDen2 x := by rw [peval2_monic, yDen2, rfcPoly2_eq]; rfl
  rw [e0, e1, e2, e3, e4] at h
  generalize (cst2 (4, 4) : F2 Fp) = b at *
  lin_comb h

/-- `iso2` maps a point of E2' to the twist y^2 = x^3 + 4 (1 + I). -/
theorem iso2_on_curve (p : G2 Fp) (hc : p.y * p.y = g2' p.x) (h : (iso2 p).ok) :
    BlsTwist.OnTwist (iso2 p).out := by
  rw [iso2_ok, iso2Den, ev2_xd2, ev2_yd2] at h
  rw [iso2_eq]
  exact iso_on_curve_ring p.y (g2' p.x) _ _ _ _ _ _ (cst2 (4, 4)) hc (iso2_identity p.x) (mul_inv2 _ h.1)
    (mul_inv2 _ h.2)

/-! ## psi (RFC 9380 G.3) and phi -/

theorem psi_c1 : Tower.F2.mul (cst2 psiX) (Tower.F2.pow BlsTower.X 384 ((blsP - 1) / 3)) = Tower.F2.one := by
  decide +kernel
theorem psi_c2 : Tower.F2.mul (cst2 psiY) (Tower.F2.pow BlsTower.X 384 ((blsP - 1) / 2)) = Tower.F2.one := by
  decide +kernel

/-- RFC 9380's psi2 constant 1/2^((p - 1)/3). -/
def psi2c : Nat := 0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaac

theorem psi2c_eq : (cst psi2c : Fp) * 2 ^ ((blsP - 1) / 3) = 1 := by
  rw [← fpow_eq _ 384 _ (by decide)]; decide +kernel

theorem negY_eq (q : G2 Fp) : negY q = ⟨q.x, -q.y⟩ := by rw [negY, rneg]

/-- psi's constants: c1 = (0, k) with k^2 = 1/2^((p - 1)/3), N(c2) = -1, and
the facts psi_on_twist needs (c2^2 = c1^3, conj(b) c2^2 = b). -/
theorem psi_consts :
    (cst psiX.1 : Fp) = 0 ∧ (cst psiX.2 : Fp) * cst psiX.2 = cst psi2c ∧
    (cst psiY.1 : Fp) * cst psiY.1 + cst psiY.2 * cst psiY.2 = -1 ∧
    (cst2 psiY : F2 Fp) * cst2 psiY = cst2 psiX * cst2 psiX * cst2 psiX ∧
    (cst2 (4, blsP - 4) : F2 Fp) * (cst2 psiY * cst2 psiY) = cst2 BlsRef.b2 := by
  decide +kernel

/-- psi(psi(x, y)) = (c x, -y), c = 1/2^((p - 1)/3) (RFC 9380 G.3 psi2). -/
theorem psi_psi (q : G2 Fp) : psiR (psiR q) = ⟨q.x * cst2 (psi2c, 0), -q.y⟩ := by
  obtain ⟨h0, hk, hN, -, -⟩ := psi_consts
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [psiR, Ref.mul, Ref.conj, Ref.fneg, Ref.cst2, BlsTower.cst0, mul_def, neg_def] at *
  rw [h0]
  generalize (cst psiX.2 : Fp) = k at *
  generalize (cst psiY.1 : Fp) = q0 at *
  generalize (cst psiY.2 : Fp) = q1 at *
  apply G2.ext <;> apply F2.ext <;> dsimp only
  · lin_comb a * hk
  · lin_comb b * hk
  · lin_comb c * hN
  · lin_comb d * hN

theorem cst_b2c : (cst (blsP - 4) : Fp) = -4 := by decide +kernel

/-- psi maps the twist y^2 = x^3 + 4 (1 + I) to itself. -/
theorem psi_on_twist (q : G2 Fp) (h : BlsTwist.OnTwist q) : BlsTwist.OnTwist (psiR q) := by
  obtain ⟨-, -, -, hc, hb⟩ := psi_consts
  have h' : Ref.conj q.y * Ref.conj q.y = Ref.conj q.x * Ref.conj q.x * Ref.conj q.x + cst2 (4, blsP - 4) := by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
    unfold BlsTwist.OnTwist at h
    have h1 := congrArg F2.a h
    have h2 := congrArg F2.b h
    simp only [mul_def, add_def, Ref.cst2, BlsRef.b2, BlsTower.cst4] at h1 h2
    simp only [Ref.conj, Ref.fneg, BlsTower.cst0, Ref.cst2, cst_b2c, BlsTower.cst4, mul_def, add_def]
    apply F2.ext <;> dsimp only
    · lin_comb h1
    · lin_comb (-1) * h2
  unfold BlsTwist.OnTwist psiR
  simp only [rmul]
  generalize Ref.conj q.y = Y at *
  generalize Ref.conj q.x = X at *
  generalize (cst2 psiX : F2 Fp) = C1 at *
  generalize (cst2 psiY : F2 Fp) = C2 at *
  generalize (cst2 (4, blsP - 4) : F2 Fp) = bc at *
  generalize (Ref.cst2 BlsRef.b2 : F2 Fp) = b at *
  lin_comb (C2 * C2) * h', (X * X * X) * hc, hb

theorem psi_on_twist' (q : G2 Fp) (h : BlsTwist.OnTwist q) : BlsTwist.OnTwist (psi q).out := by
  rw [psi_ref]; exact psi_on_twist q h

/-- `g2_psis q` = (-psi(q), psi^2(q), -psi^3(q)). -/
theorem g2_psis_eq (q : G2 Fp) :
    (g2_psis q).out = (⟨(psiR q).x, -(psiR q).y⟩, psiR (psiR q), ⟨(psiR (psiR (psiR q))).x, -(psiR (psiR (psiR q))).y⟩) := by
  rw [g2_psis_ref, negY_eq, negY_eq]

/-- BETA is a primitive cube root of unity. -/
theorem beta_cube : (cst beta : Fp) * cst beta + cst beta + 1 = 0 ∧ (cst beta : Fp) ≠ 1 := by decide +kernel

/-- phi(x, y) = (BETA x, y) maps E to itself. -/
theorem phi_on_curve (p : G1 Fp) (h : p.y * p.y = p.x * p.x * p.x + 4) :
    p.y * p.y = (cst beta * p.x) * (cst beta * p.x) * (cst beta * p.x) + 4 := by
  have hb := beta_cube.1
  generalize (cst beta : Fp) = β at *
  lin_comb h, ((1 - β) * (p.x * p.x * p.x)) * hb

/-- The G1 check's last circuit is zero exactly when phi(p) = -t. -/
theorem g1_endo_zero (p t : G1 Fp) : (g1_endo p t).out = (0, 0) ↔ (cst beta * p.x = t.x ∧ p.y = -t.y) := by
  rw [g1_endo_ref, Prod.mk.injEq]
  generalize (cst beta : Fp) = β
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(by lin_comb h1), (by lin_comb h2)⟩
  · rintro ⟨h1, h2⟩; exact ⟨(by lin_comb h1), (by lin_comb h2)⟩

/-- The G2 check's last circuit is zero exactly when psi(q) = -t. -/
theorem g2_endo_zero (q t : G2 Fp) : (g2_endo q t).out = (0, 0) ↔ psiR q = ⟨t.x, -t.y⟩ := by
  rw [g2_endo_ref, Prod.mk.injEq, rsub, radd]
  constructor
  · rintro ⟨h1, h2⟩; apply G2.ext
    · show (psiR q).x = t.x; lin_comb h1
    · show (psiR q).y = -t.y; lin_comb h2
  · intro h; rw [h]; constructor <;> dsimp only <;> ring_eq

end

end Hyperdrive.PrecompileProof.BlsMap
