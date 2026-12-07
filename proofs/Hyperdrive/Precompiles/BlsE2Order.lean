import Hyperdrive.Precompiles.BlsG2
import Hyperdrive.Precompiles.EcCount
import Hyperdrive.Precompiles.GroupPrimes

/-!
# bls12-381 E2: the group order and the Frobenius relation, by certificate

Proves the two facts `BlsG2.clearG2_heff` used to take as hypotheses,
with no theory of the Frobenius endomorphism or of point counting:

- `orderE2 : OrderE2`: n = h2 r kills every point of E2(Fp2).
- `psiFrob : PsiFrob`: psi^2 + (|x| - 1) psi + p = 0 on E2.

The argument (EcCount.lean):

1. Counting. A point is O or (x, y) with y^2 = x^3 + b; the code
   2 enc(x) + [y is the larger root] (O -> 2 p^2) is injective with
   values below 2 p^2 + 1 (`EcCount.codeE_inj`, `codeE_lt`), so E2 has at
   most 2 p^2 + 1 points.
2. Two generators. P1 has order n1 = N / 299 = 13 23 2713 11953 262069 r L
   and P2 has order 299 = 13 23 (`EcCount.order_of_cert`: n P = O and
   (n / q) P != O for each prime q, primes by Pocklington certificates in
   GroupPrimes.lean). P2 is independent of <P1>: for l = 13, 23 the
   point (299 / l) P2 is none of the l points k (n1 / l) P1
   (`EcCount.indep`). So the i P1 + j P2 (i < n1, j < 299) are N
   distinct points, and N = n1 299 > (2 p^2 + 1) / 2: if some R were
   outside their span, R + span would be N more points, more than the
   codes allow (`EcCount.gen2`). Every R is i P1 + j P2.
3. Then n R = O because n P1 = n P2 = O, and psi^2 R + (|x| - 1) psi R
   + p R = O because the left side is additive in R and vanishes at P1
   and P2 (computed).

The scalar multiplications are computed by the kernel (`decide +kernel`)
in Jacobian coordinates (`EcCount.smulJ`, proved to represent
`EcGroup.smul`); the points are literals found offline, checked here.
s = 13 23 2713 11953 262069, L the 448-bit prime of h2.
-/

namespace Hyperdrive.PrecompileProof.BlsG2

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls EcModule EcGroup EcCount Prime
open Lean.Grind AddCommMonoid AddCommGroup NatModule IntModule

noncomputable section

set_option maxRecDepth 100000

instance : IntModule G := intModule assocT

/-! ## The points -/

/-- P1, of order n1 = N / 299: x = 2. -/
def P1x : F2 Fp := cst2 (0x2,
  0x0)
def P1y : F2 Fp := cst2 (0x13a59858b6809fca4d9a3b6539246a70051a3c88899964a42bc9a69cf9acdd9dd387cfa9086b894185b9a46a402be73,
  0x2d27e0ec3356299a346a09ad7dc4ef68a483c3aed53f9139d2f929a3eecebf72082e5e58c6da24ee32e03040c406d4f)
theorem P1_on : OnC (0 : F2 Fp) bT (.P P1x P1y) := by
  show P1y * P1y = P1x * P1x * P1x + 0 * P1x + bT; decide +kernel
abbrev gP1 : G := mkP F2fld bT P1x P1y P1_on

/-- P2, of order 299: [n1 / 299] of the point with x = 5. -/
def P2x : F2 Fp := cst2 (0x16c0eb34d5f454d995c6cd43aaac0a89d60d48844ad9242d896e0cddde32d210caabaa095c956fbb5ef6dfd00ae5c293,
  0x14bba99adef0ba7258a648cfa06d27cf336d2e95dc18d3b35f3bccd73df03ca9914676cf7facce6bd95c02c535cb02d7)
def P2y : F2 Fp := cst2 (0x74712305b5cb3c91a4ad6b9d0398126f4e16a1f7fbc402303b98f54e048cec349124d710d58d1e3da2a8b145341d995,
  0x155652593a123654fce2f24602f0144d41b95c37fd194fc257bc281d9cfc53734245c23b8ec986259b12b8b027c2b479)
theorem P2_on : OnC (0 : F2 Fp) bT (.P P2x P2y) := by
  show P2y * P2y = P2x * P2x * P2x + 0 * P2x + bT; decide +kernel
abbrev gP2 : G := mkP F2fld bT P2x P2y P2_on

/-- U = [L r] P1. -/
def Ux : F2 Fp := cst2 (0x4cb927b9a31cd1ea14a0bac91bd30b79d9ec6655d57545f9a5232146fd7bf91ad48e40778fb6a141adcedbf98fcfec9,
  0xcf95b9116ccdb5df61b11ddf5ed3063b725c31384972124ff878f12a41c5aa274da1237be10f3060433b547ad069f7d)
def Uy : F2 Fp := cst2 (0x7f4ca4e435f799e212226d6e78c263ba441270d8b44ff09875f2cb7952f08a3c7687c6d8218567c03f8b886b0ee260f,
  0xe87da89a92b94433f30ab6b5af866b834a1d3fc18bafcb93af5107a729fa3ccd77fbe59768f16e79eaba5386c6c9c2a)
theorem U_on : OnC (0 : F2 Fp) bT (.P Ux Uy) := by
  show Uy * Uy = Ux * Ux * Ux + 0 * Ux + bT; decide +kernel
abbrev gU : G := mkP F2fld bT Ux Uy U_on

/-- V = [s] P1. -/
def Vx : F2 Fp := cst2 (0x136eb1d9ac05a398e6f04571168b47aad4dd710f2753c9eb218ec9a07dd477953d44b636f9388246f10845d886aa6d2f,
  0x106d0915163fcc6dd2ff963c887d769942564606910712eb6329f41a073852fb76dc483f4f3c85e7ffeb15c5eb14102a)
def Vy : F2 Fp := cst2 (0x84fdda65799dbde906d4986a1590c5714d70eebe4e27320865c9bd19f70a8333cd996086439c5662c4bdf7805eb0cb6,
  0x12b7b75b3e9815579648ef95f560cbd9217a5a6d91d6f8fa5e3e9f94dbbfd6d8f91332f4fb96af000f67726066aa562a)
theorem V_on : OnC (0 : F2 Fp) bT (.P Vx Vy) := by
  show Vy * Vy = Vx * Vx * Vx + 0 * Vx + bT; decide +kernel
abbrev gV : G := mkP F2fld bT Vx Vy V_on

/-- A13 = [n1 / 13] P1. -/
def A13x : F2 Fp := cst2 (0xcb0e212c0086b3c9291148d76e22c0ec857d9f256c9bbb87d9034e5b2266319ca20324ab0d0390e637e7c57bffa3f37,
  0x177ade2e475e137b2b237f727a95fb4a27ce084c5a5dc5df3398c972a630f727c84a521e3bb19becb4fbe7c6a77c79c9)
def A13y : F2 Fp := cst2 (0x6ac672a8c14aa551ed7ea962602ca310c9c93679230c651c7972417990939906157057d5ffeb7ea38e3f6098c19a58b,
  0x105777c4370e7cc452109c0086336ebf1df5c93912efb800aebe8884df10170591f8dc530f6e98b700d81edc55521f2c)
theorem A13_on : OnC (0 : F2 Fp) bT (.P A13x A13y) := by
  show A13y * A13y = A13x * A13x * A13x + 0 * A13x + bT; decide +kernel
abbrev gA13 : G := mkP F2fld bT A13x A13y A13_on

/-- A23 = [n1 / 23] P1. -/
def A23x : F2 Fp := cst2 (0x2bfdc6557ae6023131e8befed8e1489c93a179692132d166f5861b1a4637793b8ca75bba25d67b64256ea9c762f7c76,
  0xbd7d1811197c119286d05517fdf3c73dbd99fd6a9d63f2a6c7d3ce08e7bf2b33c967f6c44ff76733b9760d25624ec4)
def A23y : F2 Fp := cst2 (0x8aab8474957dda9dd2b7d15fd8350101d95935efc79fcdebb02acdfdb475461921c365f63d84a80c75329bdd3733d01,
  0x1613b9d7ad87a79bc360e9f74abf78539051a5898b4318c75cc7e2edeb5c815ceb19524be1ba82e8c350feae061cca24)
theorem A23_on : OnC (0 : F2 Fp) bT (.P A23x A23y) := by
  show A23y * A23y = A23x * A23x * A23x + 0 * A23x + bT; decide +kernel
abbrev gA23 : G := mkP F2fld bT A23x A23y A23_on

/-- B13 = [23] P2. -/
def B13x : F2 Fp := cst2 (0xaa9c418f3d1d25f809baa7d4312fc92b8436120602f0cbcb3e0dbddc9a525e0ec27063821b207fb10413cc8b3b31553,
  0xf9fbda39e4f20c3b03e433df4aba7e2f42c003cdcb56cffdb86936fc5ca122f8464991981344bb53a00686c2d432511)
def B13y : F2 Fp := cst2 (0x4d99775e12f9d1a8c52763b62a5f590cf1fc5a438545fdb888812aab3ce15670b5c9bc734a1acdb837081f7cdad07c8,
  0x14832825ba9b359468595755617cfe29fdf83eeff0944f9333ea38af1ce32c1151ea02a22ce999ed3d7fc6b99b97237)
theorem B13_on : OnC (0 : F2 Fp) bT (.P B13x B13y) := by
  show B13y * B13y = B13x * B13x * B13x + 0 * B13x + bT; decide +kernel
abbrev gB13 : G := mkP F2fld bT B13x B13y B13_on

/-- B23 = [13] P2. -/
def B23x : F2 Fp := cst2 (0x14ed37e7aecf9fe11d444a2535865811fdd24957ec455cef28ea9e9f6ae0ad8b65d71059de31595552b3439b1a6448e,
  0x17fa4485dfa591c51cd273d8a003096fa699587e1f294e3b6259492a14a101d87dcf5cd681c801e93fa71d81daf4f569)
def B23y : F2 Fp := cst2 (0x8ee1cb13f17d431f00dc5b72b9e61a37c65780e74060ff7bf8ac8b13b2f7c552094157a766e2edbedef6aa836ea6912,
  0x18650c20e869f8d698424203f7971d88fe0ba05406bbdbd9fcc4fa17f2addd493bf36885b65cbf3c5c84ef355a1e836e)
theorem B23_on : OnC (0 : F2 Fp) bT (.P B23x B23y) := by
  show B23y * B23y = B23x * B23x * B23x + 0 * B23x + bT; decide +kernel
abbrev gB23 : G := mkP F2fld bT B23x B23y B23_on

/-- AP1 = [p] P1. -/
def AP1x : F2 Fp := cst2 (0x3771342170c33b5fa4169a2a9ce9c20bf7a3a271fd2edbd932440981df56445313d1965fc191e3d20708ba611986cd3,
  0x15aebd3bd4e1421222234e2d8340c8036e45669d3006f672405c8614314ec34b4ebd9c7a115e3ceb877802f84508b6e2)
def AP1y : F2 Fp := cst2 (0x3cd628e649a0847a35b0e9e23a9b9c2f90a1c61952f6f522b8c2f3ab94064888a078f3b479a73a8400b8dbb9ab2948e,
  0x1412aa37c69a08e42598e68bb96e6380279257895e5afed79a8b886fbc69c2ed5536002247969afc80517ade14cd7b2b)
theorem AP1_on : OnC (0 : F2 Fp) bT (.P AP1x AP1y) := by
  show AP1y * AP1y = AP1x * AP1x * AP1x + 0 * AP1x + bT; decide +kernel
abbrev gAP1 : G := mkP F2fld bT AP1x AP1y AP1_on

/-- BP1 = [|x| - 1] psi(P1). -/
def BP1x : F2 Fp := cst2 (0xb3e39a5c1b3ca4db20d2219266775674ecb4c10e5022902038114de6372f0fa64e62c9f6a99123cba9a83fddc560416,
  0x2545eeeaf6176080dd96686219c3faf9e129f03cddeb7b70d6c5386d763280fea326e2ab154f2fe0d25270f41812e5c)
def BP1y : F2 Fp := cst2 (0xcb1baad71c1f7bdf4af88754fbf7f9097135f00e3caf1d0a6f598768051d7c1eb46655e5b5b8354f5e03ec03b3170a8,
  0x14ae20c1a5966514410c63a682630c03bee14b7ee0e6e911658a37ad6199dae7d3051aea35393de69831d01fa65161ae)
theorem BP1_on : OnC (0 : F2 Fp) bT (.P BP1x BP1y) := by
  show BP1y * BP1y = BP1x * BP1x * BP1x + 0 * BP1x + bT; decide +kernel
abbrev gBP1 : G := mkP F2fld bT BP1x BP1y BP1_on

/-- AP2 = [p] P2. -/
def AP2x : F2 Fp := cst2 (0x8c55e6359537c6b60ed7d8230ab87c72dd22f002f176b45ccfb6bdf78d6b03711e9b3062b5e29d8d71d5ec56cba8e4f,
  0xc8af1ef099086731a85e3be6470051c2a0a8b710f6a4a25ecd7859c1283b38b67b5f335aa504f858c42986e93da8c17)
def AP2y : F2 Fp := cst2 (0xd8f36408ff8d9a73dbfc029f3198d6b39c497547ec230982f7d49ce0b62f02806f3a2e14416fe2bcb3d6c378f747115,
  0xd8c8f591947c35ac02cde9ad9fb99a91b13886db86ce9678e385c78ae37d221fd4b974a4e67f85497f074faec67931c)
theorem AP2_on : OnC (0 : F2 Fp) bT (.P AP2x AP2y) := by
  show AP2y * AP2y = AP2x * AP2x * AP2x + 0 * AP2x + bT; decide +kernel
abbrev gAP2 : G := mkP F2fld bT AP2x AP2y AP2_on

/-- BP2 = [|x| - 1] psi(P2). -/
def BP2x : F2 Fp := cst2 (0x911742ff2cf29a8e4a80388af93c7195904dcbf91a39ff98070bf65d81b192e0eb717f5f52058deb28c365eb84aba6c,
  0xb77ed4c48874dd072d103aa8693a513e4b3c47e1d4ded17d5b545d044b243d41eb7061731eba8a53876472c883ca4)
def BP2y : F2 Fp := cst2 (0x8092ab3ee9679e5619cb0b5bf937e62ece126c6a36849b616ac42613344174ed0c7fe4f0f577315ded85a6d561aa932,
  0xef03b944817c6a0ac706c5d573e8fe6e1f55caf138340c519aef655db0e53946a18aa5c73e2c2a881866ea0cdc42f3a)
theorem BP2_on : OnC (0 : F2 Fp) bT (.P BP2x BP2y) := by
  show BP2y * BP2y = BP2x * BP2x * BP2x + 0 * BP2x + bT; decide +kernel
abbrev gBP2 : G := mkP F2fld bT BP2x BP2y BP2_on

/-! ## The scalars -/

abbrev rr : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
abbrev LB : Nat :=
  402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249
abbrev sB : Nat := 13 * 23 * 2713 * 11953 * 262069

def qs1 : List Nat := [13, 23, 2713, 11953, 262069, rr, LB]
def qs2 : List Nat := [13, 23]

theorem qs1_prime : ∀ q ∈ qs1, IsPrime q :=
  all_cons pr_13 (all_cons pr_23 (all_cons pr_2713 (all_cons pr_11953 (all_cons pr_262069
    (all_cons bls12_r_prime (all_cons bls12_h2_prime all_nil))))))

theorem qs2_prime : ∀ q ∈ qs2, IsPrime q := all_cons pr_13 (all_cons pr_23 all_nil)

theorem mkP_ne {x y : F2 Fp} (h : OnC (0 : F2 Fp) bT (.P x y)) : (mkP F2fld bT x y h : G) ≠ 0 := by
  intro e; cases congrArg Subtype.val e

/-! ## The order of P1 -/

theorem hU : (LB * rr) • gP1 = gU :=
  nsmulJ_pt F2fld bT ellT P1_on U_on 703 _ (by decide +kernel) (by decide +kernel)
theorem hV : sB • gP1 = gV :=
  nsmulJ_pt F2fld bT ellT P1_on V_on 52 _ (by decide +kernel) (by decide +kernel)
theorem hsU : sB • gU = 0 :=
  nsmulJ_O F2fld bT ellT U_on 52 _ (by decide +kernel) (by decide +kernel)
theorem hA13 : (sB / 13) • gU = gA13 :=
  nsmulJ_pt F2fld bT ellT U_on A13_on 48 _ (by decide +kernel) (by decide +kernel)
theorem hA23 : (sB / 23) • gU = gA23 :=
  nsmulJ_pt F2fld bT ellT U_on A23_on 48 _ (by decide +kernel) (by decide +kernel)
theorem h2713 : (sB / 2713) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 48 _ (by decide +kernel) (by decide +kernel)
theorem h11953 : (sB / 11953) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 48 _ (by decide +kernel) (by decide +kernel)
theorem h262069 : (sB / 262069) • gU ≠ 0 :=
  nsmulJ_ne F2fld bT ellT U_on 48 _ (by decide +kernel) (by decide +kernel)
theorem hLV : LB • gV ≠ 0 :=
  nsmulJ_ne F2fld bT ellT V_on 448 _ (by decide +kernel) (by decide +kernel)
theorem hrV : rr • gV ≠ 0 :=
  nsmulJ_ne F2fld bT ellT V_on 255 _ (by decide +kernel) (by decide +kernel)

theorem hn13 : (Prime.prod qs1 / 13) • gP1 = gA13 := by
  rw [show Prime.prod qs1 / 13 = sB / 13 * (LB * rr) by decide +kernel, mul_nsmul, hU, hA13]
theorem hn23 : (Prime.prod qs1 / 23) • gP1 = gA23 := by
  rw [show Prime.prod qs1 / 23 = sB / 23 * (LB * rr) by decide +kernel, mul_nsmul, hU, hA23]

theorem order1 : Order gP1 (Prime.prod qs1) := by
  apply order_of_cert gP1 qs1 qs1_prime
  · rw [show Prime.prod qs1 = sB * (LB * rr) by decide +kernel, mul_nsmul, hU, hsU]
  · intro q hq
    simp only [qs1, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hn13]; exact mkP_ne _
    · rw [hn23]; exact mkP_ne _
    · rw [show Prime.prod qs1 / 2713 = sB / 2713 * (LB * rr) by decide +kernel, mul_nsmul, hU]; exact h2713
    · rw [show Prime.prod qs1 / 11953 = sB / 11953 * (LB * rr) by decide +kernel, mul_nsmul, hU]; exact h11953
    · rw [show Prime.prod qs1 / 262069 = sB / 262069 * (LB * rr) by decide +kernel, mul_nsmul, hU]; exact h262069
    · rw [show Prime.prod qs1 / rr = LB * sB by decide +kernel, mul_nsmul, hV]; exact hLV
    · rw [show Prime.prod qs1 / LB = rr * sB by decide +kernel, mul_nsmul, hV]; exact hrV

/-! ## P2 and independence -/

theorem hB13 : 23 • gP2 = gB13 :=
  nsmulJ_pt F2fld bT ellT P2_on B13_on 5 _ (by decide +kernel) (by decide +kernel)
theorem hB23 : 13 • gP2 = gB23 :=
  nsmulJ_pt F2fld bT ellT P2_on B23_on 4 _ (by decide +kernel) (by decide +kernel)
theorem h299 : 299 • gP2 = 0 :=
  nsmulJ_O F2fld bT ellT P2_on 9 _ (by decide +kernel) (by decide +kernel)

theorem order2 : Order gP2 (Prime.prod qs2) := by
  apply order_of_cert gP2 qs2 qs2_prime
  · exact h299
  · intro q hq
    simp only [qs2, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · show 23 • gP2 ≠ 0; rw [hB13]; exact mkP_ne _
    · show 13 • gP2 ≠ 0; rw [hB23]; exact mkP_ne _

theorem c13 : ∀ k, k < 13 → JNot (smulJ A13x A13y 4 k) B13x B13y := by decide +kernel
theorem c23 : ∀ k, k < 23 → JNot (smulJ A23x A23y 5 k) B23x B23y := by decide +kernel

theorem indep_cert : ∀ l ∈ qs2, ∀ k, k < l →
    (Prime.prod qs2 / l) • gP2 ≠ (k * (Prime.prod qs1 / l)) • gP1 := by
  intro l hl k hk
  simp only [qs2, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [mul_nsmul, hn13]
    show 23 • gP2 ≠ _
    rw [hB13]
    exact fun e => nsmulJ_not F2fld bT ellT A13_on B13_on 4 k (by omega) (c13 k hk) e.symm
  · rw [mul_nsmul, hn23]
    show 13 • gP2 ≠ _
    rw [hB23]
    exact fun e => nsmulJ_not F2fld bT ellT A23_on B23_on 5 k (by omega) (c23 k hk) e.symm

/-- Every point of E2 is i P1 + j P2. -/
theorem span (R : G) : Mult2 gP1 gP2 R :=
  gen2 (codeE F2fld bT enc2 (blsP * blsP)) (2 * (blsP * blsP) + 1)
    (codeE_inj F2fld bT enc2 _ enc2_lt enc2_inj) (codeE_lt F2fld bT enc2 _ enc2_lt)
    qs2_prime (by decide +kernel) order1 order2
    (by
      intro l hl
      simp only [qs2, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel)
    indep_cert (by decide +kernel) R

/-! ## The order -/

theorem n1_dvd : Prime.prod qs1 ∣ nE2 := ⟨299, by decide +kernel⟩
theorem n2_dvd : Prime.prod qs2 ∣ nE2 := ⟨Prime.prod qs1, by decide +kernel⟩

theorem nsmul_comm' (m n : Nat) (P : G) : m • (n • P) = n • (m • P) := by
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]

/-- n = h2 r kills every point of E2: `OrderE2`, proved. -/
theorem orderE2 : OrderE2 := by
  intro R
  obtain ⟨i, j, rfl⟩ := span R
  show nE2 • (i • gP1 + j • gP2) = 0
  rw [nsmul_add, nsmul_comm', nsmul_comm' nE2 j, nsmul_dvd order1.kill n1_dvd,
    nsmul_dvd order2.kill n2_dvd, nsmul_zero, nsmul_zero, add_zero]

/-! ## The Frobenius relation -/

/-- psi^2 R + (|x| - 1) psi R + p R. -/
def fr (R : G) : G := (blsP : Int) • R + (((X0 : Int) - 1) • psiE R + psiE (psiE R))

theorem swap4 (a b c d e f : G) : a + b + ((c + d) + (e + f)) = (a + (c + e)) + (b + (d + f)) := by
  rw [add_assoc a b, add_assoc a (c + e)]
  congr 1
  rw [add_assoc c d, add_left_comm d e, ← add_assoc c e, add_left_comm]

theorem fr_add (a b : G) : fr (a + b) = fr a + fr b := by
  unfold fr
  rw [psiE_add, psiE_add, zsmul_add, zsmul_add, swap4]

theorem fr_zero : fr 0 = 0 := by
  unfold fr; rw [psiE_zero, psiE_zero, zsmul_zero, zsmul_zero, add_zero, add_zero]

theorem fr_nsmul (a : G) : ∀ n : Nat, fr (n • a) = n • fr a
  | 0 => by rw [zero_nsmul, zero_nsmul, fr_zero]
  | n + 1 => by rw [add_one_nsmul, add_one_nsmul, fr_add, fr_nsmul a n]

theorem x1_cast : ((X0 : Int) - 1) = ((X0 - 1 : Nat) : Int) := by decide +kernel

theorem hAP1 : blsP • gP1 = gAP1 :=
  nsmulJ_pt F2fld bT ellT P1_on AP1_on 381 _ (by decide +kernel) (by decide +kernel)
theorem hBP1 : (X0 - 1) • psiE gP1 = gBP1 :=
  nsmulJ_pt F2fld bT ellT (psiE gP1).2 BP1_on 64 _ (by decide +kernel) (by decide +kernel)
theorem hDP1 : gBP1 + psiE (psiE gP1) = -gAP1 :=
  addJ_pt F2fld bT BP1_on (psiE (psiE gP1)).2 (-gAP1).2 (by decide +kernel)

theorem fr_P1 : fr gP1 = 0 := by
  unfold fr
  rw [x1_cast]
  show blsP • gP1 + ((X0 - 1) • psiE gP1 + psiE (psiE gP1)) = 0
  rw [hAP1, hBP1, hDP1, add_neg_cancel]

theorem hAP2 : (blsP % Prime.prod qs2) • gP2 = gAP2 :=
  nsmulJ_pt F2fld bT ellT P2_on AP2_on 9 _ (by decide +kernel) (by decide +kernel)
theorem hBP2 : ((X0 - 1) % Prime.prod qs2) • psiE gP2 = gBP2 :=
  nsmulJ_pt F2fld bT ellT (psiE gP2).2 BP2_on 9 _ (by decide +kernel) (by decide +kernel)
theorem hDP2 : gBP2 + psiE (psiE gP2) = -gAP2 :=
  addJ_pt F2fld bT BP2_on (psiE (psiE gP2)).2 (-gAP2).2 (by decide +kernel)

theorem fr_P2 : fr gP2 = 0 := by
  unfold fr
  rw [x1_cast]
  show blsP • gP2 + ((X0 - 1) • psiE gP2 + psiE (psiE gP2)) = 0
  have k2 : Prime.prod qs2 • psiE gP2 = 0 := by rw [← psiE_nsmul, order2.kill, psiE_zero]
  rw [nsmul_mod order2.kill blsP, nsmul_mod k2 (X0 - 1), hAP2, hBP2, hDP2, add_neg_cancel]

/-- psi^2 + (|x| - 1) psi + p = 0 on E2: `PsiFrob`, proved. -/
theorem psiFrob : PsiFrob := by
  intro R
  obtain ⟨i, j, rfl⟩ := span R
  show fr _ = 0
  rw [fr_add, fr_nsmul, fr_nsmul, fr_P1, fr_P2, nsmul_zero, nsmul_zero, add_zero]

/-! ## The cofactor clearing, unconditional -/

/-- `map_g2`'s tail is [h_eff] Q, h_eff of RFC 9380 8.8.2. -/
theorem clearG2_heff (q : G) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (ofE q) = ofE (hEff • q) :=
  clearG2_heff_of psiFrob orderE2 q

/-- On an affine point of the twist: [h_eff] q (`heffPt`). -/
theorem clearG2_heff_pt (q : G2 Fp) (hq : BlsTwist.OnTwist q) :
    BlsMapDriver.clearG2 g2Add g2Neg g2XmulAny psiOpt (some q) = heffPt q :=
  clearG2_heff_pt_of psiFrob orderE2 q hq

/-- `map_g2(u)` is [h_eff] of the isogeny's point (RFC 9380's
clear_cofactor of iso_map(SWU(u))). -/
theorem mapG2_some (u : F2 Fp) (q : G2 Fp) (h : BlsMapDriver.mapIso2 u = some q) : mapG2 u = heffPt q :=
  mapG2_some_of psiFrob orderE2 u q h

end

end Hyperdrive.PrecompileProof.BlsG2
