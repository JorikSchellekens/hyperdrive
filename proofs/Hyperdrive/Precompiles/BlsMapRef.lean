import Hyperdrive.Precompiles.CircuitRef
import Hyperdrive.Precompiles.Circuits.Bls

/-!
# The bls12-381 map-to-curve and endomorphism circuits are the generator's compositions

As BlsRef.lean, for the circuits behind MAP_FP_TO_G1 (0x10),
MAP_FP2_TO_G2 (0x11) and the subgroup checks of `runtime/rt/bls.cairo`
(`swu_circuits`, `fp_sqrt`, `psi_c`, `g1_endo`, `g2_endo`, `g2_psis`, ...
in `scripts/bls/gen.py`): each circuit is definitionally the composition
below (`kernel_rfl`), and `*_ok` names the arguments of its inverse gates.

The compositions are stated with the constants of RFC 9380 (hashing to
elliptic curves) rather than the generator's: the isogeny coefficients
`g1xn` .. `g2yd` are k_(i,j) of appendices E.2 and E.3, copied from the
RFC text, lowest degree first; the generator evaluates the same
polynomials by Horner's rule from the top coefficient (`ev`, with the
monic denominators' leading 1 appended, and the G2 x denominator padded
with a leading 0 as py_ecc stores it). That the circuits' constants are
the RFC's is part of what `kernel_rfl` checks. A', B', Z are those of
RFC 9380 section 8.8 (Z = 11 for G1, Z = -(2 + I) for G2).

`fp_sqrt` is the square-and-multiply chain over the bits of (p + 1)/4
after the leading one (`sqrtBits`, `sqrtChain`); BlsMap.lean proves the
chain's exponent is (p + 1)/4.
-/

namespace Hyperdrive.PrecompileProof.BlsMapRef

open Hyperdrive.PrecompileProof
open Circuit Ref Circuits.Bls

noncomputable section

set_option maxRecDepth 1000000

/-! ## Horner evaluation, as the generator's `ev` -/

/-- acc, then acc x + k for each k (highest degree first). -/
def horner {n : Nat} [NeZero n] (acc : Fin n) : List Nat → Fin n → Fin n
  | [], _ => acc
  | k :: ks, x => horner (acc * x + cst k) ks x

/-- `ev(F, ks, x)` for ks lowest degree first. -/
def ev {n : Nat} [NeZero n] (ks : List Nat) (x : Fin n) : Fin n :=
  match ks.reverse with
  | [] => cst 0
  | t :: r => horner (cst t) r x

def horner2 {n : Nat} [NeZero n] (acc : F2 (Fin n)) : List (Nat × Nat) → F2 (Fin n) → F2 (Fin n)
  | [], _ => acc
  | k :: ks, x => horner2 (add (mul acc x) (cst2 k)) ks x

def ev2 {n : Nat} [NeZero n] (ks : List (Nat × Nat)) (x : F2 (Fin n)) : F2 (Fin n) :=
  match ks.reverse with
  | [] => cst2 (0, 0)
  | t :: r => horner2 (cst2 t) r x

/-! ## RFC 9380 constants -/

/-- A' of E' for G1 (RFC 9380 section 8.8.1). -/
def A1 : Nat := 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
/-- B' of E' for G1. -/
def B1 : Nat := 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
/-- Z for G1. -/
def Z1 : Nat := 11
/-- A' = 240 I for G2 (RFC 9380 section 8.8.2). -/
def A2 : Nat × Nat := (0, 240)
/-- B' = 1012 (1 + I). -/
def B2 : Nat × Nat := (1012, 1012)
/-- Z = -(2 + I), as residues (p - 2, p - 1). -/
def Z2 : Nat × Nat := (blsP - 2, blsP - 1)

/-- k_(1,0), k_(1,1), ... (RFC 9380 E.2). -/
def g1xn : List Nat :=
  [0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
   0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
   0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
   0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861,
   0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9,
   0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
   0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
   0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
   0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
   0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
   0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7b,
   0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]

/-- k_(2,0), k_(2,1), ... (RFC 9380 E.2). -/
def g1xd : List Nat :=
  [0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c,
   0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff,
   0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19,
   0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8,
   0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e,
   0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5,
   0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3a,
   0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e,
   0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641,
   0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0a]

/-- k_(3,0), k_(3,1), ... (RFC 9380 E.2). -/
def g1yn : List Nat :=
  [0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
   0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
   0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
   0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
   0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
   0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
   0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
   0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
   0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
   0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
   0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
   0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
   0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
   0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
   0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
   0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604]

/-- k_(4,0), k_(4,1), ... (RFC 9380 E.2). -/
def g1yd : List Nat :=
  [0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1,
   0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03d,
   0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2,
   0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416,
   0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d,
   0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac,
   0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c,
   0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9,
   0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a,
   0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55,
   0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8,
   0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092,
   0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc,
   0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7,
   0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8f]

/-- k_(1,0), k_(1,1), ... (RFC 9380 E.3). -/
def g2xn : List (Nat × Nat) :=
  [(0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6, 0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6),
   (0x0, 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a),
   (0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e, 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d),
   (0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1, 0x0)]

/-- k_(2,0), k_(2,1), ... (RFC 9380 E.3). -/
def g2xd : List (Nat × Nat) :=
  [(0x0, 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63),
   (0xc, 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f)]

/-- k_(3,0), k_(3,1), ... (RFC 9380 E.3). -/
def g2yn : List (Nat × Nat) :=
  [(0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706, 0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706),
   (0x0, 0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be),
   (0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c, 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f),
   (0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10, 0x0)]

/-- k_(4,0), k_(4,1), ... (RFC 9380 E.3). -/
def g2yd : List (Nat × Nat) :=
  [(0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb, 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb),
   (0x0, 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3),
   (0x12, 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99)]

def sqrtBits : List Bool :=
  [true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true,
   false, false, false, true, true, true, true, false, true, false, true, false, false, false, true, true,
   true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false,
   false, true, true, false, true, false, false, true, true, false, true, false, false, true, false, false,
   true, false, true, true, false, false, false, true, true, false, true, true, true, false, true, false,
   false, true, true, true, true, false, true, true, false, true, true, false, false, true, false, false,
   false, false, true, true, false, true, false, false, true, false, true, true, true, false, true, false,
   true, true, false, false, true, true, false, true, false, true, true, true, false, true, true, false,
   false, true, false, false, false, true, true, true, false, true, true, true, false, true, false, false,
   true, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true,
   false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, true,
   false, false, true, false, true, false, true, true, true, true, true, true, false, true, true, false,
   false, true, true, true, false, false, true, true, false, false, false, false, true, true, false, true,
   false, false, true, false, true, false, true, false, false, false, false, false, true, true, true, true,
   false, true, true, false, true, false, true, true, false, false, false, false, true, true, true, true,
   false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, true,
   true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true,
   false, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
   true, false, false, true, true, true, true, true, true, true, true, false, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false,
   true, false, true, false, true, false, true, false, true, true]

/-- The constants of psi (RFC 9380 G.3): c1 = 1/(1 + I)^((p - 1)/3),
c2 = 1/(1 + I)^((p - 1)/2) (checked in BlsMap.lean). -/
def psiX : Nat × Nat :=
  (0x0, 0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaad)
def psiY : Nat × Nat :=
  (0x135203e60180a68ee2e9c448d77a2cd91c3dedd930b1cf60ef396489f61eb45e304466cf3e67fa0af1ee7b04121bdea2,
   0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09)
/-- BETA of phi(x, y) = (BETA x, y) on G1 (a cube root of unity). -/
def beta : Nat :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe
/-- 1/2 mod p (2^(p - 2)). -/
def half : Nat :=
  0xd0088f51cbff34d258dd3db21a5d66bb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd556

/-! ## The compositions -/

/-- g(x) = x^3 + A x + B as `(x x + A) x + B`. -/
def gx (a b x : Fp) : Fp := (x * x + a) * x + b
def gx2 (a b x : F2 Fp) : F2 Fp := add (mul (add (mul x x) a) x) b

/-- `swu_circuits.den`: Z^2 u^4 + Z u^2 as (Z u^2)^2 + Z u^2. -/
def swuDen1 (u : Fp) : Fp := let zu2 := cst Z1 * (u * u); zu2 * zu2 + zu2
/-- `x1`: (-B/A)(1 + 1/d). -/
def swuX1_1 (d : Fp) : Fp := fneg (cst B1 * inv (cst A1)) * (cst 1 + inv d)
/-- `gs`: (g(x1), x2 = Z u^2 x1, g(x2)). -/
def swuG1 (x1 u : Fp) : Fp × Fp × Fp :=
  let x2 := cst Z1 * (u * u) * x1
  (gx (cst A1) (cst B1) x1, x2, gx (cst A1) (cst B1) x2)
def iso1Den (x : Fp) : Fp × Fp := (ev (g1xd ++ [1]) x, ev (g1yd ++ [1]) x)
/-- `iso_map`: (x_num/x_den, y y_num/y_den). -/
def iso1Map (p : G1 Fp) : G1 Fp :=
  ⟨ev g1xn p.x * inv (ev (g1xd ++ [1]) p.x), p.y * (ev g1yn p.x * inv (ev (g1yd ++ [1]) p.x))⟩

def swuDen2 (u : F2 Fp) : F2 Fp := let zu2 := mul (cst2 Z2) (mul u u); add (mul zu2 zu2) zu2
def swuX1_2 (d : F2 Fp) : F2 Fp := mul (neg (mul (cst2 B2) (inv2 (cst2 A2)))) (add (cst2 (1, 0)) (inv2 d))
def swuG2 (x1 u : F2 Fp) : F2 Fp × F2 Fp × F2 Fp :=
  let x2 := mul (mul (cst2 Z2) (mul u u)) x1
  (gx2 (cst2 A2) (cst2 B2) x1, x2, gx2 (cst2 A2) (cst2 B2) x2)
/-- py_ecc's x denominator for G2 has a leading 0 coefficient. -/
def iso2Den (x : F2 Fp) : F2 Fp × F2 Fp := (ev2 (g2xd ++ [(1, 0), (0, 0)]) x, ev2 (g2yd ++ [(1, 0)]) x)
def iso2Map (p : G2 Fp) : G2 Fp :=
  ⟨mul (ev2 g2xn p.x) (inv2 (ev2 (g2xd ++ [(1, 0), (0, 0)]) p.x)),
   mul p.y (mul (ev2 g2yn p.x) (inv2 (ev2 (g2yd ++ [(1, 0)]) p.x)))⟩

/-- One square-and-multiply step. -/
def sqStep (v r : Fp) (b : Bool) : Fp := bif b then r * r * v else r * r
/-- `fp_sqrt`'s chain from r = v over the bits after the leading one. -/
def sqrtChain (v : Fp) : Fp := sqrtBits.foldl (sqStep v) v

/-- psi(x, y) = (conj(x) c1, conj(y) c2). -/
def psiR (q : G2 Fp) : G2 Fp := ⟨mul (conj q.x) (cst2 psiX), mul (conj q.y) (cst2 psiY)⟩
def negY (q : G2 Fp) : G2 Fp := ⟨q.x, neg q.y⟩

/-! ## The circuits -/

theorem g1_endo_ref (p t : G1 Fp) : (g1_endo p t).out = (cst beta * p.x - t.x, p.y + t.y) := by kernel_rfl
theorem g2_endo_ref (q t : G2 Fp) :
    (g2_endo q t).out = (sub (psiR q).x t.x, add (psiR q).y t.y) := by kernel_rfl
theorem g2_psis_ref (q : G2 Fp) :
    (g2_psis q).out = (negY (psiR q), psiR (psiR q), negY (psiR (psiR (psiR q)))) := by kernel_rfl
theorem psi_ref (q : G2 Fp) : (psi q).out = psiR q := by kernel_rfl
theorem g1_rhs_ref (x : Fp) : (g1_rhs x).out = x * x * x + cst 4 := by kernel_rfl
theorem fp_neg_ref (v : Fp) : (fp_neg v).out = fneg v := by kernel_rfl
theorem f2_neg_ref (v : F2 Fp) : (f2_neg v).out = Ref.neg v := by kernel_rfl
theorem swu1_den_ref (u : Fp) : (swu1_den u).out = swuDen1 u := by kernel_rfl
theorem swu1_x1_ref (d : Fp) : (swu1_x1 d).out = swuX1_1 d := by kernel_rfl
theorem swu1_g_ref (x1 u : Fp) : (swu1_g x1 u).out = swuG1 x1 u := by kernel_rfl
theorem iso1_den_ref (x : Fp) : (iso1_den x).out = iso1Den x := by kernel_rfl
theorem iso1_ref (p : G1 Fp) : (iso1 p).out = iso1Map p := by kernel_rfl
theorem swu2_den_ref (u : F2 Fp) : (swu2_den u).out = swuDen2 u := by kernel_rfl
theorem swu2_x1_ref (d : F2 Fp) : (swu2_x1 d).out = swuX1_2 d := by kernel_rfl
theorem swu2_g_ref (x1 u : F2 Fp) : (swu2_g x1 u).out = swuG2 x1 u := by kernel_rfl
theorem iso2_den_ref (x : F2 Fp) : (iso2_den x).out = iso2Den x := by kernel_rfl
theorem iso2_ref (p : G2 Fp) : (iso2 p).out = iso2Map p := by kernel_rfl
theorem fp_sqrt_ref (v : Fp) : (fp_sqrt v).out = (sqrtChain v, sqrtChain v * sqrtChain v - v) := by kernel_rfl
theorem f2_norm_ref (v : F2 Fp) : (f2_norm v).out = norm2 v := by kernel_rfl
theorem half_sum_ref (a s : Fp) : (half_sum a s).out = (a + s) * cst half := by kernel_rfl
theorem f2_im_ref (b x0 : Fp) : (f2_im b x0).out = b * inv (x0 + x0) := by kernel_rfl

/-! ## The inverse gates' arguments (`ok`) -/

theorem swu1_x1_ok (d : Fp) : (swu1_x1 d).ok = (cst A1 ≠ (0 : Fp) ∧ d ≠ 0) := by kernel_rfl
theorem iso1_ok (p : G1 Fp) : (iso1 p).ok = ((iso1Den p.x).1 ≠ 0 ∧ (iso1Den p.x).2 ≠ 0) := by kernel_rfl
theorem swu2_x1_ok (d : F2 Fp) : (swu2_x1 d).ok = (norm2 (cst2 A2 : F2 Fp) ≠ 0 ∧ norm2 d ≠ 0) := by kernel_rfl
theorem iso2_ok (p : G2 Fp) :
    (iso2 p).ok = (norm2 (iso2Den p.x).1 ≠ 0 ∧ norm2 (iso2Den p.x).2 ≠ 0) := by kernel_rfl
theorem f2_im_ok (b x0 : Fp) : (f2_im b x0).ok = (x0 + x0 ≠ 0) := by kernel_rfl
/-- The other circuits have no inverse gate: they always succeed. -/
theorem swu1_den_ok (u : Fp) : (swu1_den u).ok = True := by kernel_rfl
theorem swu1_g_ok (x1 u : Fp) : (swu1_g x1 u).ok = True := by kernel_rfl
theorem iso1_den_ok (x : Fp) : (iso1_den x).ok = True := by kernel_rfl
theorem swu2_den_ok (u : F2 Fp) : (swu2_den u).ok = True := by kernel_rfl
theorem swu2_g_ok (x1 u : F2 Fp) : (swu2_g x1 u).ok = True := by kernel_rfl
theorem iso2_den_ok (x : F2 Fp) : (iso2_den x).ok = True := by kernel_rfl
theorem fp_sqrt_ok (v : Fp) : (fp_sqrt v).ok = True := by kernel_rfl
theorem psi_ok (q : G2 Fp) : (psi q).ok = True := by kernel_rfl

end

end Hyperdrive.PrecompileProof.BlsMapRef
