import Hyperdrive.Precompiles.EcScalar
import Hyperdrive.Precompiles.EcdsaCurve

/-!
# The ecdsa Straus loop computes u1 G + u2 Q

`k1_mul2` / `r1_mul2` (rt/precompile.cairo, behind ecrecover and
P256VERIFY), transcribed here 1:1 (`run`): the table qt = [Q, 2Q, ..., 15Q]
(one `dbl`, 13 `add`), the constant table gt = [G, ..., 15G] (`k1Gt`,
`r1Gt`, limbs as in the Cairo source), then 64 windows over the base-16
digits of u1 and u2 (Guards' `nibbles`), each four doublings and the
additions of gt[a - 1] and qt[b - 1] its digits select.

- `run_eq`: when every circuit succeeds (no `?` returns None), the result
  is Some p with p = u1 G + u2 Q in the affine group law (EcGroup.lean),
  or None when u1 = u2 = 0, on any nonsingular curve (`EcGroup.Ell`;
  associativity: EcAssoc.lean). On None from a failed circuit the Cairo falls
  back to the syscalls (not covered here).
- `k1_gt_eq`, `r1_gt_eq`: gt[j - 1] = j G, with G the SEC 2 generator
  (`k1_G`, `r1_G`), checked by the kernel from slopes (a certificate per
  entry: the chord or tangent relation, then the coordinates). The
  tables match the Cairo source: `cargo test -p hd-cairo --test
  ecdsa_gtable`.
- `k1_mul2_eq`, `r1_mul2_eq`: the two curves' instances.
-/

namespace Hyperdrive.PrecompileProof.EcStraus

open Hyperdrive.PrecompileProof
open Circuit Circuits.Ecdsa Lean.Grind

set_option linter.unusedSectionVars false

/-! ## Table certificates (computable, any ring) -/

section
variable {α : Type} [CommRing α] [DecidableEq α]

abbrev toP (t : G1 α) : EcGroup.Pt α := .P t.x t.y

/-- q = p + g by the chord with slope l. -/
def chordOk (g p q : G1 α) (l : α) : Bool :=
  decide (¬ p.x = g.x) && decide (l * (g.x - p.x) = g.y - p.y) &&
    decide (q.x = EcGroup.tx l p.x g.x) && decide (q.y = EcGroup.ty l p.x p.y g.x)

/-- q = g + g by the tangent with slope l. -/
def tanOk (a : α) (g q : G1 α) (l : α) : Bool :=
  decide (¬ g.y + g.y = 0) && decide (l * (g.y + g.y) = 3 * (g.x * g.x) + a) &&
    decide (q.x = EcGroup.tx l g.x g.x) && decide (q.y = EcGroup.ty l g.x g.y g.x)

/-- Each entry is the previous one plus g. -/
def chainOk (g : G1 α) : G1 α → List (G1 α) → List α → Bool
  | _, [], _ => true
  | p, q :: qs, l :: ls => chordOk g p q l && chainOk g q qs ls
  | _, _ :: _, [] => false

/-- The table [g, 2g, ...] with its slopes. -/
def tabOk (a : α) : List (G1 α) → List α → Bool
  | g :: q :: qs, l :: ls => tanOk a g q l && chainOk g q qs ls
  | _, _ => false

theorem chordOk_spec (F : EcGroup.Fld α) (a : α) (g p q : G1 α) (l : α) (h : chordOk g p q l = true) :
    EcGroup.add F a (toP p) (toP g) = toP q := by
  simp only [chordOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [EcGroup.add_chord_of F a h1 h2, toP, h3, h4]

theorem tanOk_spec (F : EcGroup.Fld α) (a : α) (g q : G1 α) (l : α) (h : tanOk a g q l = true) :
    EcGroup.add F a (toP g) (toP g) = toP q := by
  simp only [tanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [EcGroup.add_dbl_of F a h1 h2, toP, h3, h4]

theorem chainOk_spec (F : EcGroup.Fld α) (a : α) (g : G1 α) :
    ∀ (p : G1 α) (qs : List (G1 α)) (ls : List α) (m : Nat), chainOk g p qs ls = true →
    toP p = EcGroup.smul F a (toP g) m →
    ∀ i, i < qs.length → toP (qs.getD i g) = EcGroup.smul F a (toP g) (m + i + 1)
  | _, [], _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | p, q :: qs, l :: ls, m, h, hp, i, hi => by
    simp only [chainOk, Bool.and_eq_true] at h
    have hq : toP q = EcGroup.smul F a (toP g) (m + 1) := by
      rw [← chordOk_spec F a g p q l h.1, hp]; rfl
    cases i with
    | zero => simpa using hq
    | succ i =>
      have := chainOk_spec F a g q qs ls (m + 1) h.2 hq i (by simp at hi; omega)
      simp only [List.getD_cons_succ]
      rw [this]; congr 1; omega
  | _, _ :: _, [], _, h, _, _, _ => by simp [chainOk] at h

/-- A certified table holds j g at index j - 1. -/
theorem tabOk_spec (F : EcGroup.Fld α) (a : α) (gt : List (G1 α)) (ls : List α) (h : tabOk a gt ls = true) :
    ∀ g, gt.head? = some g → ∀ j, j < gt.length → toP (gt.getD j g) = EcGroup.smul F a (toP g) (j + 1) := by
  match gt, ls, h with
  | g :: q :: qs, l :: ls, h =>
    intro g' hg j hj
    simp only [List.head?_cons, Option.some.injEq] at hg
    subst hg
    simp only [tabOk, Bool.and_eq_true] at h
    have hq : toP q = EcGroup.smul F a (toP g) 2 := by
      rw [← tanOk_spec F a g q l h.1]; simp [EcGroup.smul]
    cases j with
    | zero => simp [EcGroup.smul]
    | succ j =>
      simp only [List.getD_cons_succ]
      cases j with
      | zero => simpa using hq
      | succ j =>
        simp only [List.getD_cons_succ]
        have := chainOk_spec F a g q qs ls 2 h.2 hq j (by simp at hj; omega)
        rw [this]; congr 1; omega

end

/-! ## The tables of the Cairo source -/

/-- `k1_gtable()`, limbs as in the Cairo source. -/
def k1Gt : List (Pt (Fin k1P)) := [
  ⟨cst (u384N 0x2dce28d959f2815b16f81798 0x55a06295ce870b07029bfcdb 0x79be667ef9dcbbac 0x0), cst (u384N 0xa68554199c47d08ffb10d4b8 0x5da4fbfc0e1108a8fd17b448 0x483ada7726a3c465 0x0)⟩,
  ⟨cst (u384N 0x8cef3ca7abac09b95c709ee5 0x3045406e95c07cd85c778e4b 0xc6047f9441ed7d6d 0x0), cst (u384N 0x3266d0e1236431a950cfe52a 0xa3c58419466ceaeef7f63265 0x1ae168fea63dc339 0x0)⟩,
  ⟨cst (u384N 0x836f99b08601f113bce036f9 0x49344f85f89d5229b531c845 0xf9308a019258c310 0x0), cst (u384N 0x34c2231b6cb9fd7584b8e672 0xfe337e62a37f3566500a999 0x388f7b0f632de814 0x0)⟩,
  ⟨cst (u384N 0xee0758474fa94abe8c4cd13 0x581e4904930b1404cc6c1390 0xe493dbf1c10d80f3 0x0), cst (u384N 0xbfbdfe40cfe97bdc47739922 0x5642e2098ea51448d967ae33 0x51ed993ea0d455b7 0x0)⟩,
  ⟨cst (u384N 0xdc619ab7cba8d569b240efe4 0x55b4a7250a5c5128e88b84bd 0x2f8bde4d1a072093 0x0), cst (u384N 0xab0d6840dca87d3aa6ac62d6 0xd4dba9dda6c9c426f788271b 0xd8ac222636e5e3d6 0x0)⟩,
  ⟨cst (u384N 0x8568a18b2f057a1460297556 0x20453a14355235d382f6472f 0xfff97bd5755eeea4 0x0), cst (u384N 0x518fe4a03c870c36b075f297 0xf3be96017f45c560de80f0f6 0xae12777aacfbb620 0x0)⟩,
  ⟨cst (u384N 0x330e39ce92bddedcac4f9bc 0xa398f365f2ea7a0e3d419b7e 0x5cbdf0646e5db4ea 0x0), cst (u384N 0x13fde7b5a5082628087264da 0xa3178d6d861a54dba813d0b8 0x6aebca40ba255960 0x0)⟩,
  ⟨cst (u384N 0xe5af888a67784ef3e10a2a01 0xaff3843fb70f3c2f0a1bdd05 0x2f01e5e15cca351d 0x0), cst (u384N 0xba5b7617b5da2cb76cbde904 0x293d082a132d13b4c2e213d6 0x5c4da8a741539949 0x0)⟩,
  ⟨cst (u384N 0x4c57e714c35f110dfc27ccbe 0x9ad178a9f559abde0979697 0xacd484e2f0c7f653 0x0), cst (u384N 0x375f8e0f05cc262ac64f9c37 0x64380971763b61e9add888a4 0xcc338921b0a7d9fd 0x0)⟩,
  ⟨cst (u384N 0x1943c2b752a68e2a47e247c7 0x35477c7b1ae6ae5d3442d49b 0xa0434d9e47f3c862 0x0), cst (u384N 0xd877a1593cbee53b037368d7 0xa3b6c7e693a24c696f794c2e 0x893aba425419bc27 0x0)⟩,
  ⟨cst (u384N 0xe5c17891bbec17895da008cb 0x5ef4246b70c65aac5649980b 0x774ae7f858a9411e 0x0), cst (u384N 0xdff9d6a8301d74c9c953c61b 0x243dd56d7b7b365372db1e2 0xd984a032eb6b5e19 0x0)⟩,
  ⟨cst (u384N 0x9620095bc5b0f47070afe85a 0x15c38f004d734633687cf441 0xd01115d548e7561b 0x0), cst (u384N 0xd9a86d526b051b13f4062327 0xa8b64537e17bd81579238c5d 0xa9f34ffdc815e0d7 0x0)⟩,
  ⟨cst (u384N 0x610e58cddeeddf8f19405aa8 0xc7d1d205c3748651b075fbc6 0xf28773c2d975288b 0x0), cst (u384N 0x521fa91f29b5cb52db03ed81 0x758212eb65cdaf473a1a06da 0xab0902e8d880a89 0x0)⟩,
  ⟨cst (u384N 0x678949e6e49b241a60e823e4 0xfd64e67f07d38e3226aa7b63 0x499fdf9e895e719c 0x0), cst (u384N 0x7a3f95bcc65f40d403a13f5b 0x90f044e4a7b3d464464279c2 0xcac2f6c4b54e8551 0x0)⟩,
  ⟨cst (u384N 0x3c85f79e44adbcf8e27e080e 0x5a465ae3095ff41131e5946f 0xd7924d4f7d43ea96 0x0), cst (u384N 0xd896d3a5c504dc9ff6a26b58 0x83842ec228cc6defea40af2b 0x581e2872a86c72a6 0x0)⟩]
/-- The slopes: gt[1] is the tangent at G, gt[j] the chord of gt[j - 1] and G. -/
def k1Sl : List (Fin k1P) := [cst 0xcb35b28428101a303eb9d1235992ac63f58857c2f631ee6936d3aebbeddcd1b1, cst 0x342119815c0f816f31f431a9fe98a6c76d11425ecaeaecf2d0ef6def197c56b0, cst 0x1e76498623c9bf4359a24f6aa81177b87cc933e25f168b1a5e88351136f7a36, cst 0x82b5a391701db61f5678809054594a583cc8b36b2a608ad9d28e6dc6eb6b1b61, cst 0x2155db9cc88162f8dc8a479b4272b820464c20983f4318141ad1f165260d7144, cst 0xad2b3931a9891201744bcc89bbb32e3afd8deed03753e4e36ff188142c1ae831, cst 0x469a7a7db759d8e67ac326fa187092ddcc00ca7aef15f15a46bc7767ae250a2e, cst 0x507c91e1644f2fa97a18a2d25744361310455a8629b1d15c1a03c1dcd202f6b7, cst 0x9e6388d8990a1405388f26a6c8c1e959be7276638179b762caa76256d450d3a4, cst 0x80ccf598e70f59f4d79dd8250a2e60bfe47af2e2743c902a2b3b2654c8935a95, cst 0xa0a0fac7dc0d4d5749f7d064b92ff27e4b76390afad2faa565039f17ec60aac2, cst 0x843a0d0fe6a4b537f70d8aa6538c54c1e7dbf41c5538b8bae8e1fce0fa921a9c, cst 0xdce567ee86b02a0cc8ceee0a1ae8b81c50d8444eb98fcd9d40e74f69d7d28494, cst 0x25c5c9307759a75241f547426a6095a0bb85d8b106acfcd2732e68d811be1c9e]

/-- `r1_gtable()`, limbs as in the Cairo source. -/
def r1Gt : List (Pt (Fin r1P)) := [
  ⟨cst (u384N 0x2deb33a0f4a13945d898c296 0xf8bce6e563a440f277037d81 0x6b17d1f2e12c4247 0x0), cst (u384N 0x6b315ececbb6406837bf51f5 0x8ee7eb4a7c0f9e162bce3357 0x4fe342e2fe1a7f9b 0x0)⟩,
  ⟨cst (u384N 0x77f21b35a60b48fc47669978 0x8a52380304b51ac3c08969e2 0x7cf27b188d034f7e 0x0), cst (u384N 0x3ce982299e04b79d227873d1 0x293d9ac69f7430dbba7dade6 0x7775510db8ed040 0x0)⟩,
  ⟨cst (u384N 0xefada985fb41661bc6e7fd6c 0xc8f7ef951d4bf165e6c6b721 0x5ecbe4d1a6330a44 0x0), cst (u384N 0x384fb83d9a79b127a27d5032 0x374b06ce1a64a2ecd82ab036 0x8734640c4998ff7e 0x0)⟩,
  ⟨cst (u384N 0x785596ef509302446b030852 0xa02dde659ee62bd0031fe2db 0xe2534a3532d08fbb 0x0), cst (u384N 0xf30ee0055c42c23f184ed8c6 0x19dfee5fda862d764efc96c3 0xe0f1575a4c633cc7 0x0)⟩,
  ⟨cst (u384N 0x1f5be52421554a0dc3d033ed 0xd784c85608668fdfef8c82fd 0x51590b7a515140d2 0x0), cst (u384N 0xd4d80888d1d0bb44fda16da4 0x8ae1bf36bf8a79260d012f00 0xe0c17da8904a727d 0x0)⟩,
  ⟨cst (u384N 0xebb215b4c6b0aae93c2291a9 0x92d3242cb897dde3024c740d 0xb01a172a76a4602c 0x0), cst (u384N 0x1c7e16bdfd7c48538fc77fe2 0x6fec0e2dfba703791c00f770 0xe85c10743237dad5 0x0)⟩,
  ⟨cst (u384N 0xa80fef5b300628703187b2a3 0x25bb30667c01fb607ef9f8b8 0x8e533b6fa0bf7b46 0x0), cst (u384N 0xcb041b21c55e1a86c1f400b4 0x6d069f83a6f5900053c73633 0x73eb1dbde0331836 0x0)⟩,
  ⟨cst (u384N 0xfce97dbb4dd9dc1db6fb393 0x4042742d3ab54cadc1d23898 0x62d9779dbee9b053 0x0), cst (u384N 0xbbe76a78da540a6a0f09957e 0x4ff15d771167cee0a2ed51f6 0xad5accbd91e9d824 0x0)⟩,
  ⟨cst (u384N 0x2c6df8b3d79e8a4b90949ee0 0x878938d51d71f8729e0acb8c 0xea68d7b6fedf0b71 0x0), cst (u384N 0xa4de823fe85a224a4dd048fa 0x87014a964a8ea0c84d714fea 0x2a2744c972c9fce7 0x0)⟩,
  ⟨cst (u384N 0x1c48306e4c36069404c5723f 0x591214d1ea223fb545ca6c47 0xcef66d6b2a3a993e 0x0), cst (u384N 0xfe751eeeca34bbaa44af0773 0x6e123cdd9d3b4c10590ded29 0x878662a229aaae90 0x0)⟩,
  ⟨cst (u384N 0x255048bf433391d374bc21d1 0x638379db0c21cda16742ed0 0x3ed113b7883b4c59 0x0), cst (u384N 0x5e9889dae2f8eefce82a3740 0x24c843afa4f4c68a090d04da 0x9099209accc4c8a2 0x0)⟩,
  ⟨cst (u384N 0xb2f82c99d500c5ee8624e3c4 0x4626537320e5d55179983028 0x741dd5bda817d95e 0x0), cst (u384N 0x35ba5ca71995ff22cd4481d3 0x567383554887b1548eeb912c 0x770b46a9c385fdc 0x0)⟩,
  ⟨cst (u384N 0x65ead58a98e15d9d46072c01 0x61805df2d85ee2fc792e284b 0x177c837ae0ac495a 0x0), cst (u384N 0xa1fb4df39c43bbe2efc7bfd8 0xa24091adb40f4e7226ee14c3 0x63bb58cd4ebea558 0x0)⟩,
  ⟨cst (u384N 0x7a069c5e5709277324d2920b 0x7a76647f4336df3cf126acbe 0x54e77a001c3862b9 0x0), cst (u384N 0x735090081ba7c82f60d0b375 0x42121f8c05a2e7c37171ea77 0xf599f1bb29f43175 0x0)⟩,
  ⟨cst (u384N 0xde3a0ef163668c63e59b9d5f 0xadfb378999888265ae03af92 0xf0454dc6971abae7 0x0), cst (u384N 0x75b5fa3f47e59cde0d034f36 0x4e6594e51f9643e62a3b21ce 0xb5b93ee3592e2d1f 0x0)⟩]
/-- The slopes: gt[1] is the tangent at G, gt[j] the chord of gt[j - 1] and G. -/
def r1Sl : List (Fin r1P) := [cst 0xa249bcb3191802d3cb56fc75a8731f848e7b2caf080f3477a4e4d904a671af9d, cst 0x28cdb0fe6681d140c59fb73f85f16459ca4cee083742bada762de4ca226a8086, cst 0x3bc4a654a1f8113272ee87355dc20e2b5cba0f811375b122bf20ae097f5e9d4d, cst 0xca83eef4a3259faa07da557754da61a363987a301994848ac4a01dafc4c7feaa, cst 0x94cc8be3d72a0397f19f7653530314972541505977cc9641d5fa9ad01fb69626, cst 0x263ed41ea861f1ca204b14e1f0d011cd0e8fb627edadcd985f023d4d5778f04b, cst 0xbe8c35a23770aa3713f68650a21b0dc45a6c739758734a75b3d9bcdfa5141664, cst 0xdd5bb2a75f3563993f2b23d56f9e1b018fd973900f37fb0c15ac4bd2cbbfcaef, cst 0x11a14937a7d8bc60b33c676be1589a12fcbc9b12190025d14862211d4a62c069, cst 0xa785fbd3cc70f1f3092d81e3bc118790210794c42f5c16da3e8b84ab155d0823, cst 0x961f7da06ca0fe4e8efce22ac454ac90753ddbaf9e8998fa826b95511177518a, cst 0xfe98b2659f4148b1e09df6bd9f4ef35b59b3eb4fe065bc23b5a8c2026488bb04, cst 0xed3eb6038697b5ce12e065933e5edc2f93e34e88be9b539d49613d6fe2a5d242, cst 0x128b6f9e4c2d20dd1c835cc7f66be8db8ff9d9219a5ab381e3caba4bcdba1e28]


/-! ## u G + v Q -/

section
variable {α : Type} [CommRing α] [DecidableEq α]
variable (F : EcGroup.Fld α) (a b : α) (hE : EcGroup.Ell a b)
variable (G Q : EcGroup.Pt α) (hG : EcGroup.OnC a b G) (hQ : EcGroup.OnC a b Q)

/-- u G + v Q. -/
def lin (u v : Nat) : EcGroup.Pt α := EcGroup.add F a (EcGroup.smul F a G u) (EcGroup.smul F a Q v)

include hE hG hQ in
theorem lin_add (u v u' v' : Nat) :
    EcGroup.add F a (lin F a G Q u v) (lin F a G Q u' v') = lin F a G Q (u + u') (v + v') := by
  have oG := EcGroup.smul_on F a b G hG
  have oQ := EcGroup.smul_on F a b Q hQ
  have as := EcGroup.assoc F a b hE
  have on := EcGroup.add_on F a b
  unfold lin
  rw [EcGroup.smul_add F a b hE G hG, EcGroup.smul_add F a b hE Q hQ,
    as _ _ _ (oG u) (oQ v) (on _ _ (oG u') (oQ v')),
    ← as _ _ _ (oQ v) (oG u') (oQ v'),
    EcGroup.add_comm F a b _ _ (oQ v) (oG u'),
    as _ _ _ (oG u') (oQ v) (oQ v'),
    ← as _ _ _ (oG u) (oG u') (on _ _ (oQ v) (oQ v'))]

theorem lin_G (u : Nat) : lin F a G Q u 0 = EcGroup.smul F a G u := by
  simp [lin, EcGroup.smul]

theorem lin_Q (v : Nat) : lin F a G Q 0 v = EcGroup.smul F a Q v := by
  simp [lin, EcGroup.smul]

end

/-! ## The loop, over any prime field -/

noncomputable section

variable {n : Nat} [NeZero n]

/-- The five circuits of a curve: `dbl`, `add`, `dbl4`, `dbl4_add`, `dbl4_add2`. -/
structure Ckts (n : Nat) where
  dbl : G1 (Fin n) → Circ (G1 (Fin n))
  add : G1 (Fin n) → G1 (Fin n) → Circ (G1 (Fin n))
  dbl4 : G1 (Fin n) → Circ (G1 (Fin n))
  dbl4a : G1 (Fin n) → G1 (Fin n) → Circ (G1 (Fin n))
  dbl4a2 : G1 (Fin n) → G1 (Fin n) → G1 (Fin n) → Circ (G1 (Fin n))

/-- qt = [q, dbl(q)], then `qt.append(add(qt[j - 1], q)?)` for j = 2 .. m + 1. -/
def qtab (c : Ckts n) (q : G1 (Fin n)) : Nat → Circ (List (G1 (Fin n)))
  | 0 => ⟨(c.dbl q).ok, [q, (c.dbl q).out]⟩
  | m + 1 =>
    let t := qtab c q m
    let l := t.out.getD (m + 1) q
    ⟨t.ok ∧ (c.add l q).ok, t.out ++ [(c.add l q).out]⟩

/-- One window with digits (a, b) of u1 and u2. -/
def step (c : Ckts n) (gt qt : List (G1 (Fin n))) (z : G1 (Fin n)) (acc : Circ (Option (G1 (Fin n)))) (ab : Nat × Nat) :
    Circ (Option (G1 (Fin n))) :=
  let g := gt.getD (ab.1 - 1) z
  let q := qt.getD (ab.2 - 1) z
  match acc.out with
  | none =>
    if ab.1 = 0 ∧ ab.2 = 0 then ⟨acc.ok, none⟩
    else if ab.2 = 0 then ⟨acc.ok, some g⟩
    else if ab.1 = 0 then ⟨acc.ok, some q⟩
    else ⟨acc.ok ∧ (c.add g q).ok, some (c.add g q).out⟩
  | some t =>
    if ab.1 = 0 ∧ ab.2 = 0 then ⟨acc.ok ∧ (c.dbl4 t).ok, some (c.dbl4 t).out⟩
    else if ab.2 = 0 then ⟨acc.ok ∧ (c.dbl4a t g).ok, some (c.dbl4a t g).out⟩
    else if ab.1 = 0 then ⟨acc.ok ∧ (c.dbl4a t q).ok, some (c.dbl4a t q).out⟩
    else ⟨acc.ok ∧ (c.dbl4a2 t g q).ok, some (c.dbl4a2 t g q).out⟩

/-- `k1_mul2(u1, u2, q)` / `r1_mul2`: `ok` when no `?` returned None. -/
def run (c : Ckts n) (gt : List (G1 (Fin n))) (u1 u2 : Nat) (q : G1 (Fin n)) : Circ (Option (G1 (Fin n))) :=
  let qt := qtab c q 13
  (List.zip (Guards.Rt.nibbles u1) (Guards.Rt.nibbles u2)).foldl (step c gt qt.out q) ⟨qt.ok, none⟩

/-! ### The circuits as group operations -/

/-- What the proofs need of the circuits: `dbl` and `add` are the tangent
and the chord when they succeed, the others are their compositions. -/
structure Good (c : Ckts n) (F : EcGroup.Fld (Fin n)) (a : Fin n) : Prop where
  dbl : ∀ t, (c.dbl t).ok → EcGroup.add F a (toP t) (toP t) = toP (c.dbl t).out
  add : ∀ t p, (c.add t p).ok → EcGroup.add F a (toP t) (toP p) = toP (c.add t p).out
  dbl4 : ∀ t, c.dbl4 t = EcdsaCurve.dbl4 c.dbl t
  dbl4a : ∀ t p, c.dbl4a t p = EcdsaCurve.dbl4Then c.dbl t fun t => c.add t p
  dbl4a2 : ∀ t p q, c.dbl4a2 t p q = EcdsaCurve.dbl4Then c.dbl t fun t => EcdsaCurve.bind (c.add t p) fun t => c.add t q

section
variable (c : Ckts n) (F : EcGroup.Fld (Fin n)) (a b : Fin n) (hc : Good c F a)
  (hE : EcGroup.Ell a b)
  (G Q : EcGroup.Pt (Fin n)) (hG : EcGroup.OnC a b G) (hQ : EcGroup.OnC a b Q)

include hc hE hG hQ

theorem add_lin (t p : G1 (Fin n)) (u v u' v' : Nat) (ht : toP t = lin F a G Q u v) (hp : toP p = lin F a G Q u' v')
    (h : (c.add t p).ok) : toP (c.add t p).out = lin F a G Q (u + u') (v + v') := by
  rw [← hc.add t p h, ht, hp, lin_add F a b hE G Q hG hQ]

theorem dbl_lin (t : G1 (Fin n)) (u v u' v' : Nat) (ht : toP t = lin F a G Q u v) (e1 : u' = u + u) (e2 : v' = v + v)
    (h : (c.dbl t).ok) : toP (c.dbl t).out = lin F a G Q u' v' := by
  rw [← hc.dbl t h, ht, lin_add F a b hE G Q hG hQ, e1, e2]

theorem dbl4Then_lin (t : G1 (Fin n)) (u v : Nat) (k : G1 (Fin n) → Circ (G1 (Fin n))) (r : EcGroup.Pt (Fin n))
    (ht : toP t = lin F a G Q u v)
    (hk : ∀ t', toP t' = lin F a G Q (16 * u) (16 * v) → (k t').ok → toP (k t').out = r)
    (h : (EcdsaCurve.dbl4Then c.dbl t k).ok) : toP (EcdsaCurve.dbl4Then c.dbl t k).out = r := by
  simp only [EcdsaCurve.dbl4Then, EcdsaCurve.bind] at h ⊢
  obtain ⟨d1, d2, d3, d4, hk'⟩ := h
  have s1 := dbl_lin c F a b hc hE G Q hG hQ t u v (2 * u) (2 * v) ht (by omega) (by omega) d1
  have s2 := dbl_lin c F a b hc hE G Q hG hQ _ _ _ (4 * u) (4 * v) s1 (by omega) (by omega) d2
  have s3 := dbl_lin c F a b hc hE G Q hG hQ _ _ _ (8 * u) (8 * v) s2 (by omega) (by omega) d3
  have s4 := dbl_lin c F a b hc hE G Q hG hQ _ _ _ (16 * u) (16 * v) s3 (by omega) (by omega) d4
  exact hk _ s4 hk'

theorem dbl4_lin (t : G1 (Fin n)) (u v : Nat) (ht : toP t = lin F a G Q u v) (h : (c.dbl4 t).ok) :
    toP (c.dbl4 t).out = lin F a G Q (16 * u) (16 * v) := by
  rw [hc.dbl4] at h ⊢
  simp only [EcdsaCurve.dbl4, EcdsaCurve.bind] at h ⊢
  obtain ⟨d1, d2, d3, d4⟩ := h
  have s1 := dbl_lin c F a b hc hE G Q hG hQ t u v (2 * u) (2 * v) ht (by omega) (by omega) d1
  have s2 := dbl_lin c F a b hc hE G Q hG hQ _ _ _ (4 * u) (4 * v) s1 (by omega) (by omega) d2
  have s3 := dbl_lin c F a b hc hE G Q hG hQ _ _ _ (8 * u) (8 * v) s2 (by omega) (by omega) d3
  exact dbl_lin c F a b hc hE G Q hG hQ _ _ _ (16 * u) (16 * v) s3 (by omega) (by omega) d4

theorem qtab_spec (q : G1 (Fin n)) (hq : toP q = Q) : ∀ m, (qtab c q m).ok →
    (qtab c q m).out.length = m + 2 ∧
    ∀ j, j < m + 2 → toP ((qtab c q m).out.getD j q) = lin F a G Q 0 (j + 1)
  | 0, h => by
    refine ⟨rfl, fun j hj => ?_⟩
    have hq' : toP q = lin F a G Q 0 1 := by rw [lin_Q, hq]; simp [EcGroup.smul]
    obtain _ | _ | j := j
    · exact hq'
    · exact dbl_lin c F a b hc hE G Q hG hQ q 0 1 0 2 hq' rfl rfl h
    · omega
  | m + 1, h => by
    obtain ⟨h0, ha⟩ := h
    obtain ⟨hl, hj⟩ := qtab_spec q hq m h0
    have hq' : toP q = lin F a G Q 0 1 := by rw [lin_Q, hq]; simp [EcGroup.smul]
    refine ⟨by simp [qtab, hl], fun j jl => ?_⟩
    simp only [qtab]
    by_cases e : j < m + 2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hj j e
    · have ej : j = m + 2 := by omega
      subst ej
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      exact add_lin c F a b hc hE G Q hG hQ _ _ 0 (m + 2) 0 1 (hj (m + 1) (by omega)) hq' ha

omit hc hE hG hQ in
/-- The accumulator against the scalars read so far: nothing while both
are 0, else the point u G + v Q. -/
def Rel (o : Option (G1 (Fin n))) (k : Nat × Nat) : Prop :=
  match o with
  | none => k = (0, 0)
  | some p => toP p = lin F a G Q k.1 k.2

omit hc hE hG hQ in
theorem step_ok (gt qt : List (G1 (Fin n))) (z : G1 (Fin n)) (acc : Circ (Option (G1 (Fin n)))) (ab : Nat × Nat) :
    (step c gt qt z acc ab).ok → acc.ok := by
  unfold step
  split <;> (repeat' split) <;> first | exact id | exact And.left

omit hc hE hG hQ in
theorem fold_ok (gt qt : List (G1 (Fin n))) (z : G1 (Fin n)) : ∀ (ds : List (Nat × Nat)) (acc : Circ (Option (G1 (Fin n)))),
    (ds.foldl (step c gt qt z) acc).ok → acc.ok
  | [], _, h => h
  | d :: ds, acc, h => step_ok c gt qt z acc d (fold_ok gt qt z ds _ h)

omit hc hE hG hQ in
/-- The scalars read so far, after one more pair of digits. -/
def nxt (k : Nat × Nat) (ab : Nat × Nat) : Nat × Nat := (16 * k.1 + ab.1, 16 * k.2 + ab.2)

theorem step_rel (gt qt : List (G1 (Fin n))) (z : G1 (Fin n))
    (hg : ∀ d, 0 < d → d < 16 → toP (gt.getD (d - 1) z) = lin F a G Q d 0)
    (hq : ∀ d, 0 < d → d < 16 → toP (qt.getD (d - 1) z) = lin F a G Q 0 d)
    (acc : Circ (Option (G1 (Fin n)))) (k ab : Nat × Nat) (h1 : ab.1 < 16) (h2' : ab.2 < 16)
    (hr : Rel F a G Q acc.out k) (h : (step c gt qt z acc ab).ok) :
    Rel F a G Q (step c gt qt z acc ab).out (nxt k ab) := by
  obtain ⟨d1, d2⟩ := ab
  obtain ⟨k1, k2⟩ := k
  simp only at h1 h2'
  revert h
  unfold step
  split
  · rename_i e
    rw [e] at hr
    simp only [Rel, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [nxt, Nat.mul_zero, Nat.zero_add]
    by_cases z1 : d1 = 0 <;> by_cases z2 : d2 = 0
    · subst z1 z2; intro _; rfl
    · subst z1; simp only [z2, and_false, ite_false, ite_true, true_and, Rel]
      intro _; exact hq d2 (by omega) h2'
    · subst z2; simp only [z1, and_true, ite_false, ite_true, Rel]
      intro _; exact hg d1 (by omega) h1
    · simp only [z1, z2, and_false, ite_false, Rel]
      intro h
      have := add_lin c F a b hc hE G Q hG hQ _ _ d1 0 0 d2 (hg d1 (by omega) h1) (hq d2 (by omega) h2') h.2
      rw [this, Nat.add_zero, Nat.zero_add]
  · rename_i t e
    rw [e] at hr
    simp only [Rel] at hr
    simp only [nxt]
    by_cases z1 : d1 = 0 <;> by_cases z2 : d2 = 0
    · subst z1 z2
      simp only [and_self, ite_true, Rel, Nat.add_zero]
      intro h
      exact dbl4_lin c F a b hc hE G Q hG hQ t k1 k2 hr h.2
    · subst z1; simp only [z2, and_false, ite_false, ite_true, Rel, Nat.add_zero]
      intro h
      have h' := h.2
      rw [hc.dbl4a] at h' ⊢
      exact dbl4Then_lin c F a b hc hE G Q hG hQ t k1 k2 _ _ hr
        (fun t' ht' hk => by
          rw [add_lin c F a b hc hE G Q hG hQ _ _ _ _ 0 d2 ht' (hq d2 (by omega) h2') hk, Nat.add_zero]) h'
    · subst z2; simp only [z1, and_true, ite_false, ite_true, Rel, Nat.add_zero]
      intro h
      have h' := h.2
      rw [hc.dbl4a] at h' ⊢
      exact dbl4Then_lin c F a b hc hE G Q hG hQ t k1 k2 _ _ hr
        (fun t' ht' hk => by
          rw [add_lin c F a b hc hE G Q hG hQ _ _ _ _ d1 0 ht' (hg d1 (by omega) h1) hk, Nat.add_zero]) h'
    · simp only [z1, z2, and_false, ite_false, Rel]
      intro h
      have h' := h.2
      rw [hc.dbl4a2] at h' ⊢
      exact dbl4Then_lin c F a b hc hE G Q hG hQ t k1 k2 _ _ hr
        (fun t' ht' hk => by
          simp only [EcdsaCurve.bind] at hk ⊢
          have s := add_lin c F a b hc hE G Q hG hQ _ _ _ _ d1 0 ht' (hg d1 (by omega) h1) hk.1
          rw [add_lin c F a b hc hE G Q hG hQ _ _ _ _ 0 d2 s (hq d2 (by omega) h2') hk.2]; simp) h'

theorem fold_rel (gt qt : List (G1 (Fin n))) (z : G1 (Fin n))
    (hg : ∀ d, 0 < d → d < 16 → toP (gt.getD (d - 1) z) = lin F a G Q d 0)
    (hq : ∀ d, 0 < d → d < 16 → toP (qt.getD (d - 1) z) = lin F a G Q 0 d) :
    ∀ (ds : List (Nat × Nat)), (∀ d ∈ ds, d.1 < 16 ∧ d.2 < 16) → ∀ (acc : Circ (Option (G1 (Fin n)))) (k : Nat × Nat),
    Rel F a G Q acc.out k → (ds.foldl (step c gt qt z) acc).ok →
    Rel F a G Q (ds.foldl (step c gt qt z) acc).out (ds.foldl nxt k)
  | [], _, _, _, hr, _ => hr
  | d :: ds, hds, acc, k, hr, h =>
    fold_rel gt qt z hg hq ds (fun e he => hds e (List.mem_cons_of_mem _ he)) _ _
      (step_rel c F a b hc hE G Q hG hQ gt qt z hg hq acc k d (hds d (List.mem_cons_self ..)).1
        (hds d (List.mem_cons_self ..)).2 hr (fold_ok c gt qt z ds _ h)) h

omit hc hE hG hQ in
theorem fold_nxt : ∀ (d1 d2 : List Nat) (k : Nat × Nat), d1.length = d2.length →
    (List.zip d1 d2).foldl nxt k = (d1.foldl (fun a d => 16 * a + d) k.1, d2.foldl (fun a d => 16 * a + d) k.2)
  | [], [], _, _ => rfl
  | _ :: d1, _ :: d2, k, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact fold_nxt d1 d2 _ (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- The Straus loop computes u1 G + u2 Q: when no circuit fails, the result
is that point, or None exactly when u1 = u2 = 0. -/
theorem run_eq (gt : List (G1 (Fin n))) (q : G1 (Fin n)) (hq : toP q = Q)
    (hg : ∀ d, 0 < d → d < 16 → toP (gt.getD (d - 1) q) = EcGroup.smul F a G d)
    (u1 u2 : Nat) (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (h : (run c gt u1 u2 q).ok) :
    (∀ p, (run c gt u1 u2 q).out = some p → toP p = lin F a G Q u1 u2) ∧
    ((run c gt u1 u2 q).out = none → u1 = 0 ∧ u2 = 0) := by
  obtain ⟨l1, dg1, v1⟩ := Guards.nibbles_eq u1 hu1
  obtain ⟨l2, dg2, v2⟩ := Guards.nibbles_eq u2 hu2
  have h0 := fold_ok c _ _ _ _ _ h
  obtain ⟨_, ht⟩ := qtab_spec c F a b hc hE G Q hG hQ q hq 13 h0
  have hds : ∀ d ∈ List.zip (Guards.Rt.nibbles u1) (Guards.Rt.nibbles u2), d.1 < 16 ∧ d.2 < 16 := by
    intro d hd
    exact ⟨dg1 _ (List.of_mem_zip hd).1, dg2 _ (List.of_mem_zip hd).2⟩
  have r := fold_rel c F a b hc hE G Q hG hQ gt _ q
    (fun d d0 d16 => by rw [hg d d0 d16, lin_G])
    (fun d d0 d16 => by rw [ht (d - 1) (by omega)]; congr 1; omega)
    _ hds ⟨(qtab c q 13).ok, none⟩ (0, 0) rfl h
  rw [fold_nxt _ _ _ (by rw [l1, l2])] at r
  simp only [Guards.foldl_val, Nat.mul_zero, Nat.zero_add] at r
  rw [v1, v2] at r
  unfold run
  revert r
  generalize ((List.zip (Guards.Rt.nibbles u1) (Guards.Rt.nibbles u2)).foldl (step c gt (qtab c q 13).out q) ⟨(qtab c q 13).ok, none⟩).out = o
  cases o with
  | none =>
    intro r
    refine ⟨fun _ e => (nomatch e), fun _ => ?_⟩
    simpa [Rel] using r
  | some p => intro r; exact ⟨fun p' e => by cases e; exact r, fun e => nomatch e⟩

end

end

/-! ## secp256k1 and secp256r1 -/

noncomputable section

/-- A tangent step `dblA a` that succeeds is the doubling of the group law. -/
theorem dblA_add {n : Nat} [NeZero n] (hp : Prime.IsPrime n) (a : Fin n) (t : G1 (Fin n))
    (h : (EcdsaCurve.dblA a t).ok) :
    EcGroup.add (EcScalar.fld hp) a (toP t) (toP t) = toP (EcdsaCurve.dblA a t).out := by
  obtain ⟨l, hl, ho⟩ := EcdsaCurve.dbl_spec hp a t h
  have h' : ¬ t.y + t.y = 0 := h
  rw [ho, EcGroup.add_dbl_of _ a h' (l := l) (by lin_comb hl)]
  rfl

/-- A chord step that succeeds is the addition of the group law. -/
theorem add_add {n : Nat} [NeZero n] (hp : Prime.IsPrime n) (a : Fin n) (t p : G1 (Fin n))
    (h : (EcdsaCurve.add t p).ok) :
    EcGroup.add (EcScalar.fld hp) a (toP t) (toP p) = toP (EcdsaCurve.add t p).out := by
  obtain ⟨l, hl, ho⟩ := EcdsaCurve.add_spec hp t p h
  have h' : p.x - t.x ≠ 0 := h
  have e : ¬ t.x = p.x := fun e => h' (by rw [e]; ring_eq)
  rw [ho, EcGroup.add_chord_of _ a e hl]
  rfl

theorem getD_in {β : Type} (l : List β) (j : Nat) (u v : β) (h : j < l.length) : l.getD j u = l.getD j v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-! ### secp256k1: y^2 = x^3 + 7 -/

abbrev k1F : EcGroup.Fld K1 := EcScalar.fld k1P_prime

/-- y^2 = x^3 + 7 is nonsingular over the secp256k1 field. -/
theorem k1Ell : EcGroup.Ell (0 : K1) 7 := EcGroup.ell_of_disc k1F 0 7 (by decide) (by decide)

def k1C : Ckts k1P := ⟨k1_dbl, k1_add, k1_dbl4, k1_dbl4_add, k1_dbl4_add2⟩

theorem k1_dbl_eq : k1_dbl = EcdsaCurve.dbl0 := funext EcdsaCurve.k1_dbl_comp
theorem k1_add_eq : k1_add = EcdsaCurve.add := funext fun t => funext (EcdsaCurve.k1_add_comp t)

theorem k1Good : Good k1C k1F 0 where
  dbl t h := by
    show EcGroup.add k1F 0 (toP t) (toP t) = toP (k1_dbl t).out
    change (k1_dbl t).ok at h
    rw [k1_dbl_eq] at h ⊢
    rw [EcdsaCurve.dbl0_eq_dblA]
    exact dblA_add k1P_prime 0 t h
  add t p h := by
    show EcGroup.add k1F 0 (toP t) (toP p) = toP (k1_add t p).out
    change (k1_add t p).ok at h
    rw [k1_add_eq] at h ⊢
    exact add_add k1P_prime 0 t p h
  dbl4 t := by simp only [k1C]; rw [EcdsaCurve.k1_dbl4_comp, k1_dbl_eq]
  dbl4a t p := by simp only [k1C]; rw [EcdsaCurve.k1_dbl4_add_comp, k1_dbl_eq, k1_add_eq]
  dbl4a2 t p q := by simp only [k1C]; rw [EcdsaCurve.k1_dbl4_add2_comp, k1_dbl_eq, k1_add_eq]

/-- The SEC 2 generator of secp256k1 heads the Cairo table. -/
theorem k1_G : k1Gt.head? = some ⟨cst 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    cst 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8⟩ := by decide +kernel

theorem k1_tab : tabOk (0 : K1) k1Gt k1Sl = true := by decide +kernel

theorem k1_len : k1Gt.length = 15 := rfl

/-- The Cairo table holds j G at index j - 1. -/
theorem k1_gt_eq (z : G1 K1) (d : Nat) (h0 : 0 < d) (h16 : d < 16) :
    toP (k1Gt.getD (d - 1) z) = EcGroup.smul k1F 0 (toP (k1Gt.getD 0 z)) d := by
  have := tabOk_spec k1F 0 k1Gt k1Sl k1_tab k1Gt[0] rfl (d - 1) (by rw [k1_len]; omega)
  rw [getD_in k1Gt (d - 1) z k1Gt[0] (by rw [k1_len]; omega), getD_in k1Gt 0 z k1Gt[0] (by rw [k1_len]; omega)]
  rw [this, Nat.sub_add_cancel h0]
  rfl

theorem k1_G_on : EcGroup.OnC (0 : K1) 7 (toP (k1Gt.getD 0 k1Gt[0])) := by
  show (_ : K1) = _
  decide +kernel

/-- `k1_mul2(u1, u2, q)` (ecrecover): when no circuit fails, u1 G + u2 Q
for Q = q on secp256k1, or None exactly when u1 = u2 = 0. -/
theorem k1_mul2_eq (q : G1 K1) (hq : EcGroup.OnC (0 : K1) 7 (toP q)) (u1 u2 : Nat)
    (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (h : (run k1C k1Gt u1 u2 q).ok) :
    (∀ p, (run k1C k1Gt u1 u2 q).out = some p → toP p = lin k1F 0 (toP (k1Gt.getD 0 q)) (toP q) u1 u2) ∧
    ((run k1C k1Gt u1 u2 q).out = none → u1 = 0 ∧ u2 = 0) := by
  have hG : EcGroup.OnC (0 : K1) 7 (toP (k1Gt.getD 0 q)) := by
    rw [getD_in k1Gt 0 q k1Gt[0] (by decide)]; exact k1_G_on
  exact run_eq k1C k1F 0 7 k1Good k1Ell _ (toP q) hG hq k1Gt q rfl
    (k1_gt_eq q) u1 u2 hu1 hu2 h

/-! ### secp256r1: y^2 = x^3 - 3 x + b -/

abbrev r1F : EcGroup.Fld R1 := EcScalar.fld r1P_prime

def r1C : Ckts r1P := ⟨r1_dbl, r1_add, r1_dbl4, r1_dbl4_add, r1_dbl4_add2⟩

/-- The curve constant b of secp256r1 (SEC 2). -/
def r1B : R1 := cst 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B

/-- secp256r1 is nonsingular: 4 a^3 + 27 b^2 != 0. -/
theorem r1Ell : EcGroup.Ell EcdsaCurve.r1A r1B := EcGroup.ell_of_disc r1F _ _ (by decide +kernel) (by decide +kernel)

theorem r1_dbl_eq : r1_dbl = EcdsaCurve.dblA EcdsaCurve.r1A := funext EcdsaCurve.r1_dbl_comp
theorem r1_add_eq : r1_add = EcdsaCurve.add := funext fun t => funext (EcdsaCurve.r1_add_comp t)

theorem r1Good : Good r1C r1F EcdsaCurve.r1A where
  dbl t h := by
    show EcGroup.add r1F _ (toP t) (toP t) = toP (r1_dbl t).out
    change (r1_dbl t).ok at h
    rw [r1_dbl_eq] at h ⊢
    exact dblA_add r1P_prime _ t h
  add t p h := by
    show EcGroup.add r1F _ (toP t) (toP p) = toP (r1_add t p).out
    change (r1_add t p).ok at h
    rw [r1_add_eq] at h ⊢
    exact add_add r1P_prime _ t p h
  dbl4 t := by simp only [r1C]; rw [EcdsaCurve.r1_dbl4_comp, r1_dbl_eq]
  dbl4a t p := by simp only [r1C]; rw [EcdsaCurve.r1_dbl4_add_comp, r1_dbl_eq, r1_add_eq]
  dbl4a2 t p q := by simp only [r1C]; rw [EcdsaCurve.r1_dbl4_add2_comp, r1_dbl_eq, r1_add_eq]

/-- The SEC 2 generator of secp256r1 heads the Cairo table. -/
theorem r1_G : r1Gt.head? = some ⟨cst 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    cst 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5⟩ := by decide +kernel

theorem r1_tab : tabOk EcdsaCurve.r1A r1Gt r1Sl = true := by decide +kernel

theorem r1_len : r1Gt.length = 15 := rfl

/-- The Cairo table holds j G at index j - 1. -/
theorem r1_gt_eq (z : G1 R1) (d : Nat) (h0 : 0 < d) (h16 : d < 16) :
    toP (r1Gt.getD (d - 1) z) = EcGroup.smul r1F EcdsaCurve.r1A (toP (r1Gt.getD 0 z)) d := by
  have := tabOk_spec r1F _ r1Gt r1Sl r1_tab r1Gt[0] rfl (d - 1) (by rw [r1_len]; omega)
  rw [getD_in r1Gt (d - 1) z r1Gt[0] (by rw [r1_len]; omega), getD_in r1Gt 0 z r1Gt[0] (by rw [r1_len]; omega)]
  rw [this, Nat.sub_add_cancel h0]
  rfl

theorem r1_G_on : EcGroup.OnC EcdsaCurve.r1A r1B (toP (r1Gt.getD 0 r1Gt[0])) := by
  show (_ : R1) = _
  decide +kernel

/-- `r1_mul2(u1, u2, q)` (P256VERIFY): when no circuit fails, u1 G + u2 Q
for Q = q on secp256r1, or None exactly when u1 = u2 = 0. -/
theorem r1_mul2_eq (q : G1 R1) (hq : EcGroup.OnC EcdsaCurve.r1A r1B (toP q)) (u1 u2 : Nat)
    (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (h : (run r1C r1Gt u1 u2 q).ok) :
    (∀ p, (run r1C r1Gt u1 u2 q).out = some p → toP p = lin r1F EcdsaCurve.r1A (toP (r1Gt.getD 0 q)) (toP q) u1 u2) ∧
    ((run r1C r1Gt u1 u2 q).out = none → u1 = 0 ∧ u2 = 0) := by
  have hG : EcGroup.OnC EcdsaCurve.r1A r1B (toP (r1Gt.getD 0 q)) := by
    rw [getD_in r1Gt 0 q r1Gt[0] (by decide)]; exact r1_G_on
  exact run_eq r1C r1F _ r1B r1Good r1Ell _ (toP q) hG hq r1Gt q rfl
    (r1_gt_eq q) u1 u2 hu1 hu2 h

end

end Hyperdrive.PrecompileProof.EcStraus
