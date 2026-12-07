import Hyperdrive.Precompiles.BlsMiller
import Hyperdrive.Precompiles.MillerTwist
import Hyperdrive.Precompiles.Twist

/-!
# The bls12-381 Miller loop computes the Miller function of |x|

Reference: Miller's loop for f_{|x|,Q}(P), |x| = 0xd201000000010000 (the
bls12-381 parameter x is negative): T = Q, f = 1; for the bits b of |x|
after the leading one: f = f^2 l_{T,T}(P), T = 2T, then for b = 1
f = f l_{T,Q}(P), T = T + Q (`refMiller`, MillerAlg.lean's `loop`). There
is no conjugation for x < 0, in the Cairo code and in the reference.
Points of the twist are untwisted by psi(x, y) = (x w^-2, y w^-3) (M-type,
MillerTwist.lean with s = w^-1).

- `xBits_digits`: the Cairo table `x_bits()` is the binary expansion of
  |x| after its leading one (kernel computation).
- `cairo_spec`: the circuit run of `miller` succeeds only if the spec run
  does, with the same value.
- `miller_eq_ref`: if the Cairo `miller` on the pairs `pairing` builds
  from inputs (P, Q) succeeds, its value times prod y_P^E is
  prod refMiller(P, Q) w^(3E), E = `lineExp` of the digits. Each Cairo line
  is the textbook line times w^3/y_P (`toK_lineAt`). The factor
  prod y_P^-E w^(3E) lies in Fp4^* ((w^3)^2 = xi, `w3_sq`); `fp4_killed`:
  p^4 - 1 divides (p^12 - 1)/r, so the final exponentiation sends it to 1.

Everything is stated for an arbitrary embedding of Fp2 in a commutative
ring K (`Emb`, MillerTwist.lean); Fp12 is the instance (F12Ring.lean).
-/

namespace Hyperdrive.PrecompileProof.MillerBlsRef

open Hyperdrive.PrecompileProof
open Lean.Grind Circuit Tower Field Miller MillerAlg MillerTwist BlsMiller BlsRef BlsTower Circuits.Bls

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

noncomputable section

/-! ## The steps' specs -/

/-- The generator's compositions, `ok` the nonzero gate arguments. -/
def specOps : Ops Circ (F12 Fp) (G2 Fp) (G1 Fp) :=
  ⟨F12.one,
   fun f t p => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl true f t p⟩,
   fun f t p => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl false f t p⟩,
   fun f t q p => ⟨Ref.norm2 (Ref.sub q.x t.x) ≠ 0, millerAdd f t q p⟩⟩

theorem specOps_eq : specOps =
    ⟨F12.one,
     fun f t p => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl true f t p⟩,
     fun f t p => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl false f t p⟩,
     fun f t q p => ⟨Ref.norm2 (Ref.sub q.x t.x) ≠ 0, millerAdd f t q p⟩⟩ := rfl

theorem spec_rel : OpsRel circCirc circOps specOps := by
  rw [circOps_eq, specOps_eq]
  refine ⟨rfl, fun f t p => ?_, fun f t p => ?_, fun f t q p => ?_⟩ <;> dsimp only
  · exact circCirc_of (miller_dbl_sq_ok f t p) (miller_dbl_sq_ref f t p)
  · exact circCirc_of (miller_dbl_ok f t p) (miller_dbl_ref f t p)
  · exact circCirc_of (miller_add_ok f t q p) (miller_add_ref f t q p)

/-- The Cairo `miller` succeeds only if the spec run does, with the same
value. -/
theorem cairo_spec (pairs : List (Pair (G2 Fp) (G1 Fp))) (h : (cairoMiller pairs).ok) :
    (miller specOps pairs).ok ∧ (cairoMiller pairs).out = (miller specOps pairs).out :=
  miller_rel circCirc circOps specOps spec_rel pairs h

/-- `mapM` in a monad, written out. -/
def mapA {m : Type → Type} [Monad m] {α β : Type} (g : α → m β) : List α → m (List β)
  | [] => pure []
  | a :: l => do
    let b ← g a
    let bs ← mapA g l
    pure (b :: bs)

/-- The pairs `pairing` appends for inputs (P, Q), then `miller`. -/
def cairoMillerOf (ins : List (G1 Fp × G2 Fp)) : Circ (F12 Fp) := do
  let prs ← mapA (fun i => cairoPair i.1 i.2) ins
  cairoMiller prs

/-! ## The digits -/

/-- |x| for the bls12-381 parameter x = -0xd201000000010000. -/
def blsX : Nat := 0xd201000000010000

/-- The binary expansion of m, least significant bit first. -/
def bitsLSB : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else (if m % 2 = 1 then 1 else 0) :: bitsLSB k (m / 2)

/-- The bits of |x|, most significant first, without the leading one. -/
def blsDigits : List Int := (bitsLSB 70 blsX).reverse.tail

/-- The Cairo bit as a signed digit. -/
def dec (b : Nat) : Int := if b = 1 then 1 else 0

def binValue (ds : List Int) : Int := ds.foldl (fun v d => 2 * v + d) 1

theorem xBits_digits : xBits.map dec = blsDigits := by decide
theorem bin_value : binValue blsDigits = blsX ∧ (bitsLSB 70 blsX).reverse.head? = some 1 := by decide

/-! ## The untwisting bridge -/

variable {K : Type} [CommRing K] (U : Emb blsP X K)

/-- xi^-1 = (1 - u)/2. -/
def Xi : F2 Fp :=
  ⟨2001204777610833696708894912867952078278441409969503942666029068062015825245418932221343814564507832018947136279894,
   2001204777610833696708894912867952078278441409969503942666029068062015825245418932221343814564507832018947136279893⟩

theorem X_Xi : X * Xi = 1 := by decide

/-- v = w^-1 = w^5 / xi. -/
def winv : K := U.w ^ 5 * U.emb Xi

theorem winv_w : winv U * U.w = 1 := by
  have h6 := U.w6
  have h2 := congrArg U.emb X_Xi
  rw [U.emb_mul, U.emb_one] at h2
  unfold winv
  lin_comb (U.emb Xi) * h6, h2

/-- w^3 squares to xi: it lies in the subfield Fp4. -/
theorem w3_sq : (U.w ^ 3) ^ 2 = U.emb X := by
  rw [← U.w6]
  ring_eq

theorem ofF_neg {n : Nat} [NeZero n] (a : Fin n) : F2.ofF (-a) = -F2.ofF a := by
  apply F2.ext <;> simp [F2.ofF] <;> ring_eq

theorem ofF_one {n : Nat} [NeZero n] : F2.ofF (1 : Fin n) = 1 := rfl

theorem fneg_neg {n : Nat} [NeZero n] (a : Fin n) : Ref.fneg a = -a := by
  have h : (cst 0 : Fin n) = 0 := rfl
  simp only [Ref.fneg, h]
  ring_eq

/-- The Cairo line (BlsTower.lineAt) is the textbook line at P through
psi(T) with slope l v, times pa w^3 (pa = 1/y_P). -/
theorem toK_lineAt (l : F2 Fp) (t : G2 Fp) (pa pb xP yP : Fp) (hpa : pa * yP = 1) (hpb : pb = -(xP * pa)) :
    U.toK (lineAt l t pa pb) =
      line (psi U (winv U) t) (U.emb l * winv U) (U.e xP) (U.e yP) * (U.e pa * U.w ^ 3) := by
  have h1 := congrArg (fun a => U.emb (F2.ofF a)) hpa
  have h2 := congrArg (fun a => U.emb (F2.ofF a)) hpb
  simp only [ofF_mul, ofF_neg, ofF_one, U.emb_mul, U.emb_neg, U.emb_one] at h1 h2
  have hs := winv_w U
  rw [U.toK_eq]
  simp only [lineAt, MillerTwist.psi, line, Emb.e, F2.one_eq, F2.zero_eq, F2.mul_eq, F2.sub_eq, U.emb_zero,
    U.emb_one, U.emb_mul, U.emb_sub]
  generalize U.emb (F2.ofF pa) = a at h1 h2 ⊢
  generalize U.emb (F2.ofF pb) = b at h1 h2 ⊢
  generalize U.emb (F2.ofF xP) = x at h1 h2 ⊢
  generalize U.emb (F2.ofF yP) = y at h1 h2 ⊢
  generalize U.emb l = L
  generalize U.emb t.x = xt
  generalize U.emb t.y = yt
  generalize winv U = v at hs ⊢
  lin_comb (-(U.w ^ 3)) * h1, (L * U.w ^ 2) * h2,
    (L * a * x * U.w ^ 2 - (L * xt - yt) * a * ((v * U.w) ^ 2 + v * U.w + 1)) * hs

/-- A doubling step, untwisted: f becomes f (or f^2) times the textbook
tangent line at psi(T) scaled by pa w^3, and T becomes 2T. -/
theorem dbl_bridge (sq : Bool) (f : F12 Fp) (t : G2 Fp) (p : G1 Fp) (xP yP : Fp) (hpa : p.x * yP = 1)
    (hpb : p.y = -(xP * p.x)) (hok : Ref.norm2 (Ref.add t.y t.y) ≠ 0) :
    U.toK (millerDbl sq f t p).1 =
      (if sq then U.toK f * U.toK f else U.toK f) *
        (line (psi U (winv U) t) (tanSlope (psi U (winv U) t)) (U.e xP) (U.e yP) * (U.e p.x * U.w ^ 3)) ∧
    psi U (winv U) (millerDbl sq f t p).2 =
      third (psi U (winv U) t) (psi U (winv U) t).X (tanSlope (psi U (winv U) t)) := by
  obtain ⟨hT, h2⟩ := BlsTower.tangent_spec t hok
  obtain ⟨I, hI⟩ := BlsTwist.f2_unit _ hok
  obtain ⟨b1, b2⟩ := tan_bridge U (winv U) U.w (winv_w U) t (Ref.tangent t).1 I hT hI
  have e1 : millerDbl sq f t p =
      (mulLine (if sq then Ref.sq12 xi f else f) (Ref.tangent t).1 t p.x p.y, (Ref.tangent t).2) := rfl
  rw [e1, b1, b2]
  refine ⟨?_, by rw [h2]⟩
  dsimp only
  rw [mulLine_eq, U.toK_mul, toK_lineAt U _ t p.x p.y xP yP hpa hpb]
  cases sq
  · rfl
  · show U.toK (Ref.sq12 xi f) * _ = _
    rw [sq12_eq, U.toK_mul]
    rfl

/-- An addition step, untwisted: f times the textbook chord line through
psi(T) and psi(Q) scaled by pa w^3, T becomes T + Q. -/
theorem add_bridge (f : F12 Fp) (t q : G2 Fp) (p : G1 Fp) (xP yP : Fp) (hpa : p.x * yP = 1)
    (hpb : p.y = -(xP * p.x)) (hok : Ref.norm2 (Ref.sub q.x t.x) ≠ 0) :
    U.toK (millerAdd f t q p).1 =
      U.toK f * (line (psi U (winv U) t) (chordSlope (psi U (winv U) t) (psi U (winv U) q)) (U.e xP) (U.e yP) *
        (U.e p.x * U.w ^ 3)) ∧
    psi U (winv U) (millerAdd f t q p).2 =
      third (psi U (winv U) t) (psi U (winv U) q).X (chordSlope (psi U (winv U) t) (psi U (winv U) q)) := by
  obtain ⟨hC, h2⟩ := BlsTower.chord_spec t q hok
  obtain ⟨I, hI⟩ := BlsTwist.f2_unit _ hok
  obtain ⟨b1, b2⟩ := chord_bridge U (winv U) U.w (winv_w U) t q (Ref.chord t q).1 I hC hI
  have e1 : millerAdd f t q p = (mulLine f (Ref.chord t q).1 t p.x p.y, (Ref.chord t q).2) := rfl
  rw [e1, b1, b2]
  refine ⟨?_, by rw [h2]⟩
  dsimp only
  rw [mulLine_eq, U.toK_mul, toK_lineAt U _ t p.x p.y xP yP hpa hpb]

/-! ## The interleaved loop is the product of per-pair loops

As in MillerBnRef.lean: each Cairo pair carries its reference data (`Ctx`:
the line scale c = pa w^3, x_P, y_P, psi(q)) and the state (f, T) of its own
scaled textbook loop (`Rec`); one doubling pass multiplies the shared f by
every pair's line (`dblPass_spec`), one addition pass likewise
(`addPass_spec`), so the shared f stays the product of the per-pair f's
(`millerDs_prod`). -/

/-- A pair's reference data: the line scale c, x_P, y_P, psi(q). -/
abbrev Ctx (K : Type) := K × K × K × EPt K
/-- Reference data and the state (f, T) of the pair's own loop. -/
abbrev Rec (K : Type) := Ctx K × (K × EPt K)

/-- The Cairo pair (q, (pa, pb)) is built from P = (x_P, y_P) and q as
`pairing` does, and cx is its reference data. -/
def GoodC (pr : Pair (G2 Fp) (G1 Fp)) (cx : Ctx K) : Prop :=
  ∃ xP yP : Fp, cx = (U.e pr.2.x * U.w ^ 3, U.e xP, U.e yP, psi U (winv U) pr.1) ∧ pr.2.x * yP = 1 ∧
    pr.2.y = -(xP * pr.2.x)

inductive Match (U : Emb blsP X K) : List (Pair (G2 Fp) (G1 Fp)) → List (G2 Fp) → List (Rec K) → Prop
  | nil : Match U [] [] []
  | cons {pr : Pair (G2 Fp) (G1 Fp)} {t : G2 Fp} {r : Rec K} {prs ts rs} :
      GoodC U pr r.1 → psi U (winv U) t = r.2.2 → Match U prs ts rs → Match U (pr :: prs) (t :: ts) (r :: rs)

/-- The doubling line of a pair, scaled. -/
def lnD (r : Rec K) : K := line r.2.2 (tanSlope r.2.2) r.1.2.1 r.1.2.2.1 * r.1.1
def recDbl (r : Rec K) : Rec K := (r.1, dblS r.1.1 r.1.2.1 r.1.2.2.1 r.2)
/-- The addition line of a pair, scaled. -/
def lnA (r : Rec K) : K := line r.2.2 (chordSlope r.2.2 r.1.2.2.2) r.1.2.1 r.1.2.2.1 * r.1.1
def recAdd (r : Rec K) : Rec K := (r.1, addS r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 r.2)

theorem prodL_nil : prodL ([] : List K) = 1 := rfl

theorem dblPass_spec {prs : List (Pair (G2 Fp) (G1 Fp))} {ts : List (G2 Fp)} {rs : List (Rec K)}
    (hm : Match U prs ts rs) : ∀ (i : Nat) (f : F12 Fp), (dblPass specOps i f prs ts).ok →
    U.toK (dblPass specOps i f prs ts).out.1 =
      (if i = 0 ∧ prs ≠ [] then U.toK f * U.toK f else U.toK f) * prodL (rs.map (lnD (K := K))) ∧
    Match U prs (dblPass specOps i f prs ts).out.2 (rs.map recDbl) := by
  induction hm with
  | nil =>
    intro i f _
    refine ⟨?_, .nil⟩
    show U.toK f = _
    simp only [List.map, prodL_nil, ne_eq, not_true_eq_false, and_false, ite_false]
    ring_eq
  | @cons pr t r prs ts rs hg ht hm ih =>
    intro i f hok
    obtain ⟨q, p⟩ := pr
    obtain ⟨⟨c, x, y, Q⟩, g, A⟩ := r
    obtain ⟨xP, yP, hcx, hpa, hpb⟩ := hg
    simp only [Prod.mk.injEq] at hcx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcx
    dsimp only at ht hpa hpb
    subst ht
    simp only [dblPass] at hok ⊢
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true] at hok ⊢
      obtain ⟨h1, h2, -⟩ := hok
      have h1' : Ref.norm2 (Ref.add t.y t.y) ≠ 0 := h1
      obtain ⟨b1, b2⟩ := dbl_bridge U true f t p xP yP hpa hpb h1'
      have es : (specOps.dblSq f t p).out = millerDbl true f t p := rfl
      obtain ⟨i1, i2⟩ := ih 1 _ h2
      rw [es] at i1 i2
      refine ⟨?_, ?_⟩
      · show U.toK (dblPass specOps 1 (millerDbl true f t p).1 prs ts).out.1 = _
        rw [i1, b1]
        simp only [Nat.one_ne_zero, false_and, ite_false, ite_true, ne_eq, reduceCtorEq, not_false_eq_true,
          and_self, List.map, prodL, lnD]
        ring_eq
      · exact .cons ⟨xP, yP, rfl, hpa, hpb⟩ (by rw [es, b2]; rfl) i2
    · simp only [hi, ite_false] at hok ⊢
      obtain ⟨h1, h2, -⟩ := hok
      have h1' : Ref.norm2 (Ref.add t.y t.y) ≠ 0 := h1
      obtain ⟨b1, b2⟩ := dbl_bridge U false f t p xP yP hpa hpb h1'
      have es : (specOps.dbl f t p).out = millerDbl false f t p := rfl
      obtain ⟨i1, i2⟩ := ih (i + 1) _ h2
      rw [es] at i1 i2
      refine ⟨?_, ?_⟩
      · show U.toK (dblPass specOps (i + 1) (millerDbl false f t p).1 prs ts).out.1 = _
        rw [i1, b1]
        simp only [Nat.add_one_ne_zero, false_and, ite_false, List.map, prodL, lnD, Bool.false_eq_true]
        ring_eq
      · exact .cons ⟨xP, yP, rfl, hpa, hpb⟩ (by rw [es, b2]; rfl) i2

theorem addPass_spec {prs : List (Pair (G2 Fp) (G1 Fp))} {ts : List (G2 Fp)} {rs : List (Rec K)}
    (hm : Match U prs ts rs) : ∀ (f : F12 Fp), (addPass specOps f prs ts).ok →
    U.toK (addPass specOps f prs ts).out.1 = U.toK f * prodL (rs.map (lnA (K := K))) ∧
    Match U prs (addPass specOps f prs ts).out.2 (rs.map recAdd) := by
  induction hm with
  | nil =>
    intro f _
    refine ⟨?_, .nil⟩
    show U.toK f = _
    simp only [List.map, prodL_nil]
    ring_eq
  | @cons pr t r prs ts rs hg ht hm ih =>
    intro f hok
    obtain ⟨q, p⟩ := pr
    obtain ⟨⟨c, x, y, Q⟩, g, A⟩ := r
    obtain ⟨xP, yP, hcx, hpa, hpb⟩ := hg
    simp only [Prod.mk.injEq] at hcx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcx
    dsimp only at ht hpa hpb
    subst ht
    simp only [addPass] at hok ⊢
    obtain ⟨h1, h2, -⟩ := hok
    have h1' : Ref.norm2 (Ref.sub q.x t.x) ≠ 0 := h1
    obtain ⟨b1, b2⟩ := add_bridge U f t q p xP yP hpa hpb h1'
    have es : (specOps.add f t q p).out = millerAdd f t q p := rfl
    obtain ⟨i1, i2⟩ := ih _ h2
    rw [es] at i1 i2
    refine ⟨?_, ?_⟩
    · show U.toK (addPass specOps (millerAdd f t q p).1 prs ts).out.1 = _
      rw [i1, b1]
      simp only [List.map, prodL, lnA]
      ring_eq
    · exact .cons ⟨xP, yP, rfl, hpa, hpb⟩ (by rw [es, b2]; rfl) i2

/-- One Cairo bit on a pair's reference state. -/
def recDigit (r : Rec K) (b : Nat) : Rec K := if b = 1 then recAdd (recDbl r) else recDbl r

theorem map_fst_recDbl (rs : List (Rec K)) :
    prodL ((rs.map recDbl).map (fun r => r.2.1)) =
      prodL (rs.map (fun r => r.2.1)) * prodL (rs.map (fun r => r.2.1)) * prodL (rs.map lnD) := by
  rw [prodL_sq_mul, List.map_map]
  rfl

theorem map_fst_recAdd (rs : List (Rec K)) :
    prodL ((rs.map recAdd).map (fun r => r.2.1)) =
      prodL (rs.map (fun r => r.2.1)) * prodL (rs.map lnA) := by
  rw [prodL_mul, List.map_map]
  rfl

theorem step_spec (b : Nat) {prs : List (Pair (G2 Fp) (G1 Fp))} {ts : List (G2 Fp)} {rs : List (Rec K)}
    (hm : Match U prs ts rs) (f : F12 Fp) (hf : U.toK f = prodL (rs.map (fun r => r.2.1)))
    (hok : (step specOps prs (f, ts) b).ok) :
    U.toK (step specOps prs (f, ts) b).out.1 = prodL ((rs.map (fun r => recDigit r b)).map (fun r => r.2.1)) ∧
    Match U prs (step specOps prs (f, ts) b).out.2 (rs.map (fun r => recDigit r b)) := by
  unfold step at hok ⊢
  obtain ⟨h1, h2⟩ := hok
  obtain ⟨D1, D2⟩ := dblPass_spec U hm 0 f h1
  have hD : U.toK (dblPass specOps 0 f prs ts).out.1 = prodL ((rs.map recDbl).map (fun r => r.2.1)) := by
    rw [D1, map_fst_recDbl, ← hf]
    by_cases hp : prs = []
    · subst hp
      cases hm
      simp only [ne_eq, not_true_eq_false, and_false, ite_false, List.map, prodL_nil]
      simp only [List.map, prodL_nil] at hf
      rw [hf]
      ring_eq
    · simp only [hp, ne_eq, not_false_eq_true, and_self, ite_true]
  by_cases hb : b = 1
  · subst hb
    simp only [ite_true, recDigit] at h2 ⊢
    obtain ⟨A1, A2⟩ := addPass_spec U D2 _ h2
    rw [List.map_map] at A2
    refine ⟨?_, A2⟩
    show U.toK (addPass specOps (dblPass specOps 0 f prs ts).out.1 prs (dblPass specOps 0 f prs ts).out.2).out.1 = _
    rw [A1, hD, ← map_fst_recAdd]
    simp only [List.map_map]
    rfl
  · simp only [hb, ite_false, recDigit] at h2 ⊢
    exact ⟨hD, D2⟩

theorem loop_spec {prs : List (Pair (G2 Fp) (G1 Fp))} : ∀ (ds : List Nat) (f : F12 Fp) (ts : List (G2 Fp))
    (rs : List (Rec K)), Match U prs ts rs → U.toK f = prodL (rs.map (fun r => r.2.1)) →
    (ds.foldlM (step specOps prs) (f, ts)).ok →
    U.toK (ds.foldlM (step specOps prs) (f, ts)).out.1 =
      prodL ((rs.map (fun r => ds.foldl recDigit r)).map (fun r => r.2.1)) ∧
    Match U prs (ds.foldlM (step specOps prs) (f, ts)).out.2 (rs.map (fun r => ds.foldl recDigit r))
  | [], f, ts, rs, hm, hf, _ => by
    simp only [List.foldlM_nil, List.foldl_nil, List.map_id']
    exact ⟨hf, hm⟩
  | d :: ds, f, ts, rs, hm, hf, hok => by
    simp only [List.foldlM_cons] at hok ⊢
    obtain ⟨h1, h2⟩ := hok
    obtain ⟨S1, S2⟩ := step_spec U d hm f hf h1
    have ih := loop_spec ds _ _ _ S2 S1 h2
    simp only [List.map_map, List.foldl_cons] at ih ⊢
    exact ih

/-- A pair's initial record: f = 1, T = psi(q). -/
def rec0 (cx : Ctx K) : Rec K := (cx, (1, cx.2.2.2))

theorem toK_one : U.toK F12.one = 1 := by
  rw [U.toK_eq]
  simp only [F12.one, F2.one_eq, F2.zero_eq, U.emb_one, U.emb_zero]
  ring_eq

/-- The loop over any bits, as `miller`. -/
def millerDs (prs : List (Pair (G2 Fp) (G1 Fp))) (ds : List Nat) : Circ (F12 Fp) :=
  Circ.mk ((ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).ok ∧ True)
    (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.1

theorem miller_ds (prs : List (Pair (G2 Fp) (G1 Fp))) : miller specOps prs = millerDs prs xBits := rfl

theorem millerDs_prod {prs : List (Pair (G2 Fp) (G1 Fp))} {cxs : List (Ctx K)}
    (ds : List Nat) (hm : Match U prs (prs.map (fun pr => pr.1)) (cxs.map rec0)) (hok : (millerDs prs ds).ok) :
    U.toK (millerDs prs ds).out = prodL (cxs.map (fun cx => (ds.foldl recDigit (rec0 cx)).2.1)) := by
  obtain ⟨h1, -⟩ := hok
  have hf : U.toK specOps.one = prodL ((cxs.map rec0).map (fun r => r.2.1)) := by
    rw [List.map_map]
    exact (toK_one U).trans (prodL_one cxs).symm
  obtain ⟨L1, -⟩ := loop_spec U ds _ _ _ hm hf h1
  show U.toK (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.1 = _
  rw [L1]
  simp only [List.map_map]
  rfl

theorem recDigit_eq (cx : Ctx K) (st : K × EPt K) (b : Nat) :
    recDigit (cx, st) b = (cx, digitS cx.1 cx.2.1 cx.2.2.1 cx.2.2.2 st (dec b)) := by
  by_cases hb : b = 1
  · subst hb
    rfl
  · have h0 : (dec b = 1) = False := by simp [dec, hb]
    have h1 : (dec b = -1) = False := by simp [dec, hb]
    simp only [recDigit, hb, ite_false, recDbl, digitS, h0, h1]

theorem foldl_recDigit (cx : Ctx K) : ∀ (ds : List Nat) (st : K × EPt K),
    ds.foldl recDigit (cx, st) = (cx, (ds.map dec).foldl (digitS cx.1 cx.2.1 cx.2.2.1 cx.2.2.2) st)
  | [], _ => rfl
  | d :: ds, st => by
    simp only [List.foldl_cons, List.map_cons]
    rw [recDigit_eq]
    exact foldl_recDigit cx ds _

/-- The Miller loop for |x| at P = (x, y) for Q, in K. -/
def refMillerK (x y : K) (Q : EPt K) : K := (loop blsDigits x y Q).1

/-- The reference Miller value of P and the twist point q. -/
def refMiller (P : G1 Fp) (q : G2 Fp) : K := refMillerK (U.e P.x) (U.e P.y) (psi U (winv U) q)

/-- A pair's scaled loop is the reference times c^E. -/
theorem pair_value (cx : Ctx K) :
    (xBits.foldl recDigit (rec0 cx)).2.1 = refMillerK cx.2.1 cx.2.2.1 cx.2.2.2 * cx.1 ^ lineExp blsDigits := by
  unfold rec0
  rw [foldl_recDigit, xBits_digits]
  show (loopS cx.1 blsDigits cx.2.1 cx.2.2.1 cx.2.2.2).1 = _
  rw [loopS_scale]
  rfl

/-! ## The pairs `pairing` builds -/

/-- The pair built from (P, q): (q, (1/y_P, -x_P/y_P)). -/
def pairOf (i : G1 Fp × G2 Fp) : Pair (G2 Fp) (G1 Fp) :=
  (i.2, ⟨inv i.1.y, Ref.fneg (i.1.x * inv i.1.y)⟩)

theorem prepPair_eq (prep : G1 Fp → Circ (G1 Fp)) (p : G1 Fp) (q : G2 Fp) :
    prepPair prep p q = ⟨(prep p).ok ∧ True, (q, (prep p).out)⟩ := rfl

theorem cairoPair_eq (p : G1 Fp) (q : G2 Fp) : cairoPair p q = prepPair miller_prep p q := rfl

theorem cairoPair_out (p : G1 Fp) (q : G2 Fp) : (cairoPair p q).out = pairOf (p, q) := by
  rw [cairoPair_eq, prepPair_eq]
  dsimp only
  rw [miller_prep_ref]
  unfold pairOf
  dsimp only

theorem cairoPair_ok (p : G1 Fp) (q : G2 Fp) (h : (cairoPair p q).ok) : p.y ≠ 0 := by
  rw [cairoPair_eq, prepPair_eq] at h
  have h1 := h.1
  rw [miller_prep_ok] at h1
  exact h1

theorem mapA_pairs : ∀ ins : List (G1 Fp × G2 Fp),
    (mapA (fun i => cairoPair i.1 i.2) ins).out = ins.map pairOf ∧
    ((mapA (fun i => cairoPair i.1 i.2) ins).ok → ∀ i ∈ ins, i.1.y ≠ 0)
  | [] => ⟨rfl, fun _ i hi => nomatch hi⟩
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := mapA_pairs l
    refine ⟨?_, ?_⟩
    · show (cairoPair a.1 a.2).out :: (mapA (fun i => cairoPair i.1 i.2) l).out = _
      rw [ih1, cairoPair_out]
      rfl
    · intro h i hi
      obtain ⟨h1, h2, -⟩ := h
      rcases List.mem_cons.mp hi with e | e
      · subst e
        exact cairoPair_ok _ _ h1
      · exact ih2 h2 i e

/-- A pair's reference data. -/
def ctxOf (i : G1 Fp × G2 Fp) : Ctx K :=
  (U.e (inv i.1.y) * U.w ^ 3, U.e i.1.x, U.e i.1.y, psi U (winv U) i.2)

theorem match_pairs : ∀ ins : List (G1 Fp × G2 Fp), (∀ i ∈ ins, i.1.y ≠ 0) →
    Match U (ins.map pairOf) ((ins.map pairOf).map (fun pr => pr.1)) ((ins.map (ctxOf U)).map rec0)
  | [], _ => .nil
  | a :: l, h => by
    have hne := h a List.mem_cons_self
    refine .cons ⟨a.1.x, a.1.y, ?_, ?_, ?_⟩ ?_ (match_pairs l (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    · simp only [rec0, ctxOf, pairOf]
    · simp only [pairOf]
      have := BlsTower.inv_mul a.1.y hne
      lin_comb this
    · simp only [pairOf]
      exact fneg_neg _
    · simp only [rec0, ctxOf, pairOf]

theorem scale_cancel (r a b c : K) (E : Nat) (h : a * b = 1) : r * (a * c) ^ E * b ^ E = r * c ^ E := by
  have hp : a ^ E * b ^ E = 1 := by rw [← mul_pow', h, Semiring.one_pow]
  rw [mul_pow']
  generalize a ^ E = A at hp ⊢
  generalize b ^ E = B at hp ⊢
  generalize c ^ E = C
  lin_comb (r * C) * hp

/-- The bls12-381 Miller loop: if the Cairo `miller` succeeds on the pairs
`pairing` builds from inputs (P, Q), its value times prod y_P^E is the
product of the Miller loop values f_{|x|,Q}(P) times w^(3E) per pair,
E = `lineExp blsDigits`. -/
theorem miller_eq_ref (ins : List (G1 Fp × G2 Fp)) (h : (cairoMillerOf ins).ok) :
    U.toK (cairoMillerOf ins).out * prodL (ins.map (fun i => U.e i.1.y ^ lineExp blsDigits)) =
      prodL (ins.map (fun i => refMiller U i.1 i.2 * (U.w ^ 3) ^ lineExp blsDigits)) := by
  obtain ⟨hp, hm⟩ := h
  obtain ⟨eo, eok⟩ := mapA_pairs ins
  have hy := eok hp
  rw [eo] at hm
  obtain ⟨s1, s2⟩ := cairo_spec _ hm
  have hv : (cairoMillerOf ins).out = (cairoMiller (ins.map pairOf)).out := by
    show (cairoMiller (mapA (fun i => cairoPair i.1 i.2) ins).out).out = _
    rw [eo]
  rw [miller_ds] at s1 s2
  rw [hv, s2, millerDs_prod U xBits (match_pairs U ins hy) s1, List.map_map, prodL_mul]
  apply congrArg prodL
  apply List.map_congr_left
  intro i hi
  show (xBits.foldl recDigit (rec0 (ctxOf U i))).2.1 * U.e i.1.y ^ lineExp blsDigits =
    refMillerK (U.e i.1.x) (U.e i.1.y) (psi U (winv U) i.2) * (U.w ^ 3) ^ lineExp blsDigits
  rw [pair_value]
  have hu : U.e (inv i.1.y) * U.e i.1.y = 1 := by
    have := BlsTower.inv_mul i.1.y (hy i hi)
    unfold Emb.e
    rw [← U.emb_mul, ← ofF_mul, show inv i.1.y * i.1.y = i.1.y * inv i.1.y by ring_eq, this, ofF_one, U.emb_one]
  exact scale_cancel _ _ _ _ _ hu

/-- The bls12-381 group order r. -/
def blsR : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- r divides p^12 - 1, and p^4 - 1 divides the final exponent (p^12 - 1)/r:
the factor prod y_P^-E w^(3E), in Fp4^*, is sent to 1 by the final
exponentiation. -/
theorem fp4_killed : (blsP ^ 12 - 1) % blsR = 0 ∧ ((blsP ^ 12 - 1) / blsR) % (blsP ^ 4 - 1) = 0 := by decide

end

end Hyperdrive.PrecompileProof.MillerBlsRef
