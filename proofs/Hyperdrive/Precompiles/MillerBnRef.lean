import Hyperdrive.Precompiles.BnMiller
import Hyperdrive.Precompiles.MillerTwist
import Hyperdrive.Precompiles.Twist

/-!
# The bn254 Miller loop computes the optimal ate Miller function

Reference: Aranha, Karabina, Longa, Gebotys, Lopez, "Faster explicit
formulas for computing pairings over ordinary curves" (Eurocrypt 2011),
Algorithm 1 for u > 0: T = Q, f = 1; for the NAF digits s of 6u + 2 after
the leading one: f = f^2 l_{T,T}(P), T = 2T, then f = f l_{T,Q}(P),
T = T + Q for s = 1 (l_{T,-Q}, T - Q for s = -1); then Q1 = pi(Q),
Q2 = pi^2(Q), f = f l_{T,Q1}(P), T = T + Q1, f = f l_{T,-Q2}(P)
(`refMiller`, over MillerAlg.lean's textbook loop). Points of the twist
are untwisted by psi(x, y) = (x w^2, y w^3) (D-type, MillerTwist.lean);
pi is the p-power Frobenius, given here by the two equations it satisfies
on untwisted coordinates (`FrobHyp`: c w^k -> conj(c) gamma_k w^k with
gamma_k = xi^(k (p - 1)/6), `BnTower.gamma_eq`).

- `ateNaf_digits`: the Cairo table `ate_naf()` is the NAF of 6u + 2
  (u = 4965661367192848881) after its leading one, 2 for -1 (kernel
  computation; `naf_value`: the digits' value is 6u + 2).
- `cairo_spec`: the circuit run of `miller` succeeds only if the spec run
  does, with the same value (`specOps`: the generator's compositions).
- `miller_eq_ref`: if the Cairo `miller` on the pairs `pairing` builds
  from inputs (x_P, y_P, Q) succeeds, its value times
  prod y_P^(E + 2) is prod refMiller(P, Q), E = `lineExp` of the digits.
  Each Cairo line is the textbook line divided by y_P (pa = 1/y_P,
  pb = -x_P/y_P), so the factor is prod y_P^-(E + 2), an element of Fp^*;
  `fp_killed`: p - 1 divides (p^12 - 1)/r, so the final exponentiation
  sends it to 1.

Everything is stated for an arbitrary embedding of Fp2 in a commutative
ring K (`Emb`, MillerTwist.lean); Fp12 is the instance (F12Ring.lean).
-/

namespace Hyperdrive.PrecompileProof.MillerBnRef

open Hyperdrive.PrecompileProof
open Lean.Grind Circuit Tower Field Miller MillerAlg MillerTwist BnMiller BnRef BnTower Circuits.Bn254

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

noncomputable section

/-! ## The steps' specs -/

/-- The generator's compositions, `ok` the nonzero gate arguments. -/
def specOps : Ops Circ (F12 Fp) (G2 Fp) Fp :=
  ⟨F12.one,
   fun f t pa pb => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl true f t pa pb⟩,
   fun f t pa pb => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl false f t pa pb⟩,
   fun f t q pa pb => ⟨Ref.norm2 (Ref.sub q.x t.x) ≠ 0, millerAdd f t q pa pb⟩,
   fun q => ⟨True, frobPts q⟩⟩

theorem specOps_eq : specOps =
    ⟨F12.one,
     fun f t pa pb => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl true f t pa pb⟩,
     fun f t pa pb => ⟨Ref.norm2 (Ref.add t.y t.y) ≠ 0, millerDbl false f t pa pb⟩,
     fun f t q pa pb => ⟨Ref.norm2 (Ref.sub q.x t.x) ≠ 0, millerAdd f t q pa pb⟩,
     fun q => ⟨True, frobPts q⟩⟩ := rfl

theorem spec_rel : OpsRel circCirc circOps specOps := by
  rw [circOps_eq, specOps_eq]
  refine ⟨rfl, fun f t pa pb => ?_, fun f t pa pb => ?_, fun f t q pa pb => ?_, fun q => ?_⟩ <;> dsimp only
  · exact circCirc_of (miller_dbl_sq_ok f t pa pb) (miller_dbl_sq_ref f t pa pb)
  · exact circCirc_of (miller_dbl_ok f t pa pb) (miller_dbl_ref f t pa pb)
  · exact circCirc_of (miller_add_ok f t q pa pb) (miller_add_ref f t q pa pb)
  · exact circCirc_of (frob_pts_ok q) (frob_pts_ref q)

/-- The Cairo `miller` succeeds only if the spec run does, with the same
value. -/
theorem cairo_spec (pairs : List (Pair (G2 Fp) Fp)) (h : (cairoMiller pairs).ok) :
    (miller specOps pairs).ok ∧ (cairoMiller pairs).out = (miller specOps pairs).out :=
  miller_rel circCirc circOps specOps spec_rel pairs h

/-- `mapM` in a monad, written out. -/
def mapA {m : Type → Type} [Monad m] {α β : Type} (g : α → m β) : List α → m (List β)
  | [] => pure []
  | a :: l => do
    let b ← g a
    let bs ← mapA g l
    pure (b :: bs)

/-- The pairs `pairing` appends for inputs (x_P, y_P, Q), then `miller`. -/
def cairoMillerOf (ins : List (Fp × Fp × G2 Fp)) : Circ (F12 Fp) := do
  let prs ← mapA (fun i => cairoPair i.1 i.2.1 i.2.2) ins
  cairoMiller prs

/-! ## The digits -/

/-- The BN parameter u. -/
def bnU : Nat := 4965661367192848881

/-- The non-adjacent form of m, least significant digit first. -/
def nafLSB : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, m =>
    if m = 0 then []
    else if m % 2 = 0 then 0 :: nafLSB k (m / 2)
    else if m % 4 = 1 then 1 :: nafLSB k ((m - 1) / 2)
    else (-1) :: nafLSB k ((m + 1) / 2)

/-- The NAF of 6u + 2, most significant first, without the leading one. -/
def ateDigits : List Int := (nafLSB 80 (6 * bnU + 2)).reverse.tail

/-- The Cairo digit encoding: 2 is -1. -/
def dec : Nat → Int
  | 0 => 0
  | 1 => 1
  | _ => -1

def nafValue (ds : List Int) : Int := ds.foldl (fun v d => 2 * v + d) 1

theorem ateNaf_digits : ateNaf.map dec = ateDigits := by decide
theorem naf_value : nafValue ateDigits = 6 * bnU + 2 ∧ (nafLSB 80 (6 * bnU + 2)).reverse.head? = some 1 := by
  decide

/-- The exponent E of the line scale. -/
theorem lineExp_ate : lineExp ateDigits + 2 = 48605820576967836841 := by decide

/-! ## The untwisting bridge -/

variable {K : Type} [CommRing K] (U : Emb bnP X K)

/-- xi^-1 = (9 - u)/82. -/
def Xi : F2 Fp :=
  ⟨21087453498479301738505683583845423561061080261299122796980902361914303298513,
   14681138511599513868579906292550611339979233093309515871315818100066920017952⟩

theorem X_Xi : X * Xi = 1 := by decide

/-- w^-1 = w^5 / xi. -/
def winv : K := U.w ^ 5 * U.emb Xi

theorem w_winv : U.w * winv U = 1 := by
  have h6 := U.w6
  have h2 := congrArg U.emb X_Xi
  rw [U.emb_mul, U.emb_one] at h2
  unfold winv
  lin_comb (U.emb Xi) * h6, h2

theorem ofF_neg (a : Fp) : F2.ofF (-a) = -F2.ofF a := by
  apply F2.ext <;> simp [F2.ofF] <;> grind

theorem ofF_one : F2.ofF (1 : Fp) = 1 := rfl

theorem ref_neg (v : F2 Fp) : Ref.neg v = -v := by
  apply F2.ext <;> simp [Ref.neg, Ref.fneg] <;> grind

theorem ref_conj (v : F2 Fp) : Ref.conj v = F2.conj v := by
  apply F2.ext <;> simp [Ref.conj, F2.conj, Ref.fneg] <;> grind

/-- The Cairo line (BnTower.lineAt) is the textbook line at P through
psi(T) with slope l w, times pa = 1/y_P. -/
theorem toK_lineAt (l : F2 Fp) (t : G2 Fp) (pa pb xP yP : Fp) (hpa : pa * yP = 1) (hpb : pb = -(xP * pa)) :
    U.toK (lineAt l t pa pb) = line (psi U U.w t) (U.emb l * U.w) (U.e xP) (U.e yP) * U.e pa := by
  have h1 := congrArg (fun a => U.emb (F2.ofF a)) hpa
  have h2 := congrArg (fun a => U.emb (F2.ofF a)) hpb
  simp only [ofF_mul, ofF_neg, ofF_one, U.emb_mul, U.emb_neg, U.emb_one] at h1 h2
  rw [U.toK_eq]
  simp only [lineAt, F12.line, psi, line, Emb.e, F2.one_eq, F2.zero_eq, F2.mul_eq, F2.sub_eq, U.emb_zero,
    U.emb_one, U.emb_mul, U.emb_sub]
  generalize U.emb (F2.ofF pa) = a at h1 h2 ⊢
  generalize U.emb (F2.ofF pb) = b at h1 h2 ⊢
  generalize U.emb (F2.ofF xP) = x at h1 h2 ⊢
  generalize U.emb (F2.ofF yP) = y at h1 h2 ⊢
  lin_comb (-1 : K) * h1, (U.emb l * U.w) * h2

/-- A doubling step, untwisted: f becomes f (or f^2) times the textbook
tangent line at psi(T) scaled by pa, and T becomes 2T. -/
theorem dbl_bridge (sq : Bool) (f : F12 Fp) (t : G2 Fp) (pa pb xP yP : Fp) (hpa : pa * yP = 1)
    (hpb : pb = -(xP * pa)) (hok : Ref.norm2 (Ref.add t.y t.y) ≠ 0) :
    U.toK (millerDbl sq f t pa pb).1 =
      (if sq then U.toK f * U.toK f else U.toK f) * (line (psi U U.w t) (tanSlope (psi U U.w t)) (U.e xP) (U.e yP) * U.e pa) ∧
    psi U U.w (millerDbl sq f t pa pb).2 = third (psi U U.w t) (psi U U.w t).X (tanSlope (psi U U.w t)) := by
  obtain ⟨hT, h2⟩ := BnTower.tangent_spec t hok
  obtain ⟨I, hI⟩ := BnTwist.f2_unit _ hok
  obtain ⟨b1, b2⟩ := tan_bridge U U.w (winv U) (w_winv U) t (Ref.tangent t).1 I hT hI
  have e1 : millerDbl sq f t pa pb =
      (mulLine (if sq then Ref.sq12 xi f else f) (Ref.tangent t).1 t pa pb, (Ref.tangent t).2) := rfl
  rw [e1, b1, b2]
  refine ⟨?_, by rw [h2]⟩
  dsimp only
  rw [mulLine_eq, U.toK_mul, toK_lineAt U _ t pa pb xP yP hpa hpb]
  cases sq
  · rfl
  · show U.toK (Ref.sq12 xi f) * _ = _
    rw [sq12_eq, U.toK_mul]
    rfl

/-- An addition step, untwisted: f times the textbook chord line through
psi(T) and psi(Q) scaled by pa, T becomes T + Q. -/
theorem add_bridge (f : F12 Fp) (t q : G2 Fp) (pa pb xP yP : Fp) (hpa : pa * yP = 1)
    (hpb : pb = -(xP * pa)) (hok : Ref.norm2 (Ref.sub q.x t.x) ≠ 0) :
    U.toK (millerAdd f t q pa pb).1 =
      U.toK f * (line (psi U U.w t) (chordSlope (psi U U.w t) (psi U U.w q)) (U.e xP) (U.e yP) * U.e pa) ∧
    psi U U.w (millerAdd f t q pa pb).2 = third (psi U U.w t) (psi U U.w q).X (chordSlope (psi U U.w t) (psi U U.w q)) := by
  obtain ⟨hC, h2⟩ := BnTower.chord_spec t q hok
  obtain ⟨I, hI⟩ := BnTwist.f2_unit _ hok
  obtain ⟨b1, b2⟩ := chord_bridge U U.w (winv U) (w_winv U) t q (Ref.chord t q).1 I hC hI
  have e1 : millerAdd f t q pa pb = (mulLine f (Ref.chord t q).1 t pa pb, (Ref.chord t q).2) := rfl
  rw [e1, b1, b2]
  refine ⟨?_, by rw [h2]⟩
  dsimp only
  rw [mulLine_eq, U.toK_mul, toK_lineAt U _ t pa pb xP yP hpa hpb]

/-! ## The Frobenius points -/

/-- The circuits' Frobenius constants. -/
abbrev Γ (i : Nat) : F2 Fp := BnTower.Γ i

/-- pi on untwisted coordinates: c w^k -> conj(c) gamma_k w^k (k = 2, 3),
the p-power map (with gamma_k = xi^(k (p - 1)/6), `BnTower.gamma_eq`). -/
def FrobHyp (pi : K → K) : Prop :=
  ∀ v : F2 Fp, pi (U.emb v * U.w ^ 2) = U.emb (F2.conj v * Γ 2) * U.w ^ 2 ∧
    pi (U.emb v * U.w ^ 3) = U.emb (F2.conj v * Γ 3) * U.w ^ 3

/-- pi on points. -/
def piE (pi : K → K) (A : EPt K) : EPt K := ⟨pi A.X, pi A.Y⟩

theorem frobPt_bridge (pi : K → K) (hpi : FrobHyp U pi) (q : G2 Fp) :
    psi U U.w (frobPt q) = piE pi (psi U U.w q) := by
  unfold frobPt piE psi
  dsimp only
  rw [(hpi q.x).1, (hpi q.y).2, ref_conj, ref_conj]
  rfl

theorem frobPts_bridge (pi : K → K) (hpi : FrobHyp U pi) (q : G2 Fp) :
    psi U U.w (frobPts q).1 = piE pi (psi U U.w q) ∧ psi U U.w (frobPts q).2 = eneg (piE pi (piE pi (psi U U.w q))) := by
  refine ⟨frobPt_bridge U pi hpi q, ?_⟩
  show psi U U.w ⟨(frobPt (frobPt q)).x, Ref.neg (frobPt (frobPt q)).y⟩ = _
  rw [ref_neg, psi_neg, frobPt_bridge U pi hpi, frobPt_bridge U pi hpi]

/-! ## The interleaved loop is the product of per-pair loops

Each Cairo pair carries its reference data (`Ctx`: the scale c = pa, x_P,
y_P, psi(q)) and state (f, T) of its own scaled textbook loop (`Rec`).
`Match` says the Cairo points are the untwisted reference points. One
doubling pass multiplies the shared f by every pair's line (`dblPass_spec`),
one addition pass likewise (`addPass_spec`), the Frobenius pass too
(`frobPass_spec`); so the shared f stays the product of the per-pair f's
(`millerDs_prod`). -/

/-- A pair's reference data: the line scale c, x_P, y_P, psi(q). -/
abbrev Ctx (K : Type) := K × K × K × EPt K
/-- Reference data and the state (f, T) of the pair's own loop. -/
abbrev Rec (K : Type) := Ctx K × (K × EPt K)

/-- The Cairo pair (q, nq, pa, pb) is built from P = (x_P, y_P) and q as
`pairing` does, and cx is its reference data. -/
def GoodC (pr : Pair (G2 Fp) Fp) (cx : Ctx K) : Prop :=
  ∃ xP yP : Fp, cx = (U.e pr.2.2.1, U.e xP, U.e yP, psi U U.w pr.1) ∧ pr.2.2.1 * yP = 1 ∧
    pr.2.2.2 = -(xP * pr.2.2.1) ∧ pr.2.1 = ⟨pr.1.x, -pr.1.y⟩

inductive Match (U : Emb bnP X K) : List (Pair (G2 Fp) Fp) → List (G2 Fp) → List (Rec K) → Prop
  | nil : Match U [] [] []
  | cons {pr : Pair (G2 Fp) Fp} {t : G2 Fp} {r : Rec K} {prs ts rs} :
      GoodC U pr r.1 → psi U U.w t = r.2.2 → Match U prs ts rs → Match U (pr :: prs) (t :: ts) (r :: rs)

/-- The doubling line of a pair, scaled. -/
def lnD (r : Rec K) : K := line r.2.2 (tanSlope r.2.2) r.1.2.1 r.1.2.2.1 * r.1.1
def recDbl (r : Rec K) : Rec K := (r.1, dblS r.1.1 r.1.2.1 r.1.2.2.1 r.2)
/-- The point a Cairo digit adds: q for 1, -q otherwise. -/
def addPt (d : Nat) (r : Rec K) : EPt K := if d = 1 then r.1.2.2.2 else eneg r.1.2.2.2
def lnA (d : Nat) (r : Rec K) : K := line r.2.2 (chordSlope r.2.2 (addPt d r)) r.1.2.1 r.1.2.2.1 * r.1.1
def recAdd (d : Nat) (r : Rec K) : Rec K := (r.1, addS r.1.1 r.1.2.1 r.1.2.2.1 (addPt d r) r.2)

theorem prodL_nil : prodL ([] : List K) = 1 := rfl

theorem dblPass_spec {prs : List (Pair (G2 Fp) Fp)} {ts : List (G2 Fp)} {rs : List (Rec K)}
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
    obtain ⟨q, nq, pa, pb⟩ := pr
    obtain ⟨⟨c, x, y, Q⟩, g, A⟩ := r
    obtain ⟨xP, yP, hcx, hpa, hpb, _⟩ := hg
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
      obtain ⟨b1, b2⟩ := dbl_bridge U true f t pa pb xP yP hpa hpb h1'
      have es : (specOps.dblSq f t pa pb).out = millerDbl true f t pa pb := rfl
      obtain ⟨i1, i2⟩ := ih 1 _ h2
      rw [es] at i1 i2
      refine ⟨?_, ?_⟩
      · show U.toK (dblPass specOps 1 (millerDbl true f t pa pb).1 prs ts).out.1 = _
        rw [i1, b1]
        simp only [Nat.one_ne_zero, false_and, ite_false, ite_true, ne_eq, reduceCtorEq, not_false_eq_true,
          and_self, List.map, prodL, lnD]
        ring_eq
      · exact .cons ⟨xP, yP, rfl, hpa, hpb, by assumption⟩ (by rw [es, b2]; rfl) i2
    · simp only [hi, ite_false] at hok ⊢
      obtain ⟨h1, h2, -⟩ := hok
      have h1' : Ref.norm2 (Ref.add t.y t.y) ≠ 0 := h1
      obtain ⟨b1, b2⟩ := dbl_bridge U false f t pa pb xP yP hpa hpb h1'
      have es : (specOps.dbl f t pa pb).out = millerDbl false f t pa pb := rfl
      obtain ⟨i1, i2⟩ := ih (i + 1) _ h2
      rw [es] at i1 i2
      refine ⟨?_, ?_⟩
      · show U.toK (dblPass specOps (i + 1) (millerDbl false f t pa pb).1 prs ts).out.1 = _
        rw [i1, b1]
        simp only [Nat.add_one_ne_zero, false_and, ite_false, List.map, prodL, lnD, Bool.false_eq_true]
        ring_eq
      · exact .cons ⟨xP, yP, rfl, hpa, hpb, by assumption⟩ (by rw [es, b2]; rfl) i2

theorem addPass_spec (d : Nat) {prs : List (Pair (G2 Fp) Fp)} {ts : List (G2 Fp)} {rs : List (Rec K)}
    (hm : Match U prs ts rs) : ∀ (f : F12 Fp), (addPass specOps d f prs ts).ok →
    U.toK (addPass specOps d f prs ts).out.1 = U.toK f * prodL (rs.map (lnA (K := K) d)) ∧
    Match U prs (addPass specOps d f prs ts).out.2 (rs.map (recAdd d)) := by
  induction hm with
  | nil =>
    intro f _
    refine ⟨?_, .nil⟩
    show U.toK f = _
    simp only [List.map, prodL_nil]
    ring_eq
  | @cons pr t r prs ts rs hg ht hm ih =>
    intro f hok
    obtain ⟨q, nq, pa, pb⟩ := pr
    obtain ⟨⟨c, x, y, Q⟩, g, A⟩ := r
    obtain ⟨xP, yP, hcx, hpa, hpb, hnq⟩ := hg
    simp only [Prod.mk.injEq] at hcx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcx
    dsimp only at ht hpa hpb hnq
    subst ht hnq
    simp only [addPass] at hok ⊢
    obtain ⟨h1, h2, -⟩ := hok
    have h1' : Ref.norm2 (Ref.sub (if d = 1 then q else ⟨q.x, -q.y⟩).x t.x) ≠ 0 := h1
    obtain ⟨b1, b2⟩ := add_bridge U f t (if d = 1 then q else ⟨q.x, -q.y⟩) pa pb xP yP hpa hpb h1'
    have hB : psi U U.w (if d = 1 then q else ⟨q.x, -q.y⟩) =
        addPt d ((U.e pa, U.e xP, U.e yP, psi U U.w q), g, psi U U.w t) := by
      unfold addPt
      dsimp only
      split
      · rfl
      · exact psi_neg U U.w q
    rw [hB] at b1 b2
    have es : (specOps.add f t (if d = 1 then q else ⟨q.x, -q.y⟩) pa pb).out =
        millerAdd f t (if d = 1 then q else ⟨q.x, -q.y⟩) pa pb := rfl
    obtain ⟨i1, i2⟩ := ih _ h2
    rw [es] at i1 i2
    refine ⟨?_, ?_⟩
    · show U.toK (addPass specOps d (millerAdd f t _ pa pb).1 prs ts).out.1 = _
      rw [i1, b1]
      simp only [List.map, prodL, lnA]
      ring_eq
    · exact .cons ⟨xP, yP, rfl, hpa, hpb, rfl⟩ (by rw [es, b2]; rfl) i2

/-- The two Frobenius lines of a pair: through T and pi(Q), then through
T + pi(Q) and -pi^2(Q). -/
def frobSt (pi : K → K) (r : Rec K) : K × EPt K :=
  addS r.1.1 r.1.2.1 r.1.2.2.1 (eneg (piE pi (piE pi r.1.2.2.2)))
    (addS r.1.1 r.1.2.1 r.1.2.2.1 (piE pi r.1.2.2.2) r.2)

/-- Their product (the state's f replaced by 1). -/
def lnF (pi : K → K) (r : Rec K) : K := (frobSt pi (r.1, (1, r.2.2))).1

theorem frobSt_fst (pi : K → K) (r : Rec K) : (frobSt pi r).1 = r.2.1 * lnF pi r := by
  unfold lnF frobSt addS
  dsimp only
  ring_eq

theorem frobPass_spec (pi : K → K) (hpi : FrobHyp U pi) {prs : List (Pair (G2 Fp) Fp)} {ts : List (G2 Fp)}
    {rs : List (Rec K)} (hm : Match U prs ts rs) : ∀ (f : F12 Fp), (frobPass specOps f prs ts).ok →
    U.toK (frobPass specOps f prs ts).out = U.toK f * prodL (rs.map (lnF pi)) := by
  induction hm with
  | nil =>
    intro f _
    show U.toK f = _
    simp only [List.map, prodL_nil]
    ring_eq
  | @cons pr t r prs ts rs hg ht hm ih =>
    intro f hok
    obtain ⟨q, nq, pa, pb⟩ := pr
    obtain ⟨⟨c, x, y, Q⟩, g, A⟩ := r
    obtain ⟨xP, yP, hcx, hpa, hpb, hnq⟩ := hg
    simp only [Prod.mk.injEq] at hcx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcx
    dsimp only at ht hpa hpb hnq
    subst ht hnq
    simp only [frobPass] at hok ⊢
    obtain ⟨-, h2, h3, h4⟩ := hok
    have e0 : (specOps.frobPts q).out = frobPts q := rfl
    rw [e0] at h2 h3 h4
    obtain ⟨fb1, fb2⟩ := frobPts_bridge U pi hpi q
    have h2' : Ref.norm2 (Ref.sub (frobPts q).1.x t.x) ≠ 0 := h2
    obtain ⟨b1, b2⟩ := add_bridge U f t (frobPts q).1 pa pb xP yP hpa hpb h2'
    have es1 : (specOps.add f t (frobPts q).1 pa pb).out = millerAdd f t (frobPts q).1 pa pb := rfl
    rw [es1] at h3 h4
    have h3' : Ref.norm2 (Ref.sub (frobPts q).2.x (millerAdd f t (frobPts q).1 pa pb).2.x) ≠ 0 := h3
    obtain ⟨c1, c2⟩ := add_bridge U (millerAdd f t (frobPts q).1 pa pb).1 (millerAdd f t (frobPts q).1 pa pb).2
      (frobPts q).2 pa pb xP yP hpa hpb h3'
    have es2 : (specOps.add (millerAdd f t (frobPts q).1 pa pb).1 (millerAdd f t (frobPts q).1 pa pb).2
        (frobPts q).2 pa pb).out =
        millerAdd (millerAdd f t (frobPts q).1 pa pb).1 (millerAdd f t (frobPts q).1 pa pb).2 (frobPts q).2 pa pb :=
      rfl
    rw [es2] at h4
    have i1 := ih _ h4
    show U.toK (frobPass specOps (millerAdd (millerAdd f t (frobPts q).1 pa pb).1
      (millerAdd f t (frobPts q).1 pa pb).2 (frobPts q).2 pa pb).1 prs ts).out = _
    rw [i1, c1, b2, b1, fb1, fb2]
    simp only [List.map, prodL, lnF, frobSt, addS]
    ring_eq

/-- One Cairo digit on a pair's reference state. -/
def recDigit (r : Rec K) (d : Nat) : Rec K := if d ≠ 0 then recAdd d (recDbl r) else recDbl r

theorem recDbl_fst (r : Rec K) : (recDbl r).2.1 = r.2.1 * r.2.1 * lnD r := rfl
theorem recAdd_fst (d : Nat) (r : Rec K) : (recAdd d r).2.1 = r.2.1 * lnA d r := rfl

theorem map_fst_recDbl (rs : List (Rec K)) :
    prodL ((rs.map recDbl).map (fun r => r.2.1)) =
      prodL (rs.map (fun r => r.2.1)) * prodL (rs.map (fun r => r.2.1)) * prodL (rs.map lnD) := by
  rw [prodL_sq_mul, List.map_map]
  rfl

theorem map_fst_recAdd (d : Nat) (rs : List (Rec K)) :
    prodL ((rs.map (recAdd d)).map (fun r => r.2.1)) =
      prodL (rs.map (fun r => r.2.1)) * prodL (rs.map (lnA d)) := by
  rw [prodL_mul, List.map_map]
  rfl

theorem step_spec (d : Nat) {prs : List (Pair (G2 Fp) Fp)} {ts : List (G2 Fp)} {rs : List (Rec K)}
    (hm : Match U prs ts rs) (f : F12 Fp) (hf : U.toK f = prodL (rs.map (fun r => r.2.1)))
    (hok : (step specOps prs (f, ts) d).ok) :
    U.toK (step specOps prs (f, ts) d).out.1 = prodL ((rs.map (fun r => recDigit r d)).map (fun r => r.2.1)) ∧
    Match U prs (step specOps prs (f, ts) d).out.2 (rs.map (fun r => recDigit r d)) := by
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
  by_cases hd : d = 0
  · subst hd
    simp only [ne_eq, not_true_eq_false, ite_false, recDigit] at h2 ⊢
    exact ⟨hD, D2⟩
  · simp only [ne_eq, hd, not_false_eq_true, ite_true, recDigit] at h2 ⊢
    obtain ⟨A1, A2⟩ := addPass_spec U d D2 _ h2
    rw [List.map_map] at A2
    refine ⟨?_, A2⟩
    show U.toK (addPass specOps d (dblPass specOps 0 f prs ts).out.1 prs (dblPass specOps 0 f prs ts).out.2).out.1 = _
    rw [A1, hD, ← map_fst_recAdd]
    simp only [List.map_map]
    rfl

theorem loop_spec {prs : List (Pair (G2 Fp) Fp)} : ∀ (ds : List Nat) (f : F12 Fp) (ts : List (G2 Fp))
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

/-- The loop over any digits, then the Frobenius pass, as `miller`. -/
def millerDs (prs : List (Pair (G2 Fp) Fp)) (ds : List Nat) : Circ (F12 Fp) :=
  Circ.mk ((ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).ok ∧
      (frobPass specOps (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.1 prs
        (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.2).ok)
    (frobPass specOps (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.1 prs
        (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.2).out

theorem miller_ds (prs : List (Pair (G2 Fp) Fp)) : miller specOps prs = millerDs prs ateNaf := rfl

theorem millerDs_prod (pi : K → K) (hpi : FrobHyp U pi) {prs : List (Pair (G2 Fp) Fp)} {cxs : List (Ctx K)}
    (ds : List Nat) (hm : Match U prs (prs.map (fun pr => pr.1)) (cxs.map rec0)) (hok : (millerDs prs ds).ok) :
    U.toK (millerDs prs ds).out = prodL (cxs.map (fun cx => (frobSt pi (ds.foldl recDigit (rec0 cx))).1)) := by
  obtain ⟨h1, h2⟩ := hok
  have hf : U.toK specOps.one = prodL ((cxs.map rec0).map (fun r => r.2.1)) := by
    rw [List.map_map]
    exact (toK_one U).trans (prodL_one cxs).symm
  obtain ⟨L1, L2⟩ := loop_spec U ds _ _ _ hm hf h1
  have F := frobPass_spec U pi hpi L2 _ h2
  show U.toK (frobPass specOps (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.1
    prs (ds.foldlM (step specOps prs) (specOps.one, prs.map (fun pr => pr.1))).out.2).out = _
  rw [F, L1, prodL_mul]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro cx _
  exact (frobSt_fst pi _).symm

theorem recDigit_eq (cx : Ctx K) (st : K × EPt K) (d : Nat) :
    recDigit (cx, st) d = (cx, digitS cx.1 cx.2.1 cx.2.2.1 cx.2.2.2 st (dec d)) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | d + 2 =>
    have h0 : (d + 2 ≠ 0) = True := by simp
    have h1 : (d + 2 = 1) = False := by simp
    simp only [recDigit, h0, ite_true, recAdd, recDbl, addPt, h1, ite_false, digitS, dec,
      show ((-1 : Int) = 1) = False by decide]

theorem foldl_recDigit (cx : Ctx K) : ∀ (ds : List Nat) (st : K × EPt K),
    ds.foldl recDigit (cx, st) = (cx, (ds.map dec).foldl (digitS cx.1 cx.2.1 cx.2.2.1 cx.2.2.2) st)
  | [], _ => rfl
  | d :: ds, st => by
    simp only [List.foldl_cons, List.map_cons]
    rw [recDigit_eq]
    exact foldl_recDigit cx ds _

/-- Algorithm 1 at P = (x, y) for Q, in K: the loop over the NAF digits of
6u + 2, then the lines through T and pi(Q), T + pi(Q) and -pi^2(Q). -/
def refMillerK (pi : K → K) (x y : K) (Q : EPt K) : K :=
  (addS 1 x y (eneg (piE pi (piE pi Q))) (addS 1 x y (piE pi Q) (loop ateDigits x y Q))).1

/-- The reference Miller value of P = (xP, yP) and the twist point q. -/
def refMiller (pi : K → K) (xP yP : Fp) (q : G2 Fp) : K := refMillerK pi (U.e xP) (U.e yP) (psi U U.w q)

/-- A pair's scaled loop is the reference times c^(E + 2). -/
theorem pair_value (pi : K → K) (cx : Ctx K) :
    (frobSt pi (ateNaf.foldl recDigit (rec0 cx))).1 =
      refMillerK pi cx.2.1 cx.2.2.1 cx.2.2.2 * cx.1 ^ (lineExp ateDigits + 2) := by
  unfold rec0
  rw [foldl_recDigit, ateNaf_digits]
  show (frobSt pi (cx, loopS cx.1 ateDigits cx.2.1 cx.2.2.1 cx.2.2.2)).1 = _
  rw [loopS_scale]
  unfold refMillerK frobSt addS
  dsimp only
  rw [Semiring.pow_add, Semiring.pow_two]
  generalize cx.1 ^ lineExp ateDigits = P
  generalize loop ateDigits cx.2.1 cx.2.2.1 cx.2.2.2 = L
  ring_eq

/-! ## The pairs `pairing` builds -/

/-- The pair built from (x_P, y_P, q): (q, -q, 1/y_P, -x_P/y_P). -/
def pairOf (i : Fp × Fp × G2 Fp) : Pair (G2 Fp) Fp :=
  (i.2.2, ⟨i.2.2.x, Ref.neg i.2.2.y⟩, inv i.2.1, Ref.fneg (i.1 * inv i.2.1))

theorem prepPair_eq (prep : Fp → Fp → Circ (Fp × Fp)) (neg : F2 Fp → Circ (F2 Fp)) (xP yP : Fp) (q : G2 Fp) :
    prepPair prep neg xP yP q =
      ⟨(prep xP yP).ok ∧ (neg q.y).ok ∧ True, (q, ⟨q.x, (neg q.y).out⟩, (prep xP yP).out.1, (prep xP yP).out.2)⟩ :=
  rfl

theorem cairoPair_eq (xP yP : Fp) (q : G2 Fp) : cairoPair xP yP q = prepPair miller_prep f2_neg xP yP q := rfl

theorem cairoPair_out (xP yP : Fp) (q : G2 Fp) : (cairoPair xP yP q).out = pairOf (xP, yP, q) := by
  rw [cairoPair_eq, prepPair_eq]
  dsimp only
  rw [f2_neg_ref, miller_prep_ref]
  unfold pairOf
  dsimp only

theorem cairoPair_ok (xP yP : Fp) (q : G2 Fp) (h : (cairoPair xP yP q).ok) : yP ≠ 0 := by
  rw [cairoPair_eq, prepPair_eq] at h
  have h1 := h.1
  rw [miller_prep_ok] at h1
  exact h1

theorem mapA_pairs : ∀ ins : List (Fp × Fp × G2 Fp),
    (mapA (fun i => cairoPair i.1 i.2.1 i.2.2) ins).out = ins.map pairOf ∧
    ((mapA (fun i => cairoPair i.1 i.2.1 i.2.2) ins).ok → ∀ i ∈ ins, i.2.1 ≠ 0)
  | [] => ⟨rfl, fun _ i hi => nomatch hi⟩
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := mapA_pairs l
    refine ⟨?_, ?_⟩
    · show (cairoPair a.1 a.2.1 a.2.2).out :: (mapA (fun i => cairoPair i.1 i.2.1 i.2.2) l).out = _
      rw [ih1, cairoPair_out]
      rfl
    · intro h i hi
      obtain ⟨h1, h2, -⟩ := h
      rcases List.mem_cons.mp hi with e | e
      · subst e
        exact cairoPair_ok _ _ _ h1
      · exact ih2 h2 i e

/-- A pair's reference data. -/
def ctxOf (i : Fp × Fp × G2 Fp) : Ctx K := (U.e (inv i.2.1), U.e i.1, U.e i.2.1, psi U U.w i.2.2)

theorem fneg_neg {n : Nat} [NeZero n] (a : Fin n) : Ref.fneg a = -a := by
  have h : (cst 0 : Fin n) = 0 := rfl
  simp only [Ref.fneg, h]
  ring_eq

theorem match_pairs : ∀ ins : List (Fp × Fp × G2 Fp), (∀ i ∈ ins, i.2.1 ≠ 0) →
    Match U (ins.map pairOf) ((ins.map pairOf).map (fun pr => pr.1)) ((ins.map (ctxOf U)).map rec0)
  | [], _ => .nil
  | a :: l, h => by
    have hne := h a List.mem_cons_self
    refine .cons ⟨a.1, a.2.1, ?_, ?_, ?_, ?_⟩ ?_ (match_pairs l (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    · simp only [rec0, ctxOf, pairOf]
    · simp only [pairOf]
      have := BnTower.inv_mul a.2.1 hne
      lin_comb this
    · simp only [pairOf]
      exact fneg_neg _
    · simp only [pairOf, ref_neg]
    · simp only [rec0, ctxOf, pairOf]

theorem scale_cancel (r a b : K) (E : Nat) (h : a * b = 1) : r * a ^ E * b ^ E = r := by
  have hp : a ^ E * b ^ E = 1 := by rw [← mul_pow', h, Semiring.one_pow]
  generalize a ^ E = A at hp ⊢
  generalize b ^ E = B at hp ⊢
  lin_comb r * hp

/-- The bn254 Miller loop: if the Cairo `miller` succeeds on the pairs
`pairing` builds from inputs (x_P, y_P, Q), its value times
prod y_P^(E + 2) is the product of the textbook Miller values (Aranha et
al., Algorithm 1). E + 2 = `lineExp ateDigits + 2` = 48605820576967836841. -/
theorem miller_eq_ref (pi : K → K) (hpi : FrobHyp U pi) (ins : List (Fp × Fp × G2 Fp))
    (h : (cairoMillerOf ins).ok) :
    U.toK (cairoMillerOf ins).out * prodL (ins.map (fun i => U.e i.2.1 ^ (lineExp ateDigits + 2))) =
      prodL (ins.map (fun i => refMiller U pi i.1 i.2.1 i.2.2)) := by
  obtain ⟨hp, hm⟩ := h
  obtain ⟨eo, eok⟩ := mapA_pairs ins
  have hy := eok hp
  rw [eo] at hm
  obtain ⟨s1, s2⟩ := cairo_spec _ hm
  have hv : (cairoMillerOf ins).out = (cairoMiller (ins.map pairOf)).out := by
    show (cairoMiller (mapA (fun i => cairoPair i.1 i.2.1 i.2.2) ins).out).out = _
    rw [eo]
  rw [miller_ds] at s1 s2
  rw [hv, s2, millerDs_prod U pi hpi ateNaf (match_pairs U ins hy) s1, List.map_map, prodL_mul]
  apply congrArg prodL
  apply List.map_congr_left
  intro i hi
  show (frobSt pi (ateNaf.foldl recDigit (rec0 (ctxOf U i)))).1 * U.e i.2.1 ^ (lineExp ateDigits + 2) =
    refMillerK pi (U.e i.1) (U.e i.2.1) (psi U U.w i.2.2)
  rw [pair_value]
  have hu : U.e (inv i.2.1) * U.e i.2.1 = 1 := by
    have := BnTower.inv_mul i.2.1 (hy i hi)
    unfold Emb.e
    rw [← U.emb_mul, ← ofF_mul, show inv i.2.1 * i.2.1 = i.2.1 * inv i.2.1 by ring_eq, this, ofF_one, U.emb_one]
  exact scale_cancel _ _ _ _ hu

/-- The bn254 group order r. -/
def bnR : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- r divides p^12 - 1, and p - 1 divides the final exponent (p^12 - 1)/r: the
factor prod y_P^-(E + 2), in Fp^*, is sent to 1 by the final exponentiation
(Fermat: a^(p - 1) = 1). -/
theorem fp_killed : (bnP ^ 12 - 1) % bnR = 0 ∧ ((bnP ^ 12 - 1) / bnR) % (bnP - 1) = 0 := by decide

end

end Hyperdrive.PrecompileProof.MillerBnRef
