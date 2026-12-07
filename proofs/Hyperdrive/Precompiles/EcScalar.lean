import Hyperdrive.Precompiles.EcGroup
import Hyperdrive.Precompiles.BnTower
import Hyperdrive.Precompiles.Guards

/-!
# Scalar multiplication: ecMul's window loop computes s P

`smul p n` is n p = p + ... + p in the affine group law (EcGroup.lean);
`smul_add`: (m + n) p = m p + n p, given associativity (`EcGroup.Assoc`,
a hypothesis: see EcGroup.lean).

`Bn.g1smul_eq`: the window loop of `g1_smul` (rt/pairing.cairo, behind
ecMul 0x07), transcribed here 1:1 (`Bn.run`: the table [p, p, 2p, ...,
15p] built with `g1_dbl` and 13 `g1_add`, then one `g1_dbl4` or
`g1_dbl4_add` per base-16 digit of s mod r, most significant first),
returns the affine point (s mod r) P whenever its circuits succeed (`ok`:
no inverse of zero, the case the Cairo `unwrap`s), for P on y^2 = x^3 + 3.
The circuits are the tangent and chord of `add` (`g1_dbl_add`,
`g1_add_add`); the loop's multiples are Guards.lean's schedule
(`schedule_eq`).
-/

namespace Hyperdrive.PrecompileProof.EcGroup

open Lean.Grind

variable {α : Type} [CommRing α] [DecidableEq α]

/-- n p = p + ... + p (n times), 0 p = O. -/
def smul (F : Fld α) (a : α) (p : Pt α) : Nat → Pt α
  | 0 => .O
  | n + 1 => add F a (smul F a p n) p

theorem smul_on (F : Fld α) (a b : α) (p : Pt α) (hp : OnC a b p) : ∀ n, OnC a b (smul F a p n)
  | 0 => trivial
  | n + 1 => add_on F a b _ _ (smul_on F a b p hp n) hp

theorem smul_add (F : Fld α) (a b : α) (hA : Assoc F a b)
    (p : Pt α) (hp : OnC a b p) (m : Nat) : ∀ n, smul F a p (m + n) = add F a (smul F a p m) (smul F a p n)
  | 0 => by simp [smul]
  | n + 1 => by
    rw [← Nat.add_assoc]
    show add F a (smul F a p (m + n)) p = add F a (smul F a p m) (add F a (smul F a p n) p)
    rw [smul_add F a b hA p hp m n,
      hA _ _ _ (smul_on F a b p hp m) (smul_on F a b p hp n) hp]

theorem smul_one (F : Fld α) (a : α) (p : Pt α) : smul F a p 1 = p := by
  simp [smul]

end Hyperdrive.PrecompileProof.EcGroup

namespace Hyperdrive.PrecompileProof.EcScalar

open Hyperdrive.PrecompileProof
open Lean.Grind EcGroup Circuit

/-- `Fin n` with n prime is a field. -/
noncomputable abbrev fld {n : Nat} [NeZero n] (hp : Prime.IsPrime n) : Fld (Fin n) where
  inv := Circuit.inv
  mul_inv z hz := Circuit.mul_inv hp z hz
  one_ne := by
    intro h
    have := congrArg Fin.val h
    have h2 := hp.two_le
    change 1 % n = 0 % n at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
    omega

namespace Bn

open Circuits.Bn254 BnRef BnTower Circuit

noncomputable section

abbrev F : Fld Fp := fld bnP_prime

/-- The curve y^2 = x^3 + 3 as `OnC 0 3`. -/
abbrev On (x y : Fp) : Prop := OnC (0 : Fp) 3 (.P x y)


/-- `g1_dbl` is the tangent of `add` (when it succeeds). -/
theorem g1_dbl_add (x y : Fp) (h : (g1_dbl x y).ok) :
    add F 0 (.P x y) (.P x y) = .P (g1_dbl x y).out.1 (g1_dbl x y).out.2 := by
  obtain ⟨l, hl, ho⟩ := g1_dbl_eq x y h
  rw [g1_dbl_ok] at h
  rw [ho, add_dbl_of F 0 h (l := l) (by unfold Tower.Tangent1 at hl; lin_comb hl)]
  rfl

/-- `g1_add` is the chord of `add` (when it succeeds). -/
theorem g1_add_add (x y qx qy : Fp) (h : (g1_add x y qx qy).ok) :
    add F 0 (.P x y) (.P qx qy) = .P (g1_add x y qx qy).out.1 (g1_add x y qx qy).out.2 := by
  obtain ⟨l, hl, ho⟩ := g1_add_eq x y qx qy h
  rw [g1_add_ok] at h
  have e : ¬ x = qx := fun e => h (by subst e; ring_eq)
  rw [ho, add_chord_of F 0 e hl]
  rfl

/-- `g1_dbl4_add` succeeds when its four doublings and its chord do. -/
theorem g1_dbl4_add_ok (x y qx qy : Fp) (h : (g1_dbl4_add x y qx qy).ok) :
    (g1_dbl4 x y).ok ∧ (g1_add (g1_dbl4 x y).out.1 (g1_dbl4 x y).out.2 qx qy).ok := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨⟨a, b, c, d⟩, e⟩

/-- One doubling of a multiple k P gives (k + k) P. -/
theorem dbl1_smul (hA : EcGroup.Assoc F 0 3) (G : EcGroup.Pt Fp) (hP : OnC 0 3 G) (p : Fp × Fp) (k : Nat)
    (hp : EcGroup.Pt.P p.1 p.2 = smul F 0 G k) (h : (dbl1 p).ok) :
    EcGroup.Pt.P (dbl1 p).out.1 (dbl1 p).out.2 = smul F 0 G (k + k) := by
  show EcGroup.Pt.P (g1_dbl p.1 p.2).out.1 (g1_dbl p.1 p.2).out.2 = _
  rw [← g1_dbl_add p.1 p.2 h, hp, smul_add F 0 3 hA G hP]

theorem dbl4_smul (hA : EcGroup.Assoc F 0 3) (G : EcGroup.Pt Fp) (hP : OnC 0 3 G) (x y : Fp) (k : Nat)
    (hp : EcGroup.Pt.P x y = smul F 0 G k) (h : (g1_dbl4 x y).ok) :
    EcGroup.Pt.P (g1_dbl4 x y).out.1 (g1_dbl4 x y).out.2 = smul F 0 G (16 * k) := by
  obtain ⟨eo, ek⟩ := g1_dbl4_comp x y
  rw [ek] at h
  obtain ⟨h1, h2', h3', h4⟩ := h
  have s1 := dbl1_smul hA G hP (x, y) k hp h1
  have s2 := dbl1_smul hA G hP _ _ s1 h2'
  have s3 := dbl1_smul hA G hP _ _ s2 h3'
  have s4 := dbl1_smul hA G hP _ _ s3 h4
  rw [eo, s4]
  congr 1
  omega

theorem dbl4_add_smul (hA : EcGroup.Assoc F 0 3) (G : EcGroup.Pt Fp) (hP : OnC 0 3 G) (x y : Fp) (q : Fp × Fp) (k d : Nat)
    (hp : EcGroup.Pt.P x y = smul F 0 G k) (hq : EcGroup.Pt.P q.1 q.2 = smul F 0 G d) (h : (g1_dbl4_add x y q.1 q.2).ok) :
    EcGroup.Pt.P (g1_dbl4_add x y q.1 q.2).out.1 (g1_dbl4_add x y q.1 q.2).out.2 = smul F 0 G (16 * k + d) := by
  obtain ⟨h4, ha⟩ := g1_dbl4_add_ok _ _ _ _ h
  rw [g1_dbl4_add_comp, ← g1_add_add _ _ _ _ ha, dbl4_smul hA G hP x y k hp h4, hq,
    smul_add F 0 3 hA G hP]

/-! ## The window loop of `g1_smul`, transcribed -/

/-- The table: [p, p, g1_dbl(p)], then `table.append(g1_add(table[j - 1], p))`
for j = 3 .. n + 2. Its `ok`: every circuit succeeded. -/
def tab (x y : Fp) : Nat → Circ (List (Fp × Fp))
  | 0 => ⟨(g1_dbl x y).ok, [(x, y), (x, y), (g1_dbl x y).out]⟩
  | n + 1 =>
    let t := tab x y n
    let l := t.out.getD (n + 2) (0, 0)
    ⟨t.ok ∧ (g1_add l.1 l.2 x y).ok, t.out ++ [(g1_add l.1 l.2 x y).out]⟩

/-- One window: nothing yet and digit 0 stays nothing; nothing and digit d
takes table[d]; otherwise four doublings, then (d != 0) the chord with
table[d]. -/
def step (t : List (Fp × Fp)) (acc : Circ (Option (Fp × Fp))) (d : Nat) : Circ (Option (Fp × Fp)) :=
  match acc.out with
  | none => if d = 0 then ⟨acc.ok, none⟩ else ⟨acc.ok, some (t.getD d (0, 0))⟩
  | some (tx, ty) =>
    if d = 0 then ⟨acc.ok ∧ (g1_dbl4 tx ty).ok, some (g1_dbl4 tx ty).out⟩
    else
      let q := t.getD d (0, 0)
      ⟨acc.ok ∧ (g1_dbl4_add tx ty q.1 q.2).ok, some (g1_dbl4_add tx ty q.1 q.2).out⟩

/-- `g1_smul(x, y, s)` with s mod r != 0: the table (13 appends: 16
entries), then one window per base-16 digit of s mod r, most significant
first (`Guards.Rt.nibbles`); `acc.unwrap()` is the result. -/
def run (x y : Fp) (s : Nat) : Circ (Fp × Fp) :=
  let t := tab x y 13
  let acc := (Guards.Rt.nibbles (s % Guards.R)).foldl (step t.out) ⟨t.ok, none⟩
  ⟨acc.ok, acc.out.getD (0, 0)⟩

theorem tab_spec (x y : Fp) (hP : On x y) : ∀ n, (tab x y n).ok →
    (tab x y n).out.length = n + 3 ∧
    ∀ j, 0 < j → j < n + 3 → EcGroup.Pt.P ((tab x y n).out.getD j (0, 0)).1 ((tab x y n).out.getD j (0, 0)).2 = smul F 0 (.P x y) j
  | 0, h => by
    refine ⟨rfl, fun j h0 hj => ?_⟩
    obtain _ | _ | _ | j := j
    · omega
    · show EcGroup.Pt.P x y = _
      simp [smul]
    · show EcGroup.Pt.P (g1_dbl x y).out.1 (g1_dbl x y).out.2 = _
      rw [← g1_dbl_add x y h]
      simp [smul]
    · omega
  | n + 1, h => by
    obtain ⟨h0, ha⟩ := h
    obtain ⟨hl, hj⟩ := tab_spec x y hP n h0
    refine ⟨by simp [tab, hl], fun j j0 jl => ?_⟩
    simp only [tab]
    by_cases e : j < n + 3
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hj j j0 e
    · have ej : j = n + 3 := by omega
      subst ej
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [← g1_add_add _ _ _ _ ha, hj (n + 2) (by omega) (by omega)]
      rfl

/-- The accumulator and Guards' schedule state: nothing and nothing, or the
point and its multiple. -/
def Rel (G : EcGroup.Pt Fp) : Option (Fp × Fp) → Option Nat → Prop
  | none, none => True
  | some p, some k => EcGroup.Pt.P p.1 p.2 = smul F 0 G k
  | _, _ => False

theorem step_ok (t : List (Fp × Fp)) (acc : Circ (Option (Fp × Fp))) (d : Nat) :
    (step t acc d).ok → acc.ok := by
  unfold step
  split
  · split <;> exact id
  · split
    · exact And.left
    · exact And.left

theorem fold_ok (t : List (Fp × Fp)) : ∀ (ds : List Nat) (acc : Circ (Option (Fp × Fp))),
    (ds.foldl (step t) acc).ok → acc.ok
  | [], _, h => h
  | d :: ds, acc, h => step_ok t acc d (fold_ok t ds _ h)

theorem step_rel (hA : EcGroup.Assoc F 0 3) (G : EcGroup.Pt Fp) (hP : OnC 0 3 G) (t : List (Fp × Fp))
    (ht : ∀ d, 0 < d → d < 16 → EcGroup.Pt.P (t.getD d (0, 0)).1 (t.getD d (0, 0)).2 = smul F 0 G d)
    (acc : Circ (Option (Fp × Fp))) (st : Option Nat) (d : Nat) (hd : d < 16)
    (hr : Rel G acc.out st) (h : (step t acc d).ok) : Rel G (step t acc d).out (Guards.stepM st d) := by
  revert h
  unfold step
  split
  · rename_i e
    rw [e] at hr
    cases st with
    | some k => exact hr.elim
    | none =>
      intro _
      by_cases d0 : d = 0
      · simp only [d0, ite_true, Guards.stepM]; trivial
      · simp only [d0, ite_false, Guards.stepM]
        exact ht d (by omega) hd
  · rename_i tx ty e
    rw [e] at hr
    cases st with
    | none => exact hr.elim
    | some k =>
      by_cases d0 : d = 0
      · simp only [d0, ite_true, Guards.stepM]
        intro h
        show EcGroup.Pt.P _ _ = _
        rw [dbl4_smul hA G hP tx ty k hr h.2, Nat.add_zero]
      · simp only [d0, ite_false, Guards.stepM]
        intro h
        exact dbl4_add_smul hA G hP tx ty _ k d hr (ht d (by omega) hd) h.2

theorem fold_rel (hA : EcGroup.Assoc F 0 3) (G : EcGroup.Pt Fp) (hP : OnC 0 3 G) (t : List (Fp × Fp))
    (ht : ∀ d, 0 < d → d < 16 → EcGroup.Pt.P (t.getD d (0, 0)).1 (t.getD d (0, 0)).2 = smul F 0 G d) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < 16) → ∀ (acc : Circ (Option (Fp × Fp))) (st : Option Nat),
    Rel G acc.out st → (ds.foldl (step t) acc).ok → Rel G (ds.foldl (step t) acc).out (ds.foldl Guards.stepM st)
  | [], _, _, _, hr, _ => hr
  | d :: ds, hds, acc, st, hr, h =>
    fold_rel hA G hP t ht ds (fun e he => hds e (List.mem_cons_of_mem _ he)) _ _
      (step_rel hA G hP t ht acc st d (hds d (List.mem_cons_self ..)) hr (fold_ok t ds _ h)) h

/-- `g1_smul` computes (s mod r) P: when its circuits succeed (no inverse
of zero), for P on y^2 = x^3 + 3 and s mod r != 0, the result is the
affine point (s mod r) P of the group law. -/
theorem g1smul_eq (hA : EcGroup.Assoc F 0 3) (x y : Fp) (hP : On x y) (s : Nat) (hs : s % Guards.R ≠ 0) (h : (run x y s).ok) :
    EcGroup.Pt.P (run x y s).out.1 (run x y s).out.2 = smul F 0 (.P x y) (s % Guards.R) := by
  have hl : s % Guards.R < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hdig := (Guards.nibbles_eq _ hl).2.1
  have h0 := fold_ok _ _ _ h
  obtain ⟨_, ht⟩ := tab_spec x y hP 13 h0
  have r := fold_rel hA (.P x y) hP _ (fun d d0 d16 => ht d d0 (by omega)) _ hdig ⟨(tab x y 13).ok, none⟩ none trivial h
  rw [Guards.schedule_eq s hs] at r
  simp only [run]
  revert r
  generalize ((Guards.Rt.nibbles (s % Guards.R)).foldl (step (tab x y 13).out) ⟨(tab x y 13).ok, none⟩).out = o
  cases o with
  | none => intro r; exact r.elim
  | some p => intro r; exact r

end

end Bn

end Hyperdrive.PrecompileProof.EcScalar
