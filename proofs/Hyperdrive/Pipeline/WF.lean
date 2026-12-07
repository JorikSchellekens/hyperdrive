import Hyperdrive.Pipeline.Fold
import Hyperdrive.Pipeline.MemFwd
import Hyperdrive.Pipeline.Scratch

/-!
# Well-formedness, checked (`crates/hd-lower/src/wf.rs`)

Folding and forwarding need Yul's scoping (reads and assignments of
variables in scope, no shadowing) and no user function named like a
builtin they treat specially; dead scratch store elimination needs the
latter and a free memory pointer setup that calls no user function. These
are decidable. `scopedB`, `namesB` and `ScratchProof.fpOK` are the checks,
transcribed by wf.rs, and this file proves they imply each pass's
hypothesis:

- `scopedB_fold`: `scopedB` implies `Scoped` (Fold.lean).
- `wfB_foldOK`: `wfB` implies `FoldOK` (scoping and no function named like
  a folded builtin).
- `wfB_memfwd`: `wfB` implies `MemFwd.WF`.
- `scratchB_wf`: `scratchB` implies `ScratchProof.WF`.

hyperdrive runs `wfB` and distinct function names on the parsed Yul of
every object and fails the build if they do not hold (solc's output is
well scoped, and Yul reserves builtin names), and runs each check again
before its pass (Passes.lean `foldG`, `memfwdG`, `scratchG`), skipping the
pass when it fails, so no well-formedness hypothesis remains.
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive

/-! ## The checks -/

mutual
def scE (Γ : List Name) : Expr → Bool
  | .lit _ => true
  | .var x => Γ.contains x
  | .call _ args => scEs Γ args
def scEs (Γ : List Name) : List Expr → Bool
  | [] => true
  | e :: es => scE Γ e && scEs Γ es
end

def scO (Γ : List Name) : Option Expr → Bool
  | none => true
  | some e => scE Γ e

mutual
/-- `ScS` as a check. -/
def scS (Γ : List Name) : Stmt → Bool
  | .block ss => scL Γ ss
  | .letv xs e => xs.all (fun x => !Γ.contains x) && scO Γ e
  | .assign xs e => xs.all (fun x => Γ.contains x) && scE Γ e
  | .expr e => scE Γ e
  | .if_ c b => scE Γ c && scL Γ b
  | .switch e cs d => scE Γ e && scCases Γ cs && scOpt Γ d
  | .for_ i c p b => scL Γ i && scE (Γ ++ declL i) c && scL (Γ ++ declL i) p && scL (Γ ++ declL i) b
  | .loop_ c p b => scE Γ c && scL Γ p && scL Γ b
  | .brk => true
  | .cont => true
  | .leave => true
def scL (Γ : List Name) : List Stmt → Bool
  | [] => true
  | s :: ss => scS Γ s && scL (Γ ++ declS s) ss
def scCases (Γ : List Name) : List (Word × List Stmt) → Bool
  | [] => true
  | (_, b) :: cs => scL Γ b && scCases Γ cs
def scOpt (Γ : List Name) : Option (List Stmt) → Bool
  | none => true
  | some b => scL Γ b
end

/-- The code from no variables, every function body from its parameters and
return variables. -/
def scopedB (p : Program) : Bool :=
  scL [] p.code && p.fns.all fun q => scL (q.2.params ++ q.2.rets) q.2.body

/-- Builtin names the passes treat specially: the folded ones, those
forwarding reads or rewrites, and `pop`. -/
def builtinNames : List Name :=
  ["add", "sub", "mul", "div", "mod", "exp", "not", "iszero", "lt", "gt", "eq", "and", "or", "xor",
    "shl", "shr", "byte"] ++ MemFwd.reserved ++ ["pop"]

/-- No user function has one of those names. -/
def namesB (p : Program) : Bool := p.fns.all fun q => !builtinNames.contains q.1

/-- What folding and forwarding check. -/
def wfB (p : Program) : Bool := scopedB p && namesB p

/-- What scratch elimination checks. -/
def scratchB (p : Program) : Bool := namesB p && ScratchProof.fpOK p p.code

/-! ## Soundness -/

mutual
theorem scE_vars (Γ : List Name) : ∀ (e : Expr), scE Γ e = true → ScE Γ e ∧ ∀ x ∈ MemFwd.varsE e, x ∈ Γ
  | .lit _, _ => ⟨trivial, fun x hx => by simp [MemFwd.varsE] at hx⟩
  | .var x, h => by
    simp only [scE, List.contains_iff_mem] at h
    exact ⟨h, fun z hz => by simp [MemFwd.varsE] at hz; subst hz; exact h⟩
  | .call _ args, h => by
    simp only [scE] at h
    obtain ⟨h1, h2⟩ := scEs_vars Γ args h
    exact ⟨h1, fun x hx => h2 x (by simpa [MemFwd.varsE] using hx)⟩
theorem scEs_vars (Γ : List Name) : ∀ (es : List Expr), scEs Γ es = true → ScEs Γ es ∧ ∀ x ∈ MemFwd.varsEs es, x ∈ Γ
  | [], _ => ⟨trivial, fun x hx => by simp [MemFwd.varsEs] at hx⟩
  | e :: es, h => by
    simp only [scEs, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := scE_vars Γ e h.1
    obtain ⟨b1, b2⟩ := scEs_vars Γ es h.2
    refine ⟨⟨a1, b1⟩, fun x hx => ?_⟩
    simp only [MemFwd.varsEs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact a2 x hx
    · exact b2 x hx
end

theorem declS_letsOf (s : Stmt) : declS s = MemFwd.letsOf s := by
  cases s <;> rfl

theorem declL_declsOf : ∀ ss : List Stmt, declL ss = MemFwd.declsOf ss
  | [] => rfl
  | s :: ss => by simp only [declL, MemFwd.declsOf, declS_letsOf, declL_declsOf ss]

theorem not_mem_of_contains {l : List Name} {x : Name} (h : l.contains x = false) : x ∉ l :=
  fun hm => by simp [hm] at h

mutual
/-- **The check is sound**, for both scoping predicates (Fold.lean's and
MemFwd.lean's, with nothing reserved). -/
theorem scS_sound (Γ : List Name) : ∀ (s : Stmt), scS Γ s = true →
    ScS Γ s ∧ MemFwd.ScS (fun _ => False) Γ s
  | .block ss, h => by
    simp only [scS] at h
    exact scL_sound Γ ss h
  | .letv xs e, h => by
    simp only [scS, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    have hn : ∀ x ∈ xs, x ∉ Γ := fun x hx => not_mem_of_contains (h.1 x hx)
    cases e with
    | none => exact ⟨⟨hn, trivial⟩, ⟨fun x hx => ⟨hn x hx, id⟩, trivial⟩⟩
    | some e =>
      have := scE_vars Γ e h.2
      exact ⟨⟨hn, this.1⟩, ⟨fun x hx => ⟨hn x hx, id⟩, this.2⟩⟩
  | .assign xs e, h => by
    simp only [scS, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    have := scE_vars Γ e h.2
    exact ⟨⟨h.1, this.1⟩, ⟨h.1, this.2⟩⟩
  | .expr e, h => by
    simp only [scS] at h
    have := scE_vars Γ e h
    exact ⟨this.1, this.2⟩
  | .if_ c b, h => by
    simp only [scS, Bool.and_eq_true] at h
    have h1 := scE_vars Γ c h.1
    have h2 := scL_sound Γ b h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | .switch e cs d, h => by
    simp only [scS, Bool.and_eq_true] at h
    have h1 := scE_vars Γ e h.1.1
    have h2 := scCases_sound Γ cs h.1.2
    have h3 := scOpt_sound Γ d h.2
    exact ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
  | .for_ i c p b, h => by
    simp only [scS, Bool.and_eq_true] at h
    have h1 := scL_sound Γ i h.1.1.1
    have h2 := scE_vars _ c h.1.1.2
    have h3 := scL_sound _ p h.1.2
    have h4 := scL_sound _ b h.2
    rw [declL_declsOf] at h2 h3 h4
    exact ⟨⟨h1.1, by rw [declL_declsOf]; exact h2.1, by rw [declL_declsOf]; exact h3.1,
      by rw [declL_declsOf]; exact h4.1⟩, ⟨h1.2, h2.2, h3.2, h4.2⟩⟩
  | .loop_ c p b, h => by
    simp only [scS, Bool.and_eq_true] at h
    have h1 := scE_vars Γ c h.1.1
    have h2 := scL_sound Γ p h.1.2
    have h3 := scL_sound Γ b h.2
    exact ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
  | .brk, _ => ⟨trivial, trivial⟩
  | .cont, _ => ⟨trivial, trivial⟩
  | .leave, _ => ⟨trivial, trivial⟩
theorem scL_sound (Γ : List Name) : ∀ (ss : List Stmt), scL Γ ss = true →
    ScL Γ ss ∧ MemFwd.ScL (fun _ => False) Γ ss
  | [], _ => ⟨trivial, trivial⟩
  | s :: ss, h => by
    simp only [scL, Bool.and_eq_true] at h
    have h1 := scS_sound Γ s h.1
    have h2 := scL_sound _ ss h.2
    rw [declS_letsOf] at h2
    exact ⟨⟨h1.1, by rw [declS_letsOf]; exact h2.1⟩, ⟨h1.2, h2.2⟩⟩
theorem scCases_sound (Γ : List Name) : ∀ (cs : List (Word × List Stmt)), scCases Γ cs = true →
    ScCases Γ cs ∧ MemFwd.ScCases (fun _ => False) Γ cs
  | [], _ => ⟨trivial, trivial⟩
  | (_, b) :: cs, h => by
    simp only [scCases, Bool.and_eq_true] at h
    have h1 := scL_sound Γ b h.1
    have h2 := scCases_sound Γ cs h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
theorem scOpt_sound (Γ : List Name) : ∀ (d : Option (List Stmt)), scOpt Γ d = true →
    ScOpt Γ d ∧ MemFwd.ScOpt (fun _ => False) Γ d
  | none, _ => ⟨trivial, trivial⟩
  | some b, h => by
    simp only [scOpt] at h
    exact scL_sound Γ b h
end

theorem lookup_mem' {β : Type} : ∀ {l : List (Name × β)} {f : Name} {b : β}, l.lookup f = some b → (f, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, f, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      have : f = k := by simpa using hk
      subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- `scopedB` implies Fold.lean's `Scoped`. -/
theorem scopedB_fold {p : Program} (h : scopedB p = true) : Scoped p := by
  simp only [scopedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨(scL_sound [] p.code h.1).1, fun f fd hf => ?_⟩
  exact (scL_sound _ _ (h.2 (f, fd) (lookup_mem' hf))).1

theorem namesB_none {p : Program} (h : namesB p = true) {f : Name} (hf : f ∈ builtinNames) : p.fs f = none := by
  cases hl : p.fs f with
  | none => rfl
  | some fd =>
    simp only [namesB, List.all_eq_true, Bool.not_eq_true'] at h
    exact absurd hf (not_mem_of_contains (h (f, fd) (lookup_mem' hl)))

theorem ofName_mem {f : Name} {op : Op} (h : Op.ofName f = some op) : f ∈ builtinNames := by
  unfold Op.ofName at h
  split at h <;> simp_all [builtinNames]

/-- **`wfB` gives what folding needs.** -/
theorem wfB_foldOK {p : Program} (h : wfB p = true) :
    Scoped p ∧ ∀ f vs v, evalB f vs = some v → p.fs f = none := by
  simp only [wfB, Bool.and_eq_true] at h
  refine ⟨scopedB_fold h.1, fun f vs v hv => namesB_none h.2 ?_⟩
  unfold evalB at hv
  cases ho : Op.ofName f with
  | none => rw [ho] at hv; cases hv
  | some op => exact ofName_mem ho

/-- **`wfB` gives what forwarding needs.** -/
theorem wfB_memfwd {p : Program} (h : wfB p = true) : MemFwd.WF p := by
  simp only [wfB, Bool.and_eq_true] at h
  have hs := h.1
  simp only [scopedB, Bool.and_eq_true, List.all_eq_true] at hs
  refine ⟨fun f hf => namesB_none h.2 (by simp [builtinNames, hf]), (scL_sound [] p.code hs.1).2,
    fun g fd hm => (scL_sound _ _ (hs.2 (g, fd) hm)).2⟩

/-- **`scratchB` gives what scratch elimination needs.** -/
theorem scratchB_wf {p : Program} (h : scratchB p = true) : ScratchProof.WF p := by
  simp only [scratchB, Bool.and_eq_true] at h
  exact ⟨namesB_none h.1 (by simp [builtinNames, MemFwd.reserved]),
    namesB_none h.1 (by simp [builtinNames]), h.2⟩

end Hyperdrive.PipelineProof
