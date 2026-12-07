import Hyperdrive.Pipeline.Fold
import Hyperdrive.Pipeline.MemFwd
import Hyperdrive.Pipeline.Scratch

/-!
# The pass pipeline (`crates/hd-lower/src/passes.rs`), then the lowering

`passes::run` folds and forwards up to three times (stopping early when a
round changes nothing), folds once more, then removes dead scratch stores.
Its output is `passesProg k p` for the number `k` (1 to 3) of rounds it ran,
so `passes_correct` is stated for every `k`.

Each pass's theorem needs its input to be well formed (`PipeWF`): Yul
scoping and reserved builtin names for folding and forwarding, the free
pointer setup for scratch elimination. These are syntactic checks of the
intermediate programs; that the passes preserve them is not proved here
(they do not rename functions, and they only remove declarations or add
fresh ones), so they are hypotheses of the composed theorem.

`pipeline_correct`: every run of the input program's top-level code is
matched by a run of the lowering of the pipeline's output under the lowered
program, with the same outcome kind and halting reason, and final states
equal except possibly on the scratch bytes 0..63 (which no later code of the
frame reads).
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive
open Hyperdrive.PipelineProof.MemFwd (Mem Laws memfwdProg)

/-- `k` fold-then-forward rounds. -/
def roundsProg : Nat → Program → Program
  | 0, p => p
  | k + 1, p => roundsProg k (memfwdProg (foldProg p))

/-- `passes::run` after `k` rounds. -/
def passesProg (k : Nat) (p : Program) : Program :=
  ScratchProof.scratchProg (foldProg (roundsProg k p))

/-- What folding needs of its input. -/
def FoldOK (p : Program) : Prop :=
  Scoped p ∧ ∀ f vs v, evalB f vs = some v → p.fs f = none

/-- Every intermediate program is well formed for the pass it enters. -/
def PipeWF : Nat → Program → Prop
  | 0, p => FoldOK p ∧ ScratchProof.WF (foldProg p)
  | k + 1, p => FoldOK p ∧ MemFwd.WF (foldProg p) ∧ PipeWF k (memfwdProg (foldProg p))

section
variable {R H : Type} {B : Oracle (ScratchProof.MSt R) H}

theorem rounds_sim {M : Mem (ScratchProof.MSt R)} (hF : FoldPure B) (hL : Laws M B) :
    ∀ k p, PipeWF k p → Simulates B Eq Eq p (roundsProg k p) ∧ FoldOK (roundsProg k p) ∧
      ScratchProof.WF (foldProg (roundsProg k p))
  | 0, p, ⟨h1, h2⟩ => ⟨simulates_refl B p, h1, h2⟩
  | k + 1, p, ⟨h1, h2, h3⟩ => by
    obtain ⟨s, f, w⟩ := rounds_sim hF hL k _ h3
    refine ⟨?_, f, w⟩
    exact simulates_eq_trans (simulates_eq_trans (fold_correct hF h1.1 h1.2)
      (memfwd_correct hL _ h2)) s

/-- **The passes are correct.** Over builtins that are pure on the folded
names (`FoldPure`), satisfy the memory laws forwarding relies on (`Laws`)
and read only their S1 bytes (`ScratchHyp`), the output of `passes::run`
simulates its input up to the scratch bytes. -/
theorem passes_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hF : FoldPure B)
    (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program) (hwf : PipeWF k p) :
    Simulates B Eq ScratchProof.ScratchEq p (passesProg k p) := by
  obtain ⟨s, f, w⟩ := rounds_sim hF hL k p hwf
  have h1 := simulates_eq_trans s (fold_correct hF f.1 f.2)
  have h2 := simulates_trans h1 (ScratchProof.scratch_correct hS w)
  rw [rcomp_eq_eq, rcomp_eq_left] at h2
  exact h2

/-- **Passes, then the lowering.** Every run of the input program's
top-level code is matched by a run of the lowered pipeline output. -/
theorem pipeline_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hF : FoldPure B)
    (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program) (hwf : PipeWF k p)
    {n : Nat} {y : Name → Word} {st : ScratchProof.MSt R} {o : OutY (ScratchProof.MSt R) H}
    (h : ExecY (ProgY B p.fs n) y st (.block p.code) o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B (passesProg k p).fs n) c st (lowerS false (.block (passesProg k p).code)) oc ∧
      ObsYC ScratchProof.ScratchEq o oc :=
  compile_correct (passes_correct hF hL hS k p hwf) h c hc

end

end Hyperdrive.PipelineProof
