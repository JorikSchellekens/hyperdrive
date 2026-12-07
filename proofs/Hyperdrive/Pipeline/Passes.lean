import Hyperdrive.Pipeline.Fold
import Hyperdrive.Pipeline.MemFwd
import Hyperdrive.Pipeline.Scratch
import Hyperdrive.Pipeline.WF

/-!
# The pass pipeline (`crates/hd-lower/src/passes.rs`), then the lowering

`passes::run` folds and forwards up to three times (stopping early when a
round changes nothing), folds once more, then removes dead scratch stores.
Its output is `passesProg k p` for the number `k` (1 to 3) of rounds it ran,
so `passes_correct` is stated for every `k`.

Each pass's theorem needs its input to be well formed: Yul scoping and
reserved builtin names for folding and forwarding, the free pointer setup
for scratch elimination. passes.rs checks this before each pass (wf.rs,
transcribed in WF.lean, proved sufficient there) and skips a pass whose
input fails the check (`foldG`, `memfwdG`, `scratchG`); hyperdrive also
fails the build when the parsed Yul fails it, so the input never does. So
the composed theorem has no well-formedness hypothesis.

`pipeline_correct`: every run of the input program's top-level code is
matched by a run of the lowering of the pipeline's output under the lowered
program, with the same outcome kind and halting reason, and final states
equal except possibly on the scratch bytes 0..63 (which no later code of the
frame reads).
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive
open Hyperdrive.PipelineProof.MemFwd (Mem Laws memfwdProg)

/-- Folding, when its input passes the check. -/
def foldG (p : Program) : Program := if wfB p then foldProg p else p

/-- Forwarding, when its input passes the check. -/
def memfwdG (p : Program) : Program := if wfB p then memfwdProg p else p

/-- Dead scratch store elimination, when its input passes the check. -/
def scratchG (p : Program) : Program := if scratchB p then ScratchProof.scratchProg p else p

/-- `k` fold-then-forward rounds. -/
def roundsProg : Nat → Program → Program
  | 0, p => p
  | k + 1, p => roundsProg k (memfwdG (foldG p))

/-- `passes::run` after `k` rounds. -/
def passesProg (k : Nat) (p : Program) : Program :=
  scratchG (foldG (roundsProg k p))

section
variable {R H : Type} {B : Oracle (ScratchProof.MSt R) H}

theorem foldG_sim (hF : FoldPure B) (p : Program) : Simulates B Eq Eq p (foldG p) := by
  unfold foldG
  split
  · rename_i h
    exact fold_correct hF (wfB_foldOK h).1 (wfB_foldOK h).2
  · exact simulates_refl B p

theorem memfwdG_sim {M : Mem (ScratchProof.MSt R)} (hL : Laws M B) (p : Program) :
    Simulates B Eq Eq p (memfwdG p) := by
  unfold memfwdG
  split
  · rename_i h
    exact memfwd_correct hL p (wfB_memfwd h)
  · exact simulates_refl B p

theorem scratchG_sim {big : R → Prop} (hS : ScratchProof.ScratchHyp B big) (p : Program) :
    Simulates B Eq ScratchProof.ScratchEq p (scratchG p) := by
  unfold scratchG
  split
  · rename_i h
    exact ScratchProof.scratch_correct hS (scratchB_wf h)
  · intro n y st st' o hin he
    subst hin
    refine ⟨o, he, ?_⟩
    cases o <;> simp [OutObs, ScratchProof.ScratchEq, ScratchProof.agree_refl]

theorem rounds_sim {M : Mem (ScratchProof.MSt R)} (hF : FoldPure B) (hL : Laws M B) :
    ∀ k p, Simulates B Eq Eq p (roundsProg k p)
  | 0, p => simulates_refl B p
  | k + 1, p =>
    simulates_eq_trans (simulates_eq_trans (foldG_sim hF p) (memfwdG_sim hL _)) (rounds_sim hF hL k _)

/-- **The passes are correct.** Over builtins that are pure on the folded
names (`FoldPure`), satisfy the memory laws forwarding relies on (`Laws`)
and read only their S1 bytes (`ScratchHyp`), the output of `passes::run`
simulates its input up to the scratch bytes, for every input program. -/
theorem passes_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hF : FoldPure B)
    (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program) :
    Simulates B Eq ScratchProof.ScratchEq p (passesProg k p) := by
  have h1 := simulates_eq_trans (rounds_sim hF hL k p) (foldG_sim hF _)
  have h2 := simulates_trans h1 (scratchG_sim hS _)
  rw [rcomp_eq_eq, rcomp_eq_left] at h2
  exact h2

/-- **Passes, then the lowering.** Every run of the input program's
top-level code is matched by a run of the lowered pipeline output. -/
theorem pipeline_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hF : FoldPure B)
    (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program)
    {n : Nat} {y : Name → Word} {st : ScratchProof.MSt R} {o : OutY (ScratchProof.MSt R) H}
    (h : ExecY (ProgY B p.fs n) y st (.block p.code) o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B (passesProg k p).fs n) c st (lowerS false (.block (passesProg k p).code)) oc ∧
      ObsYC ScratchProof.ScratchEq o oc :=
  compile_correct (passes_correct hF hL hS k p) h c hc

/-- On a checked input (what hyperdrive requires of the parsed Yul) the
first fold runs. -/
theorem foldG_input {p : Program} (h : wfB p = true) : foldG p = foldProg p := by
  simp [foldG, h]

end

end Hyperdrive.PipelineProof
