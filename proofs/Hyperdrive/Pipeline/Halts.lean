import Hyperdrive.Pipeline.Sim
import Hyperdrive.Pipeline.Fix

/-!
# Which functions need `Result` (`crates/hd-lower/src/halts.rs`)

The lowering realises a successful halt (`return`, `stop`, `selfdestruct`)
as `Err(Halt::..)` propagated with `?`, and a failing halt (`revert`,
`invalid`) as a panic at the halt. A function lowered without `Result` has
no `?` at its call sites; that is sound exactly when no call of it can end
in a successful halt, because a panic unwinds the same way with or without
`?`.

`resultFns` transcribes `result_functions`: functions whose body calls a
success halt or a function already in the set, to a fixed point.
`halts_sound`: for any set closed under that rule (`Closed`; `resultFns`
is one, `resultFns_closed`), over builtins whose only successful halts are
`return`, `stop` and `selfdestruct` (`SuccessHalts`), a call of a function
outside the set never ends in a successful halt, at any call depth. So
dropping `Result` and `?` for it changes no execution (`no_success_halt`).

Halting reasons are abstract here; `succ` says which ones are successful.
-/

namespace Hyperdrive.PipelineProof

open Hyperdrive

variable {St H : Type}

/-- `is_success_halt`. -/
def successHalts : List Name := ["return", "stop", "selfdestruct"]

mutual
/-- `calls_in_expr`. -/
def callsE : Expr → List Name
  | .lit _ => []
  | .var _ => []
  | .call f args => f :: callsEs args
def callsEs : List Expr → List Name
  | [] => []
  | e :: es => callsE e ++ callsEs es
end

def callsO : Option Expr → List Name
  | none => []
  | some e => callsE e

mutual
/-- `calls_in_block` (Lean statements have no nested function definitions). -/
def callsS : Stmt → List Name
  | .block ss => callsL ss
  | .letv _ e => callsO e
  | .assign _ e => callsE e
  | .expr e => callsE e
  | .if_ c b => callsE c ++ callsL b
  | .switch e cs d => callsE e ++ callsCases cs ++ callsOpt d
  | .for_ i c p b => callsL i ++ callsE c ++ callsL p ++ callsL b
  | .loop_ c p b => callsE c ++ callsL p ++ callsL b
  | .brk => []
  | .cont => []
  | .leave => []
def callsL : List Stmt → List Name
  | [] => []
  | s :: ss => callsS s ++ callsL ss
def callsCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => callsL b ++ callsCases cs
def callsOpt : Option (List Stmt) → List Name
  | none => []
  | some b => callsL b
end

/-- One round of `result_functions`' loop. -/
def resultStep (fns : List (Name × FunDef)) (R : List Name) : List Name :=
  R ++ (fns.filter fun nf =>
    !(R.contains nf.1) && (callsL nf.2.body).any fun c => successHalts.contains c || R.contains c).map (·.1)

def resultIter (fns : List (Name × FunDef)) : Nat → List Name
  | 0 => []
  | k + 1 => resultStep fns (resultIter fns k)

/-- The rule a sound set satisfies: a function calling a success halt or a
function of the set is in the set. -/
def Closed (fns : List (Name × FunDef)) (R : List Name) : Prop :=
  ∀ f fd, fns.lookup f = some fd → ∀ c ∈ callsL fd.body, c ∈ successHalts ∨ c ∈ R → f ∈ R

def closedB (fns : List (Name × FunDef)) (R : List Name) : Bool :=
  fns.all fun nf => R.contains nf.1 || !((callsL nf.2.body).any fun c => successHalts.contains c || R.contains c)

/-- `result_functions`: the loop runs until nothing changes; each round
adds a function or stops, so `|fns| + 1` rounds reach the fixed point.
Should they not (never, by that count), every function keeps `Result`,
which is trivially sound. -/
def resultFns (fns : List (Name × FunDef)) : List Name :=
  let R := resultIter fns (fns.length + 1)
  if closedB fns R then R else fns.map (·.1)

theorem lookup_mem {β : Type} : ∀ {l : List (Name × β)} {f : Name} {b : β}, l.lookup f = some b → (f, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, f, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      have : f = k := by simpa using hk
      subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem closedB_closed {fns : List (Name × FunDef)} {R : List Name} (h : closedB fns R = true) :
    Closed fns R := by
  intro f fd hf c hc hcr
  have hm := lookup_mem hf
  simp only [closedB, List.all_eq_true] at h
  have := h _ hm
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.any_eq_false] at this
  rcases this with h1 | h1
  · exact h1
  · exfalso
    have := h1 c hc
    simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at this
    rcases hcr with h2 | h2
    · exact this.1 h2
    · exact this.2 h2

theorem all_closed (fns : List (Name × FunDef)) : Closed fns (fns.map (·.1)) := by
  intro f fd hf _ _ _
  exact List.mem_map.2 ⟨(f, fd), lookup_mem hf, rfl⟩

theorem resultFns_closed (fns : List (Name × FunDef)) : Closed fns (resultFns fns) := by
  unfold resultFns
  simp only
  split
  · exact closedB_closed (by assumption)
  · exact all_closed fns

/-! ## Soundness -/

/-- Builtins halt successfully only through `return`, `stop`, `selfdestruct`. -/
def SuccessHalts (B : Oracle St H) (succ : H → Prop) : Prop :=
  ∀ f vs st st' h, B f vs st (.halt st' h) → succ h → f ∈ successHalts

def callsC : Code → List Name
  | .one e => callsE e
  | .args es => callsEs es

/-- A halt of an expression comes from one of the calls it makes. -/
theorem ev_halt_call {O : Oracle St H} {y : Name → Word} {st : St} {k : Code} {r : Res St H}
    (h : Ev O y st k r) : ∀ st' hh, r = .halt st' hh → ∃ c ∈ callsC k, ∃ vs st1, O c vs st1 (.halt st' hh) := by
  induction h with
  | lit => intro _ _ h; cases h
  | var => intro _ _ h; cases h
  | @call st st1 f args vs r _ ho _ =>
    intro st' hh hr; subst hr
    exact ⟨f, by simp [callsC, callsE], vs, st1, ho⟩
  | callHalt _ ih =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ih _ _ rfl
    exact ⟨c, by simp only [callsC, callsE] at hc ⊢; exact List.mem_cons_of_mem _ hc, rest⟩
  | nil => intro _ _ h; cases h
  | cons => intro _ _ h; cases h
  | haltTail _ ih =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ih _ _ rfl
    exact ⟨c, by simp only [callsC, callsEs] at hc ⊢; exact List.mem_append_right _ hc, rest⟩
  | haltHead _ _ _ ih2 =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ih2 _ _ rfl
    exact ⟨c, by simp only [callsC, callsEs] at hc ⊢; exact List.mem_append_left _ hc, rest⟩

theorem ev_halt_one {O : Oracle St H} {y : Name → Word} {st st' : St} {e : Expr} {hh : H}
    (h : Ev O y st (.one e) (.halt st' hh)) : ∃ c ∈ callsE e, ∃ vs st1, O c vs st1 (.halt st' hh) :=
  ev_halt_call h st' hh rfl

theorem calls_select {v : Word} {d : Option (List Stmt)} {b : List Stmt} :
    ∀ {cs : List (Word × List Stmt)}, select v cs d = some b → ∀ c ∈ callsL b, c ∈ callsCases cs ++ callsOpt d
  | [], h, c, hc => by
    simp only [select] at h; subst h; simp [callsCases, callsOpt, hc]
  | (u, b') :: cs, h, c, hc => by
    simp only [select] at h
    split at h
    · cases h; simp [callsCases, hc]
    · have := calls_select h c hc
      simp only [callsCases, List.mem_append] at this ⊢
      rcases this with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1

/-- A halt of a statement comes from one of the calls it makes. -/
theorem exec_halt_call {O : Oracle St H} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY O y st s o) : ∀ st' hh, o = .halt st' hh → ∃ c ∈ callsS s, ∃ vs st1, O c vs st1 (.halt st' hh) := by
  induction h with
  | blockNil => intro _ _ h; cases h
  | blockCons _ _ _ ih2 =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih2 st' hh hr
    exact ⟨c, by simp only [callsS, callsL] at hc ⊢; exact List.mem_append_right _ hc, rest⟩
  | blockAbrupt _ _ ih =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih st' hh hr
    exact ⟨c, by simp only [callsS, callsL] at hc ⊢; exact List.mem_append_left _ hc, rest⟩
  | letSome => intro _ _ h; cases h
  | letNone => intro _ _ h; cases h
  | letHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simpa [callsS, callsO] using hc, rest⟩
  | assign => intro _ _ h; cases h
  | assignHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simpa [callsS] using hc, rest⟩
  | expr => intro _ _ h; cases h
  | exprHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simpa [callsS] using hc, rest⟩
  | ifFalse => intro _ _ h; cases h
  | ifTrue _ _ _ ih =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih st' hh hr
    exact ⟨c, by simp only [callsS] at hc ⊢; exact List.mem_append_right _ hc, rest⟩
  | ifHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simp only [callsS]; exact List.mem_append_left _ hc, rest⟩
  | @switchHit y st st1 e cs d v b o _ hs _ ih =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih st' hh hr
    refine ⟨c, ?_, rest⟩
    have := calls_select hs c (by simpa [callsS] using hc)
    simp only [callsS, List.mem_append] at this ⊢
    rcases this with h | h <;> simp [h]
  | switchMiss => intro _ _ h; cases h
  | switchHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simp only [callsS]; exact List.mem_append_left _ (List.mem_append_left _ hc), rest⟩
  | brk => intro _ _ h; cases h
  | cont => intro _ _ h; cases h
  | leave => intro _ _ h; cases h
  | for_ _ _ _ ih2 =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih2 st' hh hr
    exact ⟨c, by simp only [callsS, List.mem_append] at hc ⊢; rcases hc with (h | h) | h <;> simp [h], rest⟩
  | forExit _ _ ih =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ih st' hh hr
    exact ⟨c, by simp only [callsS, List.mem_append] at hc ⊢; simp [hc], rest⟩
  | loopDone => intro _ _ h; cases h
  | loopHalt he =>
    intro st' hh hr; cases hr
    obtain ⟨c, hc, rest⟩ := ev_halt_one he
    exact ⟨c, by simp only [callsS, List.mem_append]; simp [hc], rest⟩
  | loopNext _ _ _ _ _ _ _ _ ihl =>
    intro st' hh hr
    exact ihl st' hh hr
  | loopBreak => intro _ _ h; cases h
  | loopBodyExit _ _ _ _ ihb =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ihb st' hh hr
    exact ⟨c, by simp only [callsS, List.mem_append] at hc ⊢; simp [hc], rest⟩
  | loopPostExit _ _ _ _ _ _ _ ihp =>
    intro st' hh hr
    obtain ⟨c, hc, rest⟩ := ihp st' hh hr
    exact ⟨c, by simp only [callsS, List.mem_append] at hc ⊢; simp [hc], rest⟩

/-- **The analysis is sound.** At every call depth, a call ending in a
successful halt is a success-halt builtin or a function of the closed set. -/
theorem halts_sound {B : Oracle St H} {succ : H → Prop} (hB : SuccessHalts B succ)
    {fns : List (Name × FunDef)} {R : List Name} (hR : Closed fns R) :
    ∀ n c vs st st' h, ProgY B (fun g => fns.lookup g) n c vs st (.halt st' h) → succ h →
      (fns.lookup c = none ∧ c ∈ successHalts) ∨ c ∈ R
  | 0, c, vs, st, st', h, hp, hs => Or.inl ⟨hp.1, hB _ _ _ _ _ hp.2 hs⟩
  | n + 1, c, vs, st, st', h, hp, hs => by
    rcases hp with ⟨hn, hb⟩ | ⟨fd, hf, hc⟩
    · exact Or.inl ⟨hn, hB _ _ _ _ _ hb hs⟩
    · right
      cases hc with
      | halt he =>
        obtain ⟨c', hc', vs', st1, ho⟩ := exec_halt_call he st' h rfl
        simp only [callsS] at hc'
        refine hR c fd hf c' hc' ?_
        rcases halts_sound hB hR n c' vs' st1 st' h ho hs with ⟨_, h1⟩ | h1
        · exact Or.inl h1
        · exact Or.inr h1

/-- **Dropping `Result` is sound.** A function outside a closed set (in
particular outside `resultFns`) never ends in a successful halt: every
call of it returns values or fails, and a failure is a panic that unwinds
without `?`. -/
theorem no_success_halt {B : Oracle St H} {succ : H → Prop} (hB : SuccessHalts B succ)
    {fns : List (Name × FunDef)} {R : List Name} (hR : Closed fns R) {f : Name} {fd : FunDef}
    (hf : fns.lookup f = some fd) (hnot : f ∉ R) {n : Nat} {vs : List Word} {st st' : St} {h : H}
    (hc : CallY (ProgY B (fun g => fns.lookup g) n) fd vs st (.halt st' h)) : ¬ succ h := by
  intro hs
  have := halts_sound hB hR (n + 1) f vs st st' h (Or.inr ⟨fd, hf, hc⟩) hs
  rcases this with ⟨h1, _⟩ | h1
  · rw [hf] at h1; cases h1
  · exact hnot h1

/-! ## The bound suffices, and Rust's loop computes the same set

`resultFns` runs `|fns| + 1` rounds and falls back when the result is not
closed. `resultIter_closed`: after `|fns|` rounds or more it is closed
(every round that is not closed adds a function of `fns`, and there are
`|fns|` of them), so the fallback never runs (`resultFns_eq`).

Rust's `result_functions` iterates a `BTreeMap` from name to the calls of
its body, adding to the set in place, until a round adds nothing.
`rustResult` transcribes it over any list `calls` holding the same
(name, calls) entries as `fns`, in any order, with `fuel` rounds at most.
`result_functions_eq`: with more fuel than entries (halts.rs bounds its
loop by `|fns| + 1` rounds), it has exactly the members of `resultFns`:
both are the least set closed under the rule. -/

/-- The rule, over (name, calls) entries: a function calling a success halt
or a member is a member. -/
def ClosedR (rules : List (Name × List Name)) (S : List Name) : Prop :=
  ∀ f cs, (f, cs) ∈ rules → (∃ c ∈ cs, c ∈ successHalts ∨ c ∈ S) → f ∈ S

/-- Every member is in every closed set. -/
def LeastR (rules : List (Name × List Name)) (S : List Name) : Prop :=
  ∀ T, ClosedR rules T → ∀ f ∈ S, f ∈ T

def rulesOf (fns : List (Name × FunDef)) : List (Name × List Name) :=
  fns.map fun nf => (nf.1, callsL nf.2.body)

theorem resultIter_itr (fns : List (Name × FunDef)) :
    ∀ k, resultIter fns k = Fix.itr (resultStep fns) k []
  | 0 => rfl
  | k + 1 => by simp only [resultIter, Fix.itr, resultIter_itr fns k]

theorem mem_resultStep {fns : List (Name × FunDef)} {R : List Name} {f : Name} :
    f ∈ resultStep fns R ↔ f ∈ R ∨ ∃ fd, (f, fd) ∈ fns ∧ f ∉ R ∧
      ∃ c ∈ callsL fd.body, c ∈ successHalts ∨ c ∈ R := by
  simp only [resultStep, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, List.any_eq_true, Bool.or_eq_true]
  constructor
  · rintro (h | ⟨⟨g, fd⟩, ⟨hm, hn, c, hc, hh⟩, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨fd, hm, ?_, c, hc, ?_⟩
      · simpa using hn
      · simpa using hh
  · rintro (h | ⟨fd, hm, hn, c, hc, hh⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(f, fd), ⟨hm, by simpa using hn, c, hc, by simpa using hh⟩, rfl⟩

theorem closedB_iff {fns : List (Name × FunDef)} {R : List Name} :
    closedB fns R = true ↔
      ∀ f fd, (f, fd) ∈ fns → (∃ c ∈ callsL fd.body, c ∈ successHalts ∨ c ∈ R) → f ∈ R := by
  simp only [closedB, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true',
    List.any_eq_false]
  constructor
  · intro h f fd hm ⟨c, hc, hh⟩
    rcases h _ hm with h1 | h1
    · simpa using h1
    · exfalso
      have := h1 c hc
      simp only [not_or] at this
      rcases hh with hh | hh
      · exact this.1 (by simpa using hh)
      · exact this.2 (by simpa using hh)
  · intro h ⟨f, fd⟩ hm
    by_cases hf : f ∈ R
    · exact Or.inl (by simpa using hf)
    · refine Or.inr fun c hc => ?_
      have : ¬ (c ∈ successHalts ∨ c ∈ R) := fun hh => hf (h f fd hm ⟨c, hc, hh⟩)
      simp only [not_or] at this
      simp [this.1, this.2]

theorem resultStep_closed {fns : List (Name × FunDef)} {R : List Name} (h : closedB fns R = true) :
    resultStep fns R = R := by
  have hf := closedB_iff.1 h
  unfold resultStep
  rw [List.filter_eq_nil_iff.2]
  · simp
  · intro ⟨f, fd⟩ hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.any_eq_true,
      Bool.or_eq_true, not_and]
    intro hn ⟨c, hc, hh⟩
    have := hf f fd hm ⟨c, hc, by simpa using hh⟩
    simp_all

/-- **The bound suffices.** From `|fns|` rounds on, the iteration is closed. -/
theorem resultIter_closed (fns : List (Name × FunDef)) :
    ∀ m, fns.length ≤ m → closedB fns (resultIter fns m) = true := by
  intro m hm
  rw [resultIter_itr]
  apply Fix.stable_after (resultStep fns) (fun R => closedB fns R = true)
    (fun R => fns.countP fun nf => R.contains nf.1) fns.length [] _ _ _ m hm
  · intro R hR
    apply Fix.countP_lt
    · intro nf _ h
      simp only [List.contains_iff_mem] at h ⊢
      exact mem_resultStep.2 (Or.inl h)
    · have : ¬ ∀ f fd, (f, fd) ∈ fns → (∃ c ∈ callsL fd.body, c ∈ successHalts ∨ c ∈ R) → f ∈ R :=
        fun h => hR (closedB_iff.2 h)
      simp only [Classical.not_forall] at this
      obtain ⟨f, fd, hm, hc, hn⟩ := this
      refine ⟨(f, fd), hm, by simpa using hn, ?_⟩
      simp only [List.contains_iff_mem]
      exact mem_resultStep.2 (Or.inr ⟨fd, hm, hn, hc⟩)
  · intro _
    exact List.countP_le_length
  · intro R hR
    show closedB fns (resultStep fns R) = true
    rw [resultStep_closed hR]
    exact hR

/-- The fallback of `resultFns` never runs. -/
theorem resultFns_eq (fns : List (Name × FunDef)) : resultFns fns = resultIter fns (fns.length + 1) := by
  unfold resultFns
  simp only [resultIter_closed fns _ (Nat.le_succ _), ↓reduceIte]

theorem resultIter_least (fns : List (Name × FunDef)) : ∀ k, LeastR (rulesOf fns) (resultIter fns k)
  | 0 => fun _ _ f hf => absurd hf List.not_mem_nil
  | k + 1 => by
    intro T hT f hf
    simp only [resultIter] at hf
    rcases mem_resultStep.1 hf with h | ⟨fd, hm, _, c, hc, hh⟩
    · exact resultIter_least fns k T hT f h
    · refine hT f (callsL fd.body) (List.mem_map.2 ⟨(f, fd), hm, rfl⟩) ⟨c, hc, ?_⟩
      rcases hh with hh | hh
      · exact Or.inl hh
      · exact Or.inr (resultIter_least fns k T hT c hh)

theorem resultFns_closedR (fns : List (Name × FunDef)) : ClosedR (rulesOf fns) (resultFns fns) := by
  intro f cs hm hc
  simp only [rulesOf, List.mem_map] at hm
  obtain ⟨⟨g, fd⟩, hg, he⟩ := hm
  cases he
  rw [resultFns_eq] at hc ⊢
  exact closedB_iff.1 (resultIter_closed fns _ (Nat.le_succ _)) _ fd hg hc

/-- The body of a round of Rust's loop. -/
def rustBody (acc : List Name × Bool) (fc : Name × List Name) : List Name × Bool :=
  if !acc.1.contains fc.1 && fc.2.any (fun c => successHalts.contains c || acc.1.contains c)
  then (fc.1 :: acc.1, true) else acc

/-- One round of Rust's loop: each entry in turn, inserting into the set in
place; the flag is `changed`. -/
def rustRound (calls : List (Name × List Name)) (set : List Name) : List Name × Bool :=
  calls.foldl rustBody (set, false)

/-- `result_functions`: rounds until one changes nothing, at most `fuel`. -/
def rustResult (calls : List (Name × List Name)) (fuel : Nat) : List Name :=
  Fix.loop (rustRound calls) fuel []

/-- What a round does, entry by entry, from an accumulator: it keeps a
property `P` that insertions keep, only grows the set, stays changed once
changed, changes nothing (and then the set is closed under the entries) when
it reports no change, and adds an entry's name when it reports one. -/
theorem rustRound_go (P : List Name → Prop) (rules : List (Name × List Name))
    (hs : ∀ S f cs, P S → (f, cs) ∈ rules → (∃ c ∈ cs, c ∈ successHalts ∨ c ∈ S) → P (f :: S)) :
    ∀ (l : List (Name × List Name)) (acc : List Name × Bool), (∀ x ∈ l, x ∈ rules) → P acc.1 →
      P (l.foldl rustBody acc).1 ∧ (∀ g, g ∈ acc.1 → g ∈ (l.foldl rustBody acc).1) ∧
      (acc.2 = true → (l.foldl rustBody acc).2 = true) ∧
      ((l.foldl rustBody acc).2 = false → l.foldl rustBody acc = acc ∧
        ∀ f cs, (f, cs) ∈ l → (∃ c ∈ cs, c ∈ successHalts ∨ c ∈ acc.1) → f ∈ acc.1) ∧
      (acc.2 = false → (l.foldl rustBody acc).2 = true →
        ∃ f cs, (f, cs) ∈ rules ∧ f ∉ acc.1 ∧ f ∈ (l.foldl rustBody acc).1)
  | [], acc, _, hp => by
    simp only [List.foldl]
    refine ⟨hp, fun _ h => h, id, fun _ => ⟨by first | rfl | trivial, fun _ _ h => absurd h List.not_mem_nil⟩, ?_⟩
    intro h1 h2; rw [h1] at h2; cases h2
  | (f, cs) :: l, acc, hl, hp => by
    simp only [List.foldl]
    by_cases hc : (!acc.1.contains f && cs.any (fun c => successHalts.contains c || acc.1.contains c)) = true
    · have hb : rustBody acc (f, cs) = (f :: acc.1, true) := by simp only [rustBody, hc, ↓reduceIte]
      rw [hb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.any_eq_true,
        Bool.or_eq_true] at hc
      have hf : f ∉ acc.1 := by simpa using hc.1
      obtain ⟨c, hcm, hh⟩ := hc.2
      have hP : P (f :: acc.1) := hs acc.1 f cs hp (hl _ List.mem_cons_self)
        ⟨c, hcm, by simpa using hh⟩
      obtain ⟨h1, h2, h3, _, _⟩ := rustRound_go P rules hs l (f :: acc.1, true)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hP
      have ht := h3 rfl
      refine ⟨h1, fun g hg => h2 g (List.mem_cons_of_mem _ hg), fun _ => ht, fun hr => ?_, ?_⟩
      · rw [ht] at hr; cases hr
      · intro _ _
        exact ⟨f, cs, hl _ List.mem_cons_self, hf, h2 f List.mem_cons_self⟩
    · have hb : rustBody acc (f, cs) = acc := by simp only [rustBody, hc, Bool.false_eq_true, ↓reduceIte]
      rw [hb]
      obtain ⟨h1, h2, h3, h4, h5⟩ := rustRound_go P rules hs l acc
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hp
      refine ⟨h1, h2, h3, fun hr => ⟨(h4 hr).1, ?_⟩, h5⟩
      intro g gs hm hgs
      rcases List.mem_cons.1 hm with he | hm
      · cases he
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.any_eq_true,
          Bool.or_eq_true, not_and] at hc
        apply Classical.byContradiction
        intro hn
        obtain ⟨c, hcm, hh⟩ := hgs
        exact hc (by simpa using hn) ⟨c, hcm, by simpa using hh⟩
      · exact (h4 hr).2 g gs hm hgs

theorem rustRound_same (calls : List (Name × List Name)) (S : List Name) (h : (rustRound calls S).2 = false) :
    (rustRound calls S).1 = S ∧ ClosedR calls S := by
  obtain ⟨_, _, _, h4, _⟩ := rustRound_go (fun _ => True) calls (fun _ _ _ _ _ _ => trivial) calls (S, false)
    (fun _ h => h) trivial
  obtain ⟨he, hc⟩ := h4 h
  exact ⟨by unfold rustRound; rw [he], hc⟩

theorem rustRound_least (calls : List (Name × List Name)) (S : List Name) (hS : LeastR calls S) :
    LeastR calls (rustRound calls S).1 :=
  (rustRound_go (LeastR calls) calls
    (fun S f cs hS hm hc T hT g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · obtain ⟨c, hcm, hh⟩ := hc
        exact hT g cs hm ⟨c, hcm, hh.imp id (hS T hT c)⟩
      · exact hS T hT g hg) calls (S, false) (fun _ h => h) hS).1

theorem rustRound_grows (calls : List (Name × List Name)) (S : List Name) :
    (∀ g ∈ S, g ∈ (rustRound calls S).1) ∧ ((rustRound calls S).2 = true →
      ∃ f cs, (f, cs) ∈ calls ∧ f ∉ S ∧ f ∈ (rustRound calls S).1) := by
  obtain ⟨_, h2, _, _, h5⟩ := rustRound_go (fun _ => True) calls (fun _ _ _ _ _ _ => trivial) calls (S, false)
    (fun _ h => h) trivial
  exact ⟨h2, h5 rfl⟩

theorem closedR_congr {r r' : List (Name × List Name)} (h : ∀ x, x ∈ r ↔ x ∈ r') {S : List Name}
    (hc : ClosedR r S) : ClosedR r' S := fun f cs hm => hc f cs ((h _).2 hm)

theorem leastR_congr {r r' : List (Name × List Name)} (h : ∀ x, x ∈ r ↔ x ∈ r') {S : List Name}
    (hc : LeastR r S) : LeastR r' S := fun T hT => hc T (closedR_congr (fun x => (h x).symm) hT)

/-- **Rust's loop computes `resultFns`.** For any list of (name, calls)
entries with the same members as `fns`' (the `BTreeMap`, in any order) and
more rounds than entries, Rust's early-exit loop stops at a round that adds
nothing, and its set has exactly the members of `resultFns`. -/
theorem result_functions_eq (fns : List (Name × FunDef)) (calls : List (Name × List Name))
    (hc : ∀ x, x ∈ calls ↔ x ∈ rulesOf fns) (fuel : Nat) (hf : calls.length < fuel) :
    ∀ f, f ∈ rustResult calls fuel ↔ f ∈ resultFns fns := by
  have inv : ∀ k, LeastR calls (Fix.itr (fun S => (rustRound calls S).1) k []) := by
    intro k
    induction k with
    | zero => exact fun _ _ f hf => absurd hf List.not_mem_nil
    | succ k ih => exact rustRound_least calls _ ih
  obtain ⟨k, _, hk, hl⟩ := Fix.loop_stable (rustRound calls) (fun S => calls.countP fun x => S.contains x.1)
    calls.length []
    (fun S h => (rustRound_same calls S h).1)
    (fun S h => by
      obtain ⟨hsub, hnew⟩ := rustRound_grows calls S
      obtain ⟨f, cs, hm, hn, hin⟩ := hnew h
      apply Fix.countP_lt
      · intro x _ hx
        simp only [List.contains_iff_mem] at hx ⊢
        exact hsub _ hx
      · exact ⟨(f, cs), hm, by simpa using hn, by simpa using hin⟩)
    (fun _ => List.countP_le_length)
  unfold rustResult
  rw [hl fuel hf]
  have hcl := (rustRound_same calls _ hk).2
  intro f
  constructor
  · intro h
    exact leastR_congr hc (inv k) _ (resultFns_closedR fns) f h
  · intro h
    rw [resultFns_eq] at h
    exact resultIter_least fns _ _ (closedR_congr hc hcl) f h

end Hyperdrive.PipelineProof
