import Hyperdrive.Pipeline.Sim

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

end Hyperdrive.PipelineProof
