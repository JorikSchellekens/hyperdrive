import Hyperdrive.Correct

/-!
# Functions and programs

A Yul function `function f(params) -> rets { body }` becomes
`fn f(ref ctx: Ctx, params) -> Result<rets, Halt> { let mut rets = 0; body; Ok(rets) }`,
with the body lowered outside any loop (`w = false`) and `leave` as
`return Ok(rets)`.

`call_correct`: a lowered function computes what the Yul function computes,
for any meaning of the calls it makes. `program_correct`: for a whole
program (builtins `B` plus user functions `fs`), the Yul semantics is
simulated by the Cairo-Core semantics in which every user function is
replaced by its lowering, for every call depth `n`.
-/

namespace Hyperdrive

variable {St H : Type}

structure FunDef where
  params : List Name
  rets : List Name
  body : List Stmt

def zeros {α : Type} (xs : List α) : List Word := xs.map fun _ => 0

/-- Environment on entry: return variables 0, parameters bound. -/
def frameY (fd : FunDef) (vs : List Word) : Name → Word :=
  upd (upd (fun _ => 0) fd.rets (zeros fd.rets)) fd.params vs

def frameC (fd : FunDef) (vs : List Word) : CVar → Word :=
  upd (upd (fun _ => 0) (fd.rets.map CVar.user) (zeros (fd.rets.map CVar.user))) (fd.params.map CVar.user) vs

/-- Calling a Yul function. -/
inductive CallY (O : Oracle St H) (fd : FunDef) : List Word → St → Res St H → Prop where
  | done {vs st y st'} :
      ExecY O (frameY fd vs) st (.block fd.body) (.normal y st') → CallY O fd vs st (.val st' (fd.rets.map y))
  | leave {vs st y st'} :
      ExecY O (frameY fd vs) st (.block fd.body) (.leave y st') → CallY O fd vs st (.val st' (fd.rets.map y))
  | halt {vs st st' h} :
      ExecY O (frameY fd vs) st (.block fd.body) (.halt st' h) → CallY O fd vs st (.halt st' h)

/-- Calling the lowered function. -/
inductive CallC (O : Oracle St H) (fd : FunDef) : List Word → St → Res St H → Prop where
  | done {vs st c st'} :
      ExecC O (frameC fd vs) st (.block (lowerL false fd.body)) (.normal c st') →
      CallC O fd vs st (.val st' (fd.rets.map (proj c)))
  | ret {vs st c st'} :
      ExecC O (frameC fd vs) st (.block (lowerL false fd.body)) (.ret c st') →
      CallC O fd vs st (.val st' (fd.rets.map (proj c)))
  | halt {vs st st' h} :
      ExecC O (frameC fd vs) st (.block (lowerL false fd.body)) (.halt st' h) → CallC O fd vs st (.halt st' h)

theorem proj_frame (fd : FunDef) (vs : List Word) : proj (frameC fd vs) = frameY fd vs := by
  unfold frameC frameY
  rw [proj_upd_user, zeros, zeros, List.map_map]
  have h0 : proj (upd (fun _ => 0) (fd.rets.map CVar.user) (fd.rets.map ((fun _ => 0) ∘ CVar.user))) =
      upd (fun _ => 0) fd.rets (fd.rets.map ((fun _ => 0) ∘ CVar.user)) := proj_upd_user _ _ _
  rw [h0]
  rfl

theorem call_correct {O : Oracle St H} {fd : FunDef} {vs : List Word} {st : St} {r : Res St H}
    (h : CallY O fd vs st r) : CallC O fd vs st r := by
  cases h with
  | done he =>
    obtain ⟨oc, ec, rc⟩ := lower_correct he false (frameC fd vs) (proj_frame fd vs)
    obtain ⟨c, rfl, hp⟩ := rel_normal rc
    simp only [lowerS] at ec
    rw [← hp]
    exact .done ec
  | leave he =>
    obtain ⟨oc, ec, rc⟩ := lower_correct he false (frameC fd vs) (proj_frame fd vs)
    cases oc with
    | ret c st'' =>
      simp only [Rel] at rc; obtain ⟨hp, rfl⟩ := rc
      simp only [lowerS] at ec
      rw [← hp]
      exact .ret ec
    | normal => simp [Rel] at rc
    | brk => simp [Rel] at rc
    | cont => simp [Rel] at rc
    | brkv => simp [Rel] at rc
    | halt => simp [Rel] at rc
  | halt he =>
    obtain ⟨oc, ec, rc⟩ := lower_correct he false (frameC fd vs) (proj_frame fd vs)
    cases oc with
    | halt st'' h'' =>
      simp only [Rel] at rc; obtain ⟨rfl, rfl⟩ := rc
      simp only [lowerS] at ec
      exact .halt ec
    | normal => simp [Rel] at rc
    | brk => simp [Rel] at rc
    | cont => simp [Rel] at rc
    | brkv => simp [Rel] at rc
    | ret => simp [Rel] at rc

/-! ## Changing the oracle -/

def Sub (O1 O2 : Oracle St H) : Prop := ∀ f vs st r, O1 f vs st r → O2 f vs st r

theorem ev_mono {O1 O2 : Oracle St H} (hO : Sub O1 O2) {env : Name → Word} {st : St} {k : Code}
    {r : Res St H} (h : Ev O1 env st k r) : Ev O2 env st k r := by
  induction h with
  | lit => exact .lit
  | var => exact .var
  | call _ ho ih => exact .call ih (hO _ _ _ _ ho)
  | callHalt _ ih => exact .callHalt ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | haltTail _ ih => exact .haltTail ih
  | haltHead _ _ ih1 ih2 => exact .haltHead ih1 ih2

theorem execC_mono {O1 O2 : Oracle St H} (hO : Sub O1 O2) {c : CVar → Word} {st : St} {s : CStmt}
    {o : OutC St H} (h : ExecC O1 c st s o) : ExecC O2 c st s o := by
  induction h with
  | blockNil => exact .blockNil
  | blockCons _ _ ih1 ih2 => exact .blockCons ih1 ih2
  | blockAbrupt _ ha ih => exact .blockAbrupt ih ha
  | letSome he hl => exact .letSome (ev_mono hO he) hl
  | letNone => exact .letNone
  | letHalt he => exact .letHalt (ev_mono hO he)
  | assign he hl => exact .assign (ev_mono hO he) hl
  | assignHalt he => exact .assignHalt (ev_mono hO he)
  | expr he => exact .expr (ev_mono hO he)
  | exprHalt he => exact .exprHalt (ev_mono hO he)
  | ifNZFalse he => exact .ifNZFalse (ev_mono hO he)
  | ifNZTrue he hv _ ih => exact .ifNZTrue (ev_mono hO he) hv ih
  | ifNZHalt he => exact .ifNZHalt (ev_mono hO he)
  | ifZBrkYes he => exact .ifZBrkYes (ev_mono hO he)
  | ifZBrkNo he hv => exact .ifZBrkNo (ev_mono hO he) hv
  | ifZBrkHalt he => exact .ifZBrkHalt (ev_mono hO he)
  | ifEqYes hv _ ih => exact .ifEqYes hv ih
  | ifEqNo hv _ ih => exact .ifEqNo hv ih
  | loopNext _ _ ih1 ih2 => exact .loopNext ih1 ih2
  | loopCont _ _ ih1 ih2 => exact .loopCont ih1 ih2
  | loopBrk _ ih => exact .loopBrk ih
  | loopExit _ hx ih => exact .loopExit ih hx
  | vloopNext _ _ ih1 ih2 => exact .vloopNext ih1 ih2
  | vloopVal _ ih => exact .vloopVal ih
  | vloopExit _ hx ih => exact .vloopExit ih hx
  | stopYes h => exact .stopYes h
  | stopNo h => exact .stopNo h
  | brk => exact .brk
  | cont => exact .cont
  | brkv => exact .brkv
  | ret => exact .ret

theorem callC_mono {O1 O2 : Oracle St H} (hO : Sub O1 O2) {fd : FunDef} {vs : List Word} {st : St}
    {r : Res St H} (h : CallC O1 fd vs st r) : CallC O2 fd vs st r := by
  cases h with
  | done e => exact .done (execC_mono hO e)
  | ret e => exact .ret (execC_mono hO e)
  | halt e => exact .halt (execC_mono hO e)

/-! ## Programs -/

/-- Yul program semantics up to call depth `n`: builtins `B` for names
without a definition, the Yul bodies `fs` otherwise. -/
def ProgY (B : Oracle St H) (fs : Name → Option FunDef) : Nat → Oracle St H
  | 0 => fun f vs st r => fs f = none ∧ B f vs st r
  | n + 1 => fun f vs st r =>
      (fs f = none ∧ B f vs st r) ∨ ∃ fd, fs f = some fd ∧ CallY (ProgY B fs n) fd vs st r

/-- The same for the lowered program. -/
def ProgC (B : Oracle St H) (fs : Name → Option FunDef) : Nat → Oracle St H
  | 0 => fun f vs st r => fs f = none ∧ B f vs st r
  | n + 1 => fun f vs st r =>
      (fs f = none ∧ B f vs st r) ∨ ∃ fd, fs f = some fd ∧ CallC (ProgC B fs n) fd vs st r

theorem prog_sub (B : Oracle St H) (fs : Name → Option FunDef) : ∀ n, Sub (ProgY B fs n) (ProgC B fs n)
  | 0 => fun _ _ _ _ h => h
  | n + 1 => fun f vs st r h => by
      simp only [ProgY] at h
      simp only [ProgC]
      rcases h with hb | ⟨fd, hf, hc⟩
      · exact Or.inl hb
      · exact Or.inr ⟨fd, hf, callC_mono (prog_sub B fs n) (call_correct hc)⟩

/-- **Program correctness.** Any execution of a Yul statement under the
program's semantics (any call depth) is simulated by its lowering under the
lowered program's semantics. -/
theorem program_correct {B : Oracle St H} {fs : Name → Option FunDef} {n : Nat}
    {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY (ProgY B fs n) y st s o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B fs n) c st (lowerS false s) oc ∧ Rel false o oc := by
  obtain ⟨oc, e, r⟩ := lower_correct h false c hc
  exact ⟨oc, execC_mono (prog_sub B fs n) e, r⟩

end Hyperdrive
