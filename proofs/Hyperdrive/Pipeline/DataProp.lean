import Hyperdrive.Pipeline.Passes

/-!
# Child-offset propagation (`crates/hd-lower/src/dataprop.rs`), as a whole pass

The lowering turns `datacopy(t, dataoffset("Child"), s)` into
`rt::create::prepare` by syntax. solc's optimizer may bind the offset to a
variable (`let _4 := dataoffset("Conduit_1036")`, Seaport's
ConduitController) and copy from the variable, which hides the child. The
pass puts the call back at every read of such a variable.

Rule D1: `let x := dataoffset(l)` with `l` a literal and `x` never
assigned in its function body (or the top-level code): every read of `x`
in its scope becomes `dataoffset(l)`; the declaration stays. `dpProg`
transcribes `propagate_object`: `dpE` is `Prop::expr`, `dpS` / `dpL`
`Prop::stmt` / `block`, `offOf` `offset_of`, and the assigned set is
Fold.lean's `asgL` (`collect_assigned`).

`dataprop_correct`: on a well-scoped program (`wfB`, as for folding) with no
function named `dataoffset` (`dpB`, dataprop.rs `applies`), over builtins
in which `dataoffset(l)` returns the constant `dv l` in the same state and
nothing else (`DataConst`; the runtime's `rt::ctx::dataoffset()` returns 0,
and on the EVM the assembler writes the object's offset), the rewritten
program has the original's executions, with the same outcomes and final
states, at every call depth. The simulation keeps both programs in the same
environment and state; the invariant (`DInv`) says every recorded variable
is in scope, never assigned, and holds `dv l`. `dataG` is the pass with its
check (dataprop.rs `propagate_object`), and `passes_data_correct` /
`pipeline_data_correct` compose it with `passes::run`'s other passes and
the lowering.
-/

namespace Hyperdrive.PipelineProof.DataProp

open Hyperdrive Hyperdrive.PipelineProof

variable {St H : Type}

/-! ## The pass, transcribed -/

/-- Variables in scope bound to `dataoffset(l)`: `l` (`Prop::offsets`). -/
abbrev Offs := Name → Option Word

def Offs.set (K : Offs) (x : Name) (l : Word) : Offs := fun z => if z = x then some l else K z

/-- `dataoffset(l)`. -/
def offE (l : Word) : Expr := .call "dataoffset" [.lit l]

/-- `offset_of`. -/
def offOf : Expr → Option Word
  | .call f [.lit l] => if f = "dataoffset" then some l else none
  | _ => none

mutual
/-- `Prop::expr`. -/
def dpE (K : Offs) : Expr → Expr
  | .lit v => .lit v
  | .var x =>
    match K x with
    | some l => offE l
    | none => .var x
  | .call f args => .call f (dpEs K args)
def dpEs (K : Offs) : List Expr → List Expr
  | [] => []
  | e :: es => dpE K e :: dpEs K es
end

mutual
/-- `Prop::stmt` with assigned set `A` and bindings `K`: the statement and
the bindings after it. -/
def dpS (A : List Name) (K : Offs) : Stmt → Offs × Stmt
  | .block ss => (K, .block (dpL A K ss).2)
  | .letv xs e =>
    match xs, e.map (dpE K) with
    | [x], some e' =>
      match offOf e' with
      | some l => if x ∈ A then (K, .letv [x] (some e')) else (K.set x l, .letv [x] (some e'))
      | none => (K, .letv [x] (some e'))
    | _, e' => (K, .letv xs e')
  | .assign xs e => (K, .assign xs (dpE K e))
  | .expr e => (K, .expr (dpE K e))
  | .if_ c b => (K, .if_ (dpE K c) (dpL A K b).2)
  | .switch e cs d => (K, .switch (dpE K e) (dpCases A K cs) (dpOpt A K d))
  | .for_ i c p b =>
    (K, .for_ (dpL A K i).2 (dpE (dpL A K i).1 c) (dpL A (dpL A K i).1 p).2 (dpL A (dpL A K i).1 b).2)
  | .loop_ c p b => (K, .loop_ (dpE K c) (dpL A K p).2 (dpL A K b).2)
  | .brk => (K, .brk)
  | .cont => (K, .cont)
  | .leave => (K, .leave)
/-- `Prop::block` without its scope: the bindings flow to the end. -/
def dpL (A : List Name) (K : Offs) : List Stmt → Offs × List Stmt
  | [] => (K, [])
  | s :: ss => ((dpL A (dpS A K s).1 ss).1, (dpS A K s).2 :: (dpL A (dpS A K s).1 ss).2)
def dpCases (A : List Name) (K : Offs) : List (Word × List Stmt) → List (Word × List Stmt)
  | [] => []
  | (u, b) :: cs => (u, (dpL A K b).2) :: dpCases A K cs
def dpOpt (A : List Name) (K : Offs) : Option (List Stmt) → Option (List Stmt)
  | none => none
  | some b => some (dpL A K b).2
end

/-- `scope`: a function body or the top-level code, with its own assigned
set and no bindings. -/
def dpBody (ss : List Stmt) : List Stmt := (dpL (asgL ss) (fun _ => none) ss).2

def dpFd (fd : FunDef) : FunDef := { fd with body := dpBody fd.body }

def dpProg (p : Program) : Program :=
  { code := dpBody p.code, fns := p.fns.map fun nf => (nf.1, dpFd nf.2) }

/-- dataprop.rs `applies`: the folding check and no function named
`dataoffset`. -/
def dpB (p : Program) : Bool := wfB p && p.fns.all fun q => q.1 != "dataoffset"

/-- dataprop.rs `propagate_object`: the pass when its check passes. -/
def dataG (p : Program) : Program := if dpB p then dpProg p else p

/-! ## The hypothesis and the invariant -/

/-- `dataoffset(l)` returns `dv l` in the same state, and nothing else. -/
def DataConst (O : Oracle St H) (dv : Word → Word) : Prop :=
  ∀ l st r, O "dataoffset" [l] st r ↔ r = .val st [dv l]

/-- Every recorded variable is in scope, never assigned, and holds `dv l`. -/
def DInv (dv : Word → Word) (A Γ : List Name) (K : Offs) (y : Name → Word) : Prop :=
  ∀ x l, K x = some l → x ∈ Γ ∧ x ∉ A ∧ y x = dv l

/-- What holds after a statement: after a normal end the invariant of the
scope after it (`Γ'`, `K'`), after `break`, `continue` or `leave` the one
before it, after a halt nothing. -/
def DPost (dv : Word → Word) (A Γ : List Name) (K : Offs) (Γ' : List Name) (K' : Offs) :
    OutY St H → Prop
  | .normal y _ => DInv dv A Γ' K' y
  | .brk y _ => DInv dv A Γ K y
  | .cont y _ => DInv dv A Γ K y
  | .leave y _ => DInv dv A Γ K y
  | .halt _ _ => True

section
variable {dv : Word → Word}

theorem dinv_dom {A Γ : List Name} {K : Offs} {y : Name → Word} (h : DInv dv A Γ K y) :
    ∀ x l, K x = some l → x ∈ Γ := fun x l hk => (h x l hk).1

/-- Leaving a scope: declarations `D` (disjoint from `Γ`) are forgotten. -/
theorem dinv_weaken {A Γ D : List Name} {K K' : Offs} {y : Name → Word}
    (hdom : ∀ x l, K x = some l → x ∈ Γ) (hfr : ∀ x, x ∉ D → K' x = K x) (hdis : ∀ x ∈ D, x ∉ Γ)
    (h : DInv dv A (Γ ++ D) K' y) : DInv dv A Γ K y := by
  intro x l hk
  have hx := hdom x l hk
  have hk' : K' x = some l := by rw [hfr x (fun hd => hdis x hd hx)]; exact hk
  obtain ⟨_, hA, hy⟩ := h x l hk'
  exact ⟨hx, hA, hy⟩

/-- `let xs := ..` of variables not in scope. -/
theorem dinv_let {A Γ xs : List Name} {K : Offs} {y : Name → Word} {vs : List Word}
    (h : DInv dv A Γ K y) (hx : ∀ x ∈ xs, x ∉ Γ) : DInv dv A (Γ ++ xs) K (upd y xs vs) := by
  intro x l hk
  obtain ⟨hg, hA, hy⟩ := h x l hk
  refine ⟨List.mem_append_left _ hg, hA, ?_⟩
  rw [upd_not_mem y xs vs x (fun hm => hx x hm hg)]; exact hy

/-- Assignment to variables never recorded (they are assigned). -/
theorem dinv_assign {A Γ xs : List Name} {K : Offs} {y : Name → Word} {vs : List Word}
    (h : DInv dv A Γ K y) (hA : ∀ x ∈ xs, x ∈ A) : DInv dv A Γ K (upd y xs vs) := by
  intro x l hk
  obtain ⟨hg, hnA, hy⟩ := h x l hk
  refine ⟨hg, hnA, ?_⟩
  rw [upd_not_mem y xs vs x (fun hm => hnA (hA x hm))]; exact hy

/-- D1: `let x := dataoffset(l)` recorded. -/
theorem dinv_set {A Γ : List Name} {K : Offs} {y : Name → Word} {x : Name} {l : Word}
    (h : DInv dv A Γ K y) (hx : x ∉ Γ) (hA : x ∉ A) :
    DInv dv A (Γ ++ [x]) (K.set x l) (upd y [x] [dv l]) := by
  intro z u hk
  simp only [Offs.set] at hk
  by_cases hz : z = x
  · subst hz; simp at hk; subst hk
    exact ⟨by simp, hA, by simp [upd]⟩
  · rw [if_neg hz] at hk
    obtain ⟨hg, hnA, hy⟩ := h z u hk
    exact ⟨List.mem_append_left _ hg, hnA, by simp [upd, hz, hy]⟩

theorem dinv_init (A Γ : List Name) (y : Name → Word) : DInv dv A Γ (fun _ => none) y :=
  fun _ _ h => by simp at h

end

/-! ## Expressions -/

def dpC (K : Offs) : Code → Code
  | .one e => .one (dpE K e)
  | .args es => .args (dpEs K es)

section
variable {O1 O2 : Oracle St H} {dv : Word → Word}

/-- `dataoffset(l)` evaluates to `dv l` under `O2`. -/
theorem ev_off (h2 : ∀ l st, O2 "dataoffset" [l] st (.val st [dv l])) (y : Name → Word) (st : St) (l : Word) :
    Ev O2 y st (.one (offE l)) (.val st [dv l]) :=
  .call (.cons .nil .lit) (h2 l st)

/-- The rewritten expression has the original's result. -/
theorem ev_dp (h2 : ∀ l st, O2 "dataoffset" [l] st (.val st [dv l])) (hS : Sub O1 O2)
    {A Γ : List Name} {K : Offs} {y : Name → Word} (hI : DInv dv A Γ K y) {st : St} {k : Code}
    {r : Res St H} (h : Ev O1 y st k r) : Ev O2 y st (dpC K k) r := by
  induction h with
  | lit => exact .lit
  | @var st x =>
    simp only [dpC, dpE]
    cases hk : K x with
    | some l =>
      obtain ⟨_, _, hv⟩ := hI x l hk
      rw [hv]; exact ev_off h2 y st l
    | none => exact .var
  | call _ ho ih => exact .call ih (hS _ _ _ _ ho)
  | callHalt _ ih => exact .callHalt ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | haltTail _ ih => exact .haltTail ih
  | haltHead _ _ ih1 ih2 => exact .haltHead ih1 ih2

theorem ev_dpE (h2 : ∀ l st, O2 "dataoffset" [l] st (.val st [dv l])) (hS : Sub O1 O2)
    {A Γ : List Name} {K : Offs} {y : Name → Word} (hI : DInv dv A Γ K y) {st : St} {e : Expr}
    {r : Res St H} (h : Ev O1 y st (.one e) r) : Ev O2 y st (.one (dpE K e)) r :=
  ev_dp h2 hS hI h

theorem dpE_lit_inv {K : Offs} : ∀ {a : Expr} {v : Word}, dpE K a = .lit v → a = .lit v
  | .lit _, _, h => by simp only [dpE] at h; rw [h]
  | .var x, _, h => by
    simp only [dpE] at h
    split at h <;> simp [offE] at h
  | .call _ _, _, h => by simp [dpE] at h

/-- A rewritten expression that is `dataoffset(l)` was that call or a
variable recorded for `l`. -/
theorem dpE_off_inv {K : Offs} {e : Expr} {l : Word} (h : offOf (dpE K e) = some l) :
    dpE K e = offE l ∧ (e = offE l ∨ ∃ z, e = .var z ∧ K z = some l) := by
  cases e with
  | lit v => simp [dpE, offOf] at h
  | var x =>
    simp only [dpE] at h ⊢
    cases hk : K x with
    | some l' =>
      rw [hk] at h
      simp only [offE, offOf, if_pos] at h
      cases h
      exact ⟨rfl, Or.inr ⟨x, rfl, hk⟩⟩
    | none => rw [hk] at h; simp [offOf] at h
  | call f args =>
    simp only [dpE] at h ⊢
    match args, h with
    | [a], h =>
      simp only [dpEs] at h ⊢
      cases ha : dpE K a with
      | lit u =>
        rw [ha] at h
        simp only [offOf] at h
        split at h
        · rename_i hf
          cases h; subst hf
          rw [dpE_lit_inv ha]
          exact ⟨rfl, Or.inl rfl⟩
        · cases h
      | var _ => rw [ha] at h; simp [offOf] at h
      | call _ _ => rw [ha] at h; simp [offOf] at h
    | [], h => simp [dpEs, offOf] at h
    | _ :: _ :: _, h => simp [dpEs, offOf] at h

/-- Under `O1`, a variable-or-call the rewrite turned into `dataoffset(l)`
evaluates to `dv l` in the same state. -/
theorem ev_off_val (h1 : ∀ l st r, O1 "dataoffset" [l] st r → r = .val st [dv l])
    {A Γ : List Name} {K : Offs} {y : Name → Word} (hI : DInv dv A Γ K y) {e : Expr} {l : Word}
    (he : e = offE l ∨ ∃ z, e = .var z ∧ K z = some l) {st : St} {r : Res St H}
    (h : Ev O1 y st (.one e) r) : r = .val st [dv l] := by
  rcases he with rfl | ⟨z, rfl, hk⟩
  · cases h with
    | call ha ho =>
      cases ha with
      | cons hn hl => cases hn; cases hl; exact h1 l _ _ ho
    | callHalt ha =>
      cases ha with
      | haltHead hn hl => cases hn; cases hl
      | haltTail hn => cases hn
  · cases h
    rw [(hI z l hk).2.2]

end

/-! ## Statements -/

theorem dpS_frame (A : List Name) (K : Offs) (s : Stmt) (x : Name) (hx : x ∉ declS s) :
    (dpS A K s).1 x = K x := by
  cases s with
  | letv xs e =>
    simp only [dpS]
    split
    · split
      · split
        · rfl
        · simp only [declS, List.mem_singleton] at hx
          simp [Offs.set, hx]
      · rfl
    · rfl
  | _ => rfl

theorem dpL_frame (A : List Name) : ∀ (K : Offs) (ss : List Stmt) (x : Name), x ∉ declL ss →
    (dpL A K ss).1 x = K x
  | K, [], x, _ => rfl
  | K, s :: ss, x, hx => by
    simp only [declL, List.mem_append, not_or] at hx
    simp only [dpL]
    rw [dpL_frame A _ ss x hx.2, dpS_frame A K s x hx.1]

/-- `Prop::block` with its scope, for the induction: a block's bindings at
its end. -/
def dpT (A : List Name) (K : Offs) : Stmt → Offs × Stmt
  | .block ss => ((dpL A K ss).1, .block (dpL A K ss).2)
  | s => dpS A K s

theorem dpT_snd (A : List Name) (K : Offs) (s : Stmt) : (dpT A K s).2 = (dpS A K s).2 := by
  cases s <;> rfl

theorem select_dp (A : List Name) (K : Offs) (v : Word) (d : Option (List Stmt)) :
    ∀ cs : List (Word × List Stmt),
      select v (dpCases A K cs) (dpOpt A K d) = (select v cs d).map fun b => (dpL A K b).2
  | [] => by cases d <;> rfl
  | (u, b) :: cs => by
    simp only [dpCases, select]
    split
    · rfl
    · exact select_dp A K v d cs

section
variable {dv : Word → Word}

theorem post_mono {A Γ1 Γ Γ1' Γ' : List Name} {K1 K K1' K' : Offs} {o : OutY St H}
    (hab : ∀ y, DInv dv A Γ1 K1 y → DInv dv A Γ K y)
    (hn : ∀ y, DInv dv A Γ1' K1' y → DInv dv A Γ' K' y)
    (m : DPost dv A Γ1 K1 Γ1' K1' o) : DPost dv A Γ K Γ' K' o := by
  cases o <;> simp only [DPost] at m ⊢
  all_goals first | exact hn _ m | exact hab _ m | trivial

theorem wk_block {A Γ : List Name} {K : Offs} {ss : List Stmt}
    (hdom : ∀ x l, K x = some l → x ∈ Γ) (hsc : ScL Γ ss) :
    ∀ y, DInv dv A (Γ ++ declL ss) (dpL A K ss).1 y → DInv dv A Γ K y :=
  fun _ h => dinv_weaken hdom (dpL_frame A K ss) (scL_decl hsc) h

/-- From the block form of `s` to `Prop::stmt`'s. -/
theorem toS {A Γ : List Name} {K : Offs} {s : Stmt} {o : OutY St H} (hsc : ScS Γ s)
    (hdom : ∀ x l, K x = some l → x ∈ Γ)
    (h : DPost dv A Γ K (Γ ++ declT s) (dpT A K s).1 o) :
    DPost dv A Γ K (Γ ++ declS s) (dpS A K s).1 o := by
  cases s with
  | block ss =>
    simp only [dpS, declS, List.append_nil]
    simp only [dpT, declT] at h
    exact post_mono (fun _ h => h) (wk_block hdom hsc) h
  | _ => simpa only [dpT, declT, declS] using h

theorem next_post {A Γ Γ' : List Name} {K K' : Offs} {ob : OutY St H} {y2 : Name → Word} {st2 : St}
    (hw : ∀ y, DInv dv A Γ' K' y → DInv dv A Γ K y) (m : DPost dv A Γ K Γ' K' ob) (hn : ob.next y2 st2) :
    DInv dv A Γ K y2 := by
  cases ob <;> simp only [DPost, OutY.next] at m hn ⊢
  · obtain ⟨rfl, rfl⟩ := hn; exact hw _ m
  · obtain ⟨rfl, rfl⟩ := hn; exact m
  all_goals exact hn.elim

variable {O1 O2 : Oracle St H} {A : List Name}

theorem asgOK_sub {s : Stmt} (ha : AsgOK A s) {l : List Name} (hl : ∀ x ∈ l, x ∈ asgS s) :
    ∀ x ∈ l, x ∈ A := fun x hx => ha x (hl x hx)

/-- **Rewriting a statement.** Every execution of `s` under `O1` from an
environment in the invariant is an execution of the rewritten statement
under `O2`, with the same outcome, after which the invariant holds. -/
theorem dp_stmt (h1 : ∀ l st r, O1 "dataoffset" [l] st r → r = .val st [dv l])
    (h2 : ∀ l st, O2 "dataoffset" [l] st (.val st [dv l])) (hS : Sub O1 O2)
    {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O1 y st s o) :
    ∀ Γ K, ScS Γ s → AsgOK A s → DInv dv A Γ K y →
      ExecY O2 y st (dpT A K s).2 o ∧ DPost dv A Γ K (Γ ++ declT s) (dpT A K s).1 o := by
  induction h with
  | blockNil =>
    intro Γ K _ _ hI
    exact ⟨.blockNil, by simpa [dpT, dpL, declT, declL, DPost] using hI⟩
  | @blockCons y st y1 st1 s ss o _ _ ih1 ih2 =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS, ScL] at hsc
    have ha1 : AsgOK A s := asgOK_sub ha (by intro x hx; simp [asgS, asgL, hx])
    have ha2 : AsgOK A (.block ss) := asgOK_sub ha (by intro x hx; simp only [asgS] at hx; simp [asgS, asgL, hx])
    obtain ⟨e1, m1⟩ := ih1 Γ K hsc.1 ha1 hI
    have m1' := toS hsc.1 hdom m1
    simp only [DPost] at m1'
    obtain ⟨e2, m2⟩ := ih2 (Γ ++ declS s) (dpS A K s).1 hsc.2 ha2 m1'
    refine ⟨?_, ?_⟩
    · simp only [dpT, dpL] at e2 ⊢
      rw [dpT_snd] at e1
      exact .blockCons e1 e2
    · simp only [dpT, declT, declL, List.append_assoc, dpL] at m2 ⊢
      exact post_mono (fun _ h => dinv_weaken hdom (dpS_frame A K s) (scS_decl hsc.1) h) (fun _ h => h) m2
  | @blockAbrupt y st s ss o _ hab ih =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS, ScL] at hsc
    have ha1 : AsgOK A s := asgOK_sub ha (by intro x hx; simp [asgS, asgL, hx])
    obtain ⟨e1, m1⟩ := ih Γ K hsc.1 ha1 hI
    have m1' := toS hsc.1 hdom m1
    refine ⟨?_, ?_⟩
    · simp only [dpT, dpL]
      rw [dpT_snd] at e1
      exact .blockAbrupt e1 hab
    · cases o <;> simp only [OutY.abrupt] at hab <;> simp only [DPost] at m1' ⊢ <;> exact m1'
  | @letSome y st st1 xs e vs he hl =>
    intro Γ K hsc ha hI
    simp only [ScS] at hsc
    have he' := ev_dpE h2 hS hI he
    have hsame : ∀ K', DInv dv A (Γ ++ xs) K' (upd y xs vs) →
        (dpS A K (.letv xs (some e))).2 = .letv xs (some (dpE K e)) →
        (dpS A K (.letv xs (some e))).1 = K' →
        ExecY O2 y st (dpT A K (.letv xs (some e))).2 (.normal (upd y xs vs) st1) ∧
          DPost dv A Γ K (Γ ++ declT (.letv xs (some e))) (dpT A K (.letv xs (some e))).1
            (OutY.normal (H := H) (upd y xs vs) st1) := by
      intro K' hI' hs hk
      refine ⟨?_, ?_⟩
      · simp only [dpT]; rw [hs]; exact .letSome he' hl
      · simp only [dpT, declT, DPost]; rw [hk]; exact hI'
    match xs, hl, hsc, hsame with
    | [x], hl, hsc, hsame =>
      cases ho : offOf (dpE K e) with
      | none =>
        apply hsame K (dinv_let hI hsc.1)
        · simp only [dpS, Option.map, ho]
        · simp only [dpS, Option.map, ho]
      | some l =>
        by_cases hA : x ∈ A
        · apply hsame K (dinv_let hI hsc.1)
          · simp only [dpS, Option.map, ho, if_pos hA]
          · simp only [dpS, Option.map, ho, if_pos hA]
        · obtain ⟨_, hfrom⟩ := dpE_off_inv ho
          have hr := ev_off_val h1 hI hfrom he
          injection hr with e1 e2
          subst e1 e2
          apply hsame (K.set x l) (dinv_set hI (hsc.1 x (by simp)) hA)
          · simp only [dpS, Option.map, ho, if_neg hA]
          · simp only [dpS, Option.map, ho, if_neg hA]
    | [], hl, hsc, hsame =>
      exact hsame K (dinv_let hI hsc.1) (by simp [dpS]) (by simp [dpS])
    | x1 :: x2 :: xs, hl, hsc, hsame =>
      exact hsame K (dinv_let hI hsc.1) (by simp [dpS]) (by simp [dpS])
  | @letNone y st xs =>
    intro Γ K hsc _ hI
    simp only [ScS] at hsc
    have hs : (dpS A K (.letv xs none)).2 = .letv xs none ∧ (dpS A K (.letv xs none)).1 = K := by
      match xs with
      | [x] => simp [dpS]
      | [] => simp [dpS]
      | _ :: _ :: _ => simp [dpS]
    refine ⟨?_, ?_⟩
    · simp only [dpT]; rw [hs.1]; exact .letNone
    · simp only [dpT, declT, DPost]; rw [hs.2]; exact dinv_let hI hsc.1
  | @letHalt y st st1 xs e hh he =>
    intro Γ K hsc _ hI
    have he' := ev_dpE h2 hS hI he
    have hs : (dpS A K (.letv xs (some e))).2 = .letv xs (some (dpE K e)) := by
      match xs with
      | [x] =>
        simp only [dpS, Option.map]
        split <;> (try split) <;> rfl
      | [] => simp [dpS]
      | _ :: _ :: _ => simp [dpS]
    refine ⟨?_, ?_⟩
    · simp only [dpT]; rw [hs]; exact .letHalt he'
    · simp only [DPost]
  | @assign y st st1 xs e vs he hl =>
    intro Γ K hsc ha hI
    have he' := ev_dpE h2 hS hI he
    refine ⟨?_, ?_⟩
    · simp only [dpT, dpS]; exact .assign he' hl
    · simp only [dpT, dpS, declT, List.append_nil, DPost]
      exact dinv_assign hI (fun x hx => ha x (by simpa [asgS] using hx))
  | @assignHalt y st st1 xs e hh he =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .assignHalt (ev_dpE h2 hS hI he), by simp only [DPost]⟩
  | @expr y st st1 e he =>
    intro Γ K _ _ hI
    refine ⟨by simp only [dpT, dpS]; exact .expr (ev_dpE h2 hS hI he), ?_⟩
    simp only [dpT, dpS, declT, List.append_nil, DPost]; exact hI
  | @exprHalt y st st1 e hh he =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .exprHalt (ev_dpE h2 hS hI he), by simp only [DPost]⟩
  | @ifFalse y st st1 c b he =>
    intro Γ K _ _ hI
    refine ⟨by simp only [dpT, dpS]; exact .ifFalse (ev_dpE h2 hS hI he), ?_⟩
    simp only [dpT, dpS, declT, List.append_nil, DPost]; exact hI
  | @ifTrue y st st1 c b v o he hv _ ih =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS] at hsc
    obtain ⟨eb, mb⟩ := ih Γ K hsc.2 (fun x hx => ha x (by simpa [asgS] using hx)) hI
    simp only [dpT, declT] at eb mb
    refine ⟨by simp only [dpT, dpS]; exact .ifTrue (ev_dpE h2 hS hI he) hv eb, ?_⟩
    simp only [dpT, dpS, declT, List.append_nil]
    exact post_mono (fun _ h => h) (wk_block hdom hsc.2) mb
  | @ifHalt y st st1 c b hh he =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .ifHalt (ev_dpE h2 hS hI he), by simp only [DPost]⟩
  | @switchHit y st st1 e cs d v b o he hs _ ih =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS] at hsc
    have hsb : ScL Γ b := scl_select hsc.2.1 hsc.2.2 hs
    obtain ⟨eb, mb⟩ := ih Γ K hsb
      (fun x hx => ha x (by simp only [asgS] at hx ⊢; exact asg_select hs x hx)) hI
    simp only [dpT, declT] at eb mb
    have hsel : select v (dpCases A K cs) (dpOpt A K d) = some (dpL A K b).2 := by
      rw [select_dp, hs]; rfl
    refine ⟨by simp only [dpT, dpS]; exact .switchHit (ev_dpE h2 hS hI he) hsel eb, ?_⟩
    simp only [dpT, dpS, declT, List.append_nil]
    exact post_mono (fun _ h => h) (wk_block hdom hsb) mb
  | @switchMiss y st st1 e cs d v he hs =>
    intro Γ K _ _ hI
    have hsel : select v (dpCases A K cs) (dpOpt A K d) = none := by
      rw [select_dp, hs]; rfl
    refine ⟨by simp only [dpT, dpS]; exact .switchMiss (ev_dpE h2 hS hI he) hsel, ?_⟩
    simp only [dpT, dpS, declT, List.append_nil, DPost]; exact hI
  | @switchHalt y st st1 e cs d hh he =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .switchHalt (ev_dpE h2 hS hI he), by simp only [DPost]⟩
  | brk =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .brk, by simp only [DPost]; exact hI⟩
  | cont =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .cont, by simp only [DPost]; exact hI⟩
  | leave =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .leave, by simp only [DPost]; exact hI⟩
  | @for_ y st y1 st1 i c p b o _ _ ihi ihl =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS] at hsc
    obtain ⟨ei, mi⟩ := ihi Γ K hsc.1 (fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])) hI
    simp only [dpT, declT, DPost] at ei mi
    obtain ⟨el, ml⟩ := ihl (Γ ++ declL i) (dpL A K i).1 ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2⟩
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) mi
    simp only [dpT, dpS] at el
    refine ⟨by simp only [dpT, dpS]; exact .for_ ei el, ?_⟩
    simp only [dpT, dpS, declT, List.append_nil] at ml ⊢
    exact post_mono (wk_block hdom hsc.1) (wk_block hdom hsc.1) ml
  | @forExit y st i c p b o _ hx ih =>
    intro Γ K hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨ei, mi⟩ := ih Γ K hsc.1 (fun x hx => ha x (by simp only [asgS] at hx ⊢; simp [hx])) hI
    simp only [dpT, declT] at ei mi
    refine ⟨by simp only [dpT, dpS]; exact .forExit ei hx, ?_⟩
    cases o <;> simp only [OutY.exit] at hx <;> simp only [DPost] at mi ⊢ <;> exact mi
  | @loopDone y st st1 c p b he =>
    intro Γ K _ _ hI
    refine ⟨by simp only [dpT, dpS]; exact .loopDone (ev_dpE h2 hS hI he), ?_⟩
    simp only [dpT, dpS, declT, List.append_nil, DPost]; exact hI
  | @loopHalt y st st1 c p b hh he =>
    intro Γ K _ _ hI
    exact ⟨by simp only [dpT, dpS]; exact .loopHalt (ev_dpE h2 hS hI he), by simp only [DPost]⟩
  | @loopNext y st st1 y2 st2 y3 st3 c p b v ob o he hv _ hn _ _ ihb ihp ihl =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    have hsc0 := hsc
    simp only [ScS] at hsc
    obtain ⟨eb, mb⟩ := ihb Γ K hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [dpT, declT] at eb mb
    have hI2 := next_post (wk_block hdom hsc.2.2) mb hn
    obtain ⟨ep, mp⟩ := ihp Γ K hsc.2.1
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI2
    simp only [dpT, declT, DPost] at ep mp
    obtain ⟨el, ml⟩ := ihl Γ K hsc0 ha (wk_block hdom hsc.2.1 _ mp)
    simp only [dpT, dpS] at el ml ⊢
    exact ⟨.loopNext (ev_dpE h2 hS hI he) hv eb hn ep el, ml⟩
  | @loopBreak y st st1 y2 st2 c p b v he hv _ ihb =>
    intro Γ K hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨eb, mb⟩ := ihb Γ K hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [dpT, DPost] at eb mb
    refine ⟨by simp only [dpT, dpS]; exact .loopBreak (ev_dpE h2 hS hI he) hv eb, ?_⟩
    simp only [dpT, dpS, declT, List.append_nil, DPost]; exact mb
  | @loopBodyExit y st st1 c p b v o he hv _ hx ihb =>
    intro Γ K hsc ha hI
    simp only [ScS] at hsc
    obtain ⟨eb, mb⟩ := ihb Γ K hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [dpT, declT] at eb mb
    refine ⟨by simp only [dpT, dpS]; exact .loopBodyExit (ev_dpE h2 hS hI he) hv eb hx, ?_⟩
    cases o <;> simp only [OutY.exit] at hx <;> simp only [DPost] at mb ⊢ <;> exact mb
  | @loopPostExit y st st1 y2 st2 c p b v ob o he hv _ hn _ hx ihb ihp =>
    intro Γ K hsc ha hI
    have hdom := dinv_dom hI
    simp only [ScS] at hsc
    obtain ⟨eb, mb⟩ := ihb Γ K hsc.2.2
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI
    simp only [dpT, declT] at eb mb
    have hI2 := next_post (wk_block hdom hsc.2.2) mb hn
    obtain ⟨ep, mp⟩ := ihp Γ K hsc.2.1
      (fun x hx => ha x (by simp only [asgS, List.mem_append] at hx ⊢; first | simp [hx] | (rcases hx with hx | hx <;> simp [hx]))) hI2
    simp only [dpT, declT] at ep mp
    refine ⟨by simp only [dpT, dpS]; exact .loopPostExit (ev_dpE h2 hS hI he) hv eb hn ep hx, ?_⟩
    cases o <;> simp only [OutY.exit] at hx <;> simp only [DPost] at mp ⊢ <;> exact mp

end

/-! ## Functions and programs -/

section
variable {dv : Word → Word}

/-- **Rewriting a function.** A call of the rewritten function has the
original's results. -/
theorem dp_call {O1 O2 : Oracle St H} (h1 : ∀ l st r, O1 "dataoffset" [l] st r → r = .val st [dv l])
    (h2 : ∀ l st, O2 "dataoffset" [l] st (.val st [dv l])) (hS : Sub O1 O2) {fd : FunDef}
    (hsc : ScL (fd.params ++ fd.rets) fd.body) {vs : List Word} {st : St} {r : Res St H}
    (h : CallY O1 fd vs st r) : CallY O2 (dpFd fd) vs st r := by
  have hA : AsgOK (asgL fd.body) (.block fd.body) := fun x hx => by simpa [asgS] using hx
  have run : ∀ {o : OutY St H}, ExecY O1 (frameY fd vs) st (.block fd.body) o →
      ExecY O2 (frameY fd vs) st (.block (dpFd fd).body) o := fun he =>
    (dp_stmt (dv := dv) h1 h2 hS he (fd.params ++ fd.rets) (fun _ => none) hsc hA (dinv_init _ _ _)).1
  cases h with
  | done he => exact .done (run he)
  | leave he => exact .leave (run he)
  | halt he => exact .halt (run he)

theorem fs_dpProg (p : Program) (f : Name) : (dpProg p).fs f = (p.fs f).map dpFd :=
  lookup_map_snd dpFd f p.fns

theorem dpB_wf {p : Program} (h : dpB p = true) : wfB p = true := by
  simp only [dpB, Bool.and_eq_true] at h; exact h.1

theorem dpB_none {p : Program} (h : dpB p = true) : p.fs "dataoffset" = none := by
  simp only [dpB, Bool.and_eq_true, List.all_eq_true] at h
  cases hf : p.fs "dataoffset" with
  | none => rfl
  | some fd =>
    have := h.2 _ (lookup_mem' hf)
    simp at this

/-- The program semantics inherits `DataConst` from the builtins when no
function is named `dataoffset`. -/
theorem dataConst_prog {B : Oracle St H} {fs : Name → Option FunDef} (hB : DataConst B dv)
    (hn : fs "dataoffset" = none) : ∀ n, DataConst (ProgY B fs n) dv
  | 0 => fun l st r => by
    simp only [ProgY, hn, true_and]; exact hB l st r
  | n + 1 => fun l st r => by
    simp only [ProgY, hn, true_and, reduceCtorEq, false_and, exists_false, or_false]
    exact hB l st r

/-- **Child-offset propagation is correct.** For a program passing the
pass's check, over builtins in which `dataoffset(l)` is the constant
`dv l` (`DataConst`), the rewritten program has every execution of the
original: same outcomes, same final states, at every call depth. -/
theorem dataprop_correct {B : Oracle St H} (hB : DataConst B dv) {p : Program} (hd : dpB p = true) :
    Simulates B Eq Eq p (dpProg p) := by
  have hsc : Scoped p := scopedB_fold (by
    have := dpB_wf hd; simp only [wfB, Bool.and_eq_true] at this; exact this.1)
  have hn := dpB_none hd
  have hn' : (dpProg p).fs "dataoffset" = none := by rw [fs_dpProg, hn]; rfl
  have hsub : ∀ n, Sub (ProgY B p.fs n) (ProgY B (dpProg p).fs n) :=
    prog_sub_of (fun f h => by rw [fs_dpProg, h]; rfl)
      (fun n hs f fd vs st r hf hc =>
        ⟨dpFd fd, by rw [fs_dpProg, hf]; rfl,
          dp_call (dv := dv) (fun l st r h => ((dataConst_prog hB hn n) l st r).1 h)
            (fun l st => ((dataConst_prog hB hn' n) l st _).2 rfl) hs (hsc.2 f fd hf) hc⟩)
  intro n y st st' o hin he
  subst hin
  refine ⟨o, ?_, ?_⟩
  · exact (dp_stmt (A := asgL p.code) (dv := dv) (fun l st r h => ((dataConst_prog hB hn n) l st r).1 h)
      (fun l st => ((dataConst_prog hB hn' n) l st _).2 rfl) (hsub n) he [] (fun _ => none) hsc.1
      (fun x hx => by simpa [asgS] using hx) (dinv_init _ _ _)).1
  · cases o <;> simp [OutObs]

/-- `dataG`: the pass with its check. -/
theorem dataG_sim {B : Oracle St H} (hB : DataConst B dv) (p : Program) : Simulates B Eq Eq p (dataG p) := by
  unfold dataG
  split
  · rename_i h; exact dataprop_correct hB h
  · exact simulates_refl B p

end

/-! ## With the other passes and the lowering -/

section
variable {R H : Type} {B : Oracle (ScratchProof.MSt R) H} {dv : Word → Word}
open Hyperdrive.PipelineProof.MemFwd (Mem Laws)

/-- **`passes::run` with child-offset propagation first** simulates its
input up to the scratch bytes. -/
theorem passes_data_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hD : DataConst B dv)
    (hF : FoldPure B) (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program) :
    Simulates B Eq ScratchProof.ScratchEq p (passesProg k (dataG p)) := by
  have h := simulates_trans (dataG_sim hD p) (passes_correct hF hL hS k (dataG p))
  rw [rcomp_eq_left, rcomp_eq_left] at h
  exact h

/-- **Child-offset propagation, the passes, then the lowering.** -/
theorem pipeline_data_correct {M : Mem (ScratchProof.MSt R)} {big : R → Prop} (hD : DataConst B dv)
    (hF : FoldPure B) (hL : Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program)
    {n : Nat} {y : Name → Word} {st : ScratchProof.MSt R} {o : OutY (ScratchProof.MSt R) H}
    (h : ExecY (ProgY B p.fs n) y st (.block p.code) o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B (passesProg k (dataG p)).fs n) c st
        (lowerS false (.block (passesProg k (dataG p)).code)) oc ∧
      ObsYC ScratchProof.ScratchEq o oc :=
  compile_correct (passes_data_correct hD hF hL hS k p) h c hc

end

end Hyperdrive.PipelineProof.DataProp
