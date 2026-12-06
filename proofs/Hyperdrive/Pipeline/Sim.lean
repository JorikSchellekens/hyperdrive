import Hyperdrive.Functions

/-!
# Whole-program passes: what each Yul -> Yul pass proves

A Yul object is its top-level code and its functions, hoisted and looked up
by name (`Program`). Every pass before the lowering (`passes.rs`) is a
function `Program -> Program`, and each proves `Simulates`: every run of the
input's top-level code, under the program semantics `ProgY` at any call
depth, is matched by a run of the output's code from a related state, with
the same kind of outcome, the same halting reason and related final states.

`Simulates` composes (`simulates_trans`), and followed by the lowering
(`program_correct`) it gives `compile_correct`: the Cairo-Core program has a
matching run. `prog_osim` is the induction over call depth that lifts a
per-function simulation to whole programs.
-/

namespace Hyperdrive

variable {St H : Type}

/-- A Yul object: top-level code and its (hoisted) functions. -/
structure Program where
  code : List Stmt
  fns : List (Name × FunDef)

/-- The function named `f`, if the program defines one. -/
def Program.fs (p : Program) (f : Name) : Option FunDef := p.fns.lookup f

/-- Observable agreement of two Yul outcomes at the top level: the same kind,
the same halting reason, final states related by `R`. Environments are not
observable once the top-level code ends. -/
def OutObs (R : St → St → Prop) : OutY St H → OutY St H → Prop
  | .normal _ s, .normal _ s' => R s s'
  | .brk _ s, .brk _ s' => R s s'
  | .cont _ s, .cont _ s' => R s s'
  | .leave _ s, .leave _ s' => R s s'
  | .halt s h, .halt s' h' => R s s' ∧ h' = h
  | _, _ => False

/-- `p'` simulates `p` over builtins `B`: from states related by `Rin`, every
run of `p`'s code at call depth `n` is matched by a run of `p'`'s code at
the same depth, observably agreeing up to `Rout`. -/
def Simulates (B : Oracle St H) (Rin Rout : St → St → Prop) (p p' : Program) : Prop :=
  ∀ n y st st' o, Rin st st' → ExecY (ProgY B p.fs n) y st (.block p.code) o →
    ∃ o', ExecY (ProgY B p'.fs n) y st' (.block p'.code) o' ∧ OutObs Rout o o'

/-- Relational composition. -/
def RComp (R1 R2 : St → St → Prop) : St → St → Prop := fun a c => ∃ b, R1 a b ∧ R2 b c

theorem outObs_comp {R1 R2 : St → St → Prop} {o1 o2 o3 : OutY St H}
    (h1 : OutObs R1 o1 o2) (h2 : OutObs R2 o2 o3) : OutObs (RComp R1 R2) o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp only [OutObs] at h1 h2 ⊢
  all_goals first
    | exact ⟨_, h1, h2⟩
    | exact ⟨⟨_, h1.1, h2.1⟩, by rw [h2.2, h1.2]⟩
    | exact h1.elim
    | exact h2.elim

theorem simulates_refl (B : Oracle St H) (p : Program) : Simulates B Eq Eq p p := by
  intro n y st st' o hin he
  subst hin
  refine ⟨o, he, ?_⟩
  cases o <;> simp [OutObs]

theorem simulates_trans {B : Oracle St H} {Ri1 Ro1 Ri2 Ro2 : St → St → Prop} {p1 p2 p3 : Program}
    (h1 : Simulates B Ri1 Ro1 p1 p2) (h2 : Simulates B Ri2 Ro2 p2 p3) :
    Simulates B (RComp Ri1 Ri2) (RComp Ro1 Ro2) p1 p3 := by
  intro n y st st'' o ⟨st', hi1, hi2⟩ he
  obtain ⟨o2, e2, r2⟩ := h1 n y st st' o hi1 he
  obtain ⟨o3, e3, r3⟩ := h2 n y st' st'' o2 hi2 e2
  exact ⟨o3, e3, outObs_comp r2 r3⟩

theorem rcomp_eq_eq : RComp (@Eq St) Eq = Eq := by
  funext a c
  apply propext
  constructor
  · rintro ⟨b, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨a, rfl, rfl⟩

theorem rcomp_eq_left (R : St → St → Prop) : RComp Eq R = R := by
  funext a c
  apply propext
  constructor
  · rintro ⟨b, rfl, h⟩; exact h
  · intro h; exact ⟨a, rfl, h⟩

theorem rcomp_eq_right (R : St → St → Prop) : RComp R Eq = R := by
  funext a c
  apply propext
  constructor
  · rintro ⟨b, h, rfl⟩; exact h
  · intro h; exact ⟨c, h, rfl⟩

/-- Simulations with equal states chain. -/
theorem simulates_eq_trans {B : Oracle St H} {p1 p2 p3 : Program}
    (h1 : Simulates B Eq Eq p1 p2) (h2 : Simulates B Eq Eq p2 p3) : Simulates B Eq Eq p1 p3 := by
  have := simulates_trans h1 h2
  rw [rcomp_eq_eq] at this
  exact this

/-! ## Lifting a per-function simulation to programs -/

/-- Relational simulation of one oracle by another: a result of `O` from a
state related (by `Pre`, which may also constrain the call) to `st'` is
matched by a result of `O'` from `st'`, related by `Post`. -/
def OSim (O O' : Oracle St H) (Pre : Name → List Word → St → St → Prop)
    (Post : Res St H → Res St H → Prop) : Prop :=
  ∀ f vs st st' r, O f vs st r → Pre f vs st st' → ∃ r', O' f vs st' r' ∧ Post r r'

/-- Induction over call depth. Builtins (names neither program defines) are
simulated by themselves (`hB`); a function body of `fs` is simulated by the
body `fs'` gives it whenever the calls it makes are (`hF`). -/
theorem prog_osim {B : Oracle St H} {fs fs' : Name → Option FunDef}
    {Pre : Name → List Word → St → St → Prop} {Post : Res St H → Res St H → Prop}
    (hnone : ∀ f, fs f = none → fs' f = none)
    (hB : ∀ f vs st st' r, fs f = none → B f vs st r → Pre f vs st st' → ∃ r', B f vs st' r' ∧ Post r r')
    (hF : ∀ n, OSim (ProgY B fs n) (ProgY B fs' n) Pre Post →
      ∀ f fd vs st st' r, fs f = some fd → CallY (ProgY B fs n) fd vs st r → Pre f vs st st' →
        ∃ fd' r', fs' f = some fd' ∧ CallY (ProgY B fs' n) fd' vs st' r' ∧ Post r r') :
    ∀ n, OSim (ProgY B fs n) (ProgY B fs' n) Pre Post
  | 0 => by
    intro f vs st st' r h hp
    obtain ⟨hn, hb⟩ := h
    obtain ⟨r', hb', hq⟩ := hB f vs st st' r hn hb hp
    exact ⟨r', ⟨hnone f hn, hb'⟩, hq⟩
  | n + 1 => by
    intro f vs st st' r h hp
    rcases h with ⟨hn, hb⟩ | ⟨fd, hf, hc⟩
    · obtain ⟨r', hb', hq⟩ := hB f vs st st' r hn hb hp
      exact ⟨r', Or.inl ⟨hnone f hn, hb'⟩, hq⟩
    · obtain ⟨fd', r', hf', hc', hq⟩ := hF n (prog_osim hnone hB hF n) f fd vs st st' r hf hc hp
      exact ⟨r', Or.inr ⟨fd', hf', hc'⟩, hq⟩

/-- The special case of equal states and results. -/
theorem prog_sub_of {B : Oracle St H} {fs fs' : Name → Option FunDef}
    (hnone : ∀ f, fs f = none → fs' f = none)
    (hF : ∀ n, Sub (ProgY B fs n) (ProgY B fs' n) →
      ∀ f fd vs st r, fs f = some fd → CallY (ProgY B fs n) fd vs st r →
        ∃ fd', fs' f = some fd' ∧ CallY (ProgY B fs' n) fd' vs st r) :
    ∀ n, Sub (ProgY B fs n) (ProgY B fs' n) := by
  intro n f vs st r h
  have := prog_osim (Pre := fun _ _ st st' => st = st') (Post := Eq) hnone
    (fun f vs st st' r _ hb hp => ⟨r, hp ▸ hb, rfl⟩)
    (fun n ih f fd vs st st' r hf hc hp => by
      subst hp
      have hs : Sub (ProgY B fs n) (ProgY B fs' n) := fun f vs st r h => by
        obtain ⟨r', h', rfl⟩ := ih f vs st st r h rfl
        exact h'
      obtain ⟨fd', hf', hc'⟩ := hF n hs f fd vs st r hf hc
      exact ⟨fd', r, hf', hc', rfl⟩) n f vs st st r h rfl
  obtain ⟨r', h', rfl⟩ := this
  exact h'

theorem execY_mono {O1 O2 : Oracle St H} (hO : Sub O1 O2) {y : Name → Word} {st : St} {s : Stmt}
    {o : OutY St H} (h : ExecY O1 y st s o) : ExecY O2 y st s o := by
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
  | ifFalse he => exact .ifFalse (ev_mono hO he)
  | ifTrue he hv _ ih => exact .ifTrue (ev_mono hO he) hv ih
  | ifHalt he => exact .ifHalt (ev_mono hO he)
  | switchHit he hs _ ih => exact .switchHit (ev_mono hO he) hs ih
  | switchMiss he hs => exact .switchMiss (ev_mono hO he) hs
  | switchHalt he => exact .switchHalt (ev_mono hO he)
  | brk => exact .brk
  | cont => exact .cont
  | leave => exact .leave
  | for_ _ _ ih1 ih2 => exact .for_ ih1 ih2
  | forExit _ hx ih => exact .forExit ih hx
  | loopDone he => exact .loopDone (ev_mono hO he)
  | loopHalt he => exact .loopHalt (ev_mono hO he)
  | loopNext he hv _ hn _ _ ihb ihp ihl => exact .loopNext (ev_mono hO he) hv ihb hn ihp ihl
  | loopBreak he hv _ ihb => exact .loopBreak (ev_mono hO he) hv ihb
  | loopBodyExit he hv _ hx ihb => exact .loopBodyExit (ev_mono hO he) hv ihb hx
  | loopPostExit he hv _ hn _ hx ihb ihp => exact .loopPostExit (ev_mono hO he) hv ihb hn ihp hx

/-! ## Followed by the lowering -/

/-- Observable agreement of a Yul outcome and a Cairo-Core one at the top
level (outside any loop): normal, break, continue, `leave` as `return`,
halt with the same reason; final states related by `R`. -/
def ObsYC (R : St → St → Prop) : OutY St H → OutC St H → Prop
  | .normal _ s, .normal _ s' => R s s'
  | .brk _ s, .brk _ s' => R s s'
  | .cont _ s, .cont _ s' => R s s'
  | .leave _ s, .ret _ s' => R s s'
  | .halt s h, .halt s' h' => R s s' ∧ h' = h
  | _, _ => False

theorem obs_rel {R : St → St → Prop} {o o' : OutY St H} {oc : OutC St H}
    (h1 : OutObs R o o') (h2 : Rel false o' oc) : ObsYC R o oc := by
  cases o <;> cases o' <;> cases oc <;> simp only [OutObs, Rel, ObsYC] at h1 h2 ⊢
  all_goals first
    | (obtain ⟨_, rfl⟩ := h2; exact h1)
    | (obtain ⟨_, _, rfl⟩ := h2; exact h1)
    | (obtain ⟨rfl, rfl⟩ := h2; exact h1)
    | exact h1.elim
    | exact h2.elim
    | (obtain ⟨h, _⟩ := h2; exact absurd h (by decide))

/-- **Compilation.** If the passes turn `p` into `p'` with `Simulates`, every
run of `p`'s top-level code is matched by a run of the lowering of `p'`'s
code under the lowered program, from any Cairo-Core environment agreeing
with Yul's, observably agreeing up to `R`. -/
theorem compile_correct {B : Oracle St H} {R : St → St → Prop} {p p' : Program}
    (hs : Simulates B Eq R p p') {n : Nat} {y : Name → Word} {st : St} {o : OutY St H}
    (h : ExecY (ProgY B p.fs n) y st (.block p.code) o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B p'.fs n) c st (lowerS false (.block p'.code)) oc ∧ ObsYC R o oc := by
  obtain ⟨o', e', r'⟩ := hs n y st st o rfl h
  obtain ⟨oc, ec, rc⟩ := program_correct e' c hc
  exact ⟨oc, ec, obs_rel r' rc⟩

end Hyperdrive
