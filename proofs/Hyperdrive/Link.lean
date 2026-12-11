import Hyperdrive.Pipeline.Sim
import Hyperdrive.Split
import Hyperdrive.LibCall
import Hyperdrive.Storage
import Hyperdrive.Frames
import Hyperdrive.Create

/-
Linked external libraries (crates/hd-lower/src/link.rs, contract.rs
`libs_module`, crates/hyperdrive/src/pipeline.rs `link_libraries`;
runtime/rt/call.cairo `delegatecall`, `run_delegate`, `decode`,
`delegate_entry`; runtime/rt/env.cairo `loadimmutable`, `extcodesize`).

solc calls an external library by DELEGATECALL to the address the linker
writes into the code, `linkersymbol("file:Lib")` in Yul. hyperdrive builds
the library as its own class; its address is an alias (the low 160 bits of
its main class hash, `aliasOf`), the link pass replaces `linkersymbol` by
that literal, and the generated table `crate::libs::class_of` gives the
class for the alias, which `rt::call::delegatecall` runs by library call
(LibCall.lean) on this contract's storage, with this frame's value and
static flag and the code owner LIBRARY_OWNER + alias.

Proved here:
  (a) `link_correct`: the link pass (`linkProg`, link.rs `apply`
      transcribed) is a Yul -> Yul transformation with exactly the
      executions of the original, at every call depth, for any builtins in
      which `linkersymbol(name)` evaluates to the linked address without
      changing the state (the EVM meaning: the linker wrote that address
      into the code). `link_simulates` states it as `Simulates`, both ways.
  (b) `lib_delegatecall`: `delegatecall` to a linked library's alias has
      the EVM DELEGATECALL outcome of the library's code run in the
      caller's context (same execution context, value, static flag;
      calldata the input; the library's own address as code owner):
      success with the return data and the frame's world when the code
      returns, failure with the revert data or with no data otherwise,
      and the caller's world back (the bookkeeping slots the runtime
      writes are outside the EVM's view: `view_*`); and every outcome of
      the library's code is reached. `immutable_lib`: the library's
      `library_deploy_address` reads its alias. `extcodesize_lib`: the
      alias has code.
  (c) `classOf_lookup` / `classOf_ne_zero`: the generated table maps each
      library's alias to its class hash and every other address to 0,
      given `checkTable` (link.rs `check_table`, run by every build: the
      aliases are nonzero, distinct, not precompile addresses, and the
      class hashes nonzero). `aliasOf_eq` / `table_word`: link.rs
      `alias_of` and the table literal are the low 160 bits of the hash.
What stays assumed (A-LIBRARY, narrowed):
  - no registered contract alias equals a library alias (a contract there
    would be unreachable by delegatecall and extcodesize, which check the
    table first: `classOf_other` shows every other address takes the
    registry path, as before);
  - the class declared under each embedded hash is the library class
    hyperdrive compiled (`hdecl`, as A-SPLIT-HASH);
  - the library call itself (LC-CONTEXT, LC-RESULT, LC-PANIC) and H-TAG
    with canonical byte strings for the library's outcomes (`OutForm`, the
    forms `finish_call` produces; Frames.lean, A-OUTLINE-RT).
-/

namespace Hyperdrive.LinkProof

open Hyperdrive Hyperdrive.LibCallProof

variable {St H : Type}

/-! ## (a) The link pass (link.rs `apply`, `expr`, `stmt`, `block`) -/

/-- link.rs `expr`: `linkersymbol(lit)` with a single literal argument
whose name the build links becomes the literal address; every other call
has its arguments visited. The Yul literal stands for the library's name
(the Rust pass matches on its text). -/
def linkE (m : Word → Option Word) : Expr → Expr
  | .lit v => .lit v
  | .var x => .var x
  | .call f args =>
    match f, args with
    | "linkersymbol", [.lit n] =>
      match m n with
      | some a => .lit a
      | none => .call "linkersymbol" [.lit n]
    | f, args => .call f (args.attach.map fun ⟨e, _⟩ => linkE m e)

def linkA (m : Word → Option Word) (es : List Expr) : List Expr := es.map (linkE m)

theorem linkE_call (m : Word → Option Word) (f : Name) (args : List Expr) :
    linkE m (.call f args) =
      if f = "linkersymbol" then
        (match args with
          | [.lit n] => (match m n with | some a => .lit a | none => .call f (linkA m args))
          | _ => .call f (linkA m args))
      else .call f (linkA m args) := by
  unfold linkA
  by_cases hf : f = "linkersymbol"
  · subst hf
    match args with
    | [.lit n] => simp only [linkE, ite_true]; cases m n <;> simp [linkE]
    | [] => simp [linkE]
    | [.var x] => simp [linkE]
    | [.call g as] => simp [linkE]
    | _ :: _ :: _ => simp [linkE]
  · simp only [hf, ite_false]
    rw [linkE]
    · simp
    · intro _ h2; exact absurd h2 hf

mutual
/-- link.rs `stmt` (function bodies: `linkFd`). -/
def linkS (m : Word → Option Word) : Stmt → Stmt
  | .block ss => .block (linkL m ss)
  | .letv xs e => .letv xs (e.map (linkE m))
  | .assign xs e => .assign xs (linkE m e)
  | .expr e => .expr (linkE m e)
  | .if_ c b => .if_ (linkE m c) (linkL m b)
  | .switch e cs d => .switch (linkE m e) (linkC m cs) (linkO m d)
  | .for_ i c p b => .for_ (linkL m i) (linkE m c) (linkL m p) (linkL m b)
  | .loop_ c p b => .loop_ (linkE m c) (linkL m p) (linkL m b)
  | .brk => .brk
  | .cont => .cont
  | .leave => .leave
def linkL (m : Word → Option Word) : List Stmt → List Stmt
  | [] => []
  | s :: ss => linkS m s :: linkL m ss
def linkC (m : Word → Option Word) : List (Word × List Stmt) → List (Word × List Stmt)
  | [] => []
  | (u, b) :: cs => (u, linkL m b) :: linkC m cs
def linkO (m : Word → Option Word) : Option (List Stmt) → Option (List Stmt)
  | none => none
  | some b => some (linkL m b)
end

def linkFd (m : Word → Option Word) (fd : FunDef) : FunDef := { fd with body := linkL m fd.body }

/-- link.rs `apply` on one object: its code and every function. -/
def linkProg (m : Word → Option Word) (p : Program) : Program :=
  { code := linkL m p.code, fns := p.fns.map fun nf => (nf.1, linkFd m nf.2) }

theorem lookup_map_snd {β γ : Type} (g : β → γ) (f : Name) :
    ∀ l : List (Name × β), (l.map fun nf => (nf.1, g nf.2)).lookup f = (l.lookup f).map g
  | [] => rfl
  | (k, b) :: l => by
    simp only [List.map, List.lookup]
    split <;> simp [lookup_map_snd g f l]

theorem fs_linkProg (m : Word → Option Word) (p : Program) (f : Name) :
    (linkProg m p).fs f = (p.fs f).map (linkFd m) :=
  lookup_map_snd (linkFd m) f p.fns

/-! ### Expressions -/

section ev
variable {O : Oracle St H} {m : Word → Option Word}

/-- What the linker promises: `linkersymbol(n)` of a linked name evaluates
to its address and changes nothing. -/
def LinkSem (O : Oracle St H) (m : Word → Option Word) : Prop :=
  ∀ n a, m n = some a → ∀ st r, O "linkersymbol" [n] st r ↔ r = .val st [a]

theorem ev_call_iff {env : Name → Word} {st : St} {f : Name} {args : List Expr} {r : Res St H} :
    Ev O env st (.one (.call f args)) r ↔
      (∃ st1 vs, Ev O env st (.args args) (.val st1 vs) ∧ O f vs st1 r) ∨
      (∃ st1 h, Ev O env st (.args args) (.halt st1 h) ∧ r = .halt st1 h) := by
  constructor
  · intro h
    cases h with
    | call ha ho => exact Or.inl ⟨_, _, ha, ho⟩
    | callHalt ha => exact Or.inr ⟨_, _, ha, rfl⟩
  · rintro (⟨st1, vs, ha, ho⟩ | ⟨st1, h, ha, rfl⟩)
    · exact .call ha ho
    · exact .callHalt ha

theorem ev_lit_iff {env : Name → Word} {st : St} {v : Word} {r : Res St H} :
    Ev O env st (.one (.lit v)) r ↔ r = .val st [v] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .lit

theorem ev_lit1 {env : Name → Word} {st : St} {n : Word} {r : Res St H} :
    Ev O env st (.args [.lit n]) r ↔ r = .val st [n] := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => cases h1; cases h2; rfl
    | haltTail h1 => cases h1
    | haltHead h1 h2 => cases h1; cases h2
  · rintro rfl; exact .cons .nil .lit

/-- `linkersymbol(n)` for a linked name and its literal address evaluate alike. -/
theorem ev_hit (hO : LinkSem O m) {n a : Word} (ha : m n = some a) {env : Name → Word} {st : St} {r : Res St H} :
    Ev O env st (.one (.call "linkersymbol" [.lit n])) r ↔ Ev O env st (.one (.lit a)) r := by
  rw [ev_call_iff, ev_lit_iff]
  constructor
  · rintro (⟨st1, vs, he, ho⟩ | ⟨st1, h, he, _⟩)
    · rw [ev_lit1] at he; cases he; exact (hO n a ha _ _).1 ho
    · rw [ev_lit1] at he; cases he
  · rintro rfl
    exact Or.inl ⟨st, [n], ev_lit1.2 rfl, (hO n a ha _ _).2 rfl⟩

mutual
theorem ev_linkE (hO : LinkSem O m) :
    ∀ (e : Expr) (env : Name → Word) (st : St) (r : Res St H),
      Ev O env st (.one (linkE m e)) r ↔ Ev O env st (.one e) r
  | .lit v, _, _, _ => by simp only [linkE]
  | .var x, _, _, _ => by simp only [linkE]
  | .call f args, env, st, r => by
    have hargs := ev_linkA hO args
    rw [linkE_call]
    have gen : Ev O env st (.one (.call f (linkA m args))) r ↔ Ev O env st (.one (.call f args)) r := by
      rw [ev_call_iff, ev_call_iff]
      constructor
      · rintro (⟨st1, vs, he, ho⟩ | ⟨st1, h, he, rfl⟩)
        · exact Or.inl ⟨st1, vs, (hargs _ _ _).1 he, ho⟩
        · exact Or.inr ⟨st1, h, (hargs _ _ _).1 he, rfl⟩
      · rintro (⟨st1, vs, he, ho⟩ | ⟨st1, h, he, rfl⟩)
        · exact Or.inl ⟨st1, vs, (hargs _ _ _).2 he, ho⟩
        · exact Or.inr ⟨st1, h, (hargs _ _ _).2 he, rfl⟩
    split
    · rename_i hf
      subst hf
      split
      · rename_i n
        cases hm : m n with
        | some a => simp only; exact (ev_hit hO hm).symm
        | none => simp only; exact gen
      · exact gen
    · exact gen
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; omega)
theorem ev_linkA (hO : LinkSem O m) :
    ∀ (es : List Expr) (env : Name → Word) (st : St) (r : Res St H),
      Ev O env st (.args (linkA m es)) r ↔ Ev O env st (.args es) r
  | [], _, _, _ => by simp only [linkA, List.map_nil]
  | e :: es, env, st, r => by
    have h1 := ev_linkE hO e
    have h2 := ev_linkA hO es
    simp only [linkA, List.map_cons] at h2 ⊢
    constructor
    · intro h
      cases h with
      | cons ha hb => exact .cons ((h2 _ _ _).1 ha) ((h1 _ _ _).1 hb)
      | haltTail ha => exact .haltTail ((h2 _ _ _).1 ha)
      | haltHead ha hb => exact .haltHead ((h2 _ _ _).1 ha) ((h1 _ _ _).1 hb)
    · intro h
      cases h with
      | cons ha hb => exact .cons ((h2 _ _ _).2 ha) ((h1 _ _ _).2 hb)
      | haltTail ha => exact .haltTail ((h2 _ _ _).2 ha)
      | haltHead ha hb => exact .haltHead ((h2 _ _ _).2 ha) ((h1 _ _ _).2 hb)
  termination_by es => sizeOf es
end

end ev

/-! ### Statements -/

theorem select_link (m : Word → Option Word) (v : Word) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)),
      select v (linkC m cs) (linkO m d) = (select v cs d).map (linkL m)
  | [], none => rfl
  | [], some b => rfl
  | (u, b) :: cs, d => by
    simp only [linkC, select]
    split
    · rfl
    · exact select_link m v cs d

section inv
variable {m : Word → Option Word}

theorem inv_block {s : Stmt} {ss' : List Stmt} (h : linkS m s = .block ss') :
    ∃ ss, s = .block ss ∧ ss' = linkL m ss := by
  cases s <;> simp [linkS] at h ⊢; exact h.symm

theorem inv_nil {l : List Stmt} (h : linkL m l = []) : l = [] := by
  cases l <;> simp [linkL] at h ⊢

theorem inv_cons {l : List Stmt} {s' : Stmt} {ss' : List Stmt} (h : linkL m l = s' :: ss') :
    ∃ s ss, l = s :: ss ∧ s' = linkS m s ∧ ss' = linkL m ss := by
  cases l with
  | nil => simp [linkL] at h
  | cons s ss => simp only [linkL, List.cons.injEq] at h; exact ⟨s, ss, rfl, h.1.symm, h.2.symm⟩

theorem inv_letv {s : Stmt} {xs : List Name} {e' : Option Expr} (h : linkS m s = .letv xs e') :
    ∃ e, s = .letv xs e ∧ e' = e.map (linkE m) := by
  cases s with
  | letv xs0 e0 => simp only [linkS, Stmt.letv.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e0, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_assign {s : Stmt} {xs : List Name} {e' : Expr} (h : linkS m s = .assign xs e') :
    ∃ e, s = .assign xs e ∧ e' = linkE m e := by
  cases s with
  | assign xs0 e0 => simp only [linkS, Stmt.assign.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e0, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_expr {s : Stmt} {e' : Expr} (h : linkS m s = .expr e') : ∃ e, s = .expr e ∧ e' = linkE m e := by
  cases s with
  | expr e0 => simp only [linkS, Stmt.expr.injEq] at h; exact ⟨e0, rfl, h.symm⟩
  | _ => simp [linkS] at h

theorem inv_if {s : Stmt} {c' : Expr} {b' : List Stmt} (h : linkS m s = .if_ c' b') :
    ∃ c b, s = .if_ c b ∧ c' = linkE m c ∧ b' = linkL m b := by
  cases s with
  | if_ c0 b0 => simp only [linkS, Stmt.if_.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨c0, b0, rfl, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_switch {s : Stmt} {e' : Expr} {cs' : List (Word × List Stmt)} {d' : Option (List Stmt)}
    (h : linkS m s = .switch e' cs' d') :
    ∃ e cs d, s = .switch e cs d ∧ e' = linkE m e ∧ cs' = linkC m cs ∧ d' = linkO m d := by
  cases s with
  | switch e0 cs0 d0 =>
    simp only [linkS, Stmt.switch.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨e0, cs0, d0, rfl, rfl, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_for {s : Stmt} {i' : List Stmt} {c' : Expr} {p' b' : List Stmt} (h : linkS m s = .for_ i' c' p' b') :
    ∃ i c p b, s = .for_ i c p b ∧ i' = linkL m i ∧ c' = linkE m c ∧ p' = linkL m p ∧ b' = linkL m b := by
  cases s with
  | for_ i0 c0 p0 b0 =>
    simp only [linkS, Stmt.for_.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨i0, c0, p0, b0, rfl, rfl, rfl, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_loop {s : Stmt} {c' : Expr} {p' b' : List Stmt} (h : linkS m s = .loop_ c' p' b') :
    ∃ c p b, s = .loop_ c p b ∧ c' = linkE m c ∧ p' = linkL m p ∧ b' = linkL m b := by
  cases s with
  | loop_ c0 p0 b0 =>
    simp only [linkS, Stmt.loop_.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨c0, p0, b0, rfl, rfl, rfl, rfl⟩
  | _ => simp [linkS] at h

theorem inv_brk {s : Stmt} (h : linkS m s = .brk) : s = .brk := by cases s <;> simp [linkS] at h ⊢
theorem inv_cont {s : Stmt} (h : linkS m s = .cont) : s = .cont := by cases s <;> simp [linkS] at h ⊢
theorem inv_leave {s : Stmt} (h : linkS m s = .leave) : s = .leave := by cases s <;> simp [linkS] at h ⊢

end inv

section exec
variable {O : Oracle St H} {m : Word → Option Word} (hO : LinkSem O m)
include hO

theorem ev1 {e : Expr} {env : Name → Word} {st : St} {r : Res St H} :
    Ev O env st (.one (linkE m e)) r ↔ Ev O env st (.one e) r := ev_linkE hO e env st r

theorem exec_link_fwd {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    ExecY O y st (linkS m s) o := by
  induction h with
  | blockNil => exact .blockNil
  | blockCons _ _ ih1 ih2 => simp only [linkS] at ih2 ⊢; exact .blockCons ih1 ih2
  | blockAbrupt _ ha ih => simp only [linkS, linkL]; exact .blockAbrupt ih ha
  | letSome he hl => exact .letSome ((ev1 hO).2 he) hl
  | letNone => exact .letNone
  | letHalt he => exact .letHalt ((ev1 hO).2 he)
  | assign he hl => exact .assign ((ev1 hO).2 he) hl
  | assignHalt he => exact .assignHalt ((ev1 hO).2 he)
  | expr he => exact .expr ((ev1 hO).2 he)
  | exprHalt he => exact .exprHalt ((ev1 hO).2 he)
  | ifFalse he => exact .ifFalse ((ev1 hO).2 he)
  | ifTrue he hv _ ih => simp only [linkS] at ih ⊢; exact .ifTrue ((ev1 hO).2 he) hv ih
  | ifHalt he => exact .ifHalt ((ev1 hO).2 he)
  | switchHit he hs _ ih =>
    simp only [linkS] at ih ⊢
    exact .switchHit ((ev1 hO).2 he) (by rw [select_link, hs]; rfl) ih
  | switchMiss he hs => exact .switchMiss ((ev1 hO).2 he) (by rw [select_link, hs]; rfl)
  | switchHalt he => exact .switchHalt ((ev1 hO).2 he)
  | brk => exact .brk
  | cont => exact .cont
  | leave => exact .leave
  | for_ _ _ ih1 ih2 => simp only [linkS] at ih1 ih2 ⊢; exact .for_ ih1 ih2
  | forExit _ hx ih => simp only [linkS] at ih ⊢; exact .forExit ih hx
  | loopDone he => exact .loopDone ((ev1 hO).2 he)
  | loopHalt he => exact .loopHalt ((ev1 hO).2 he)
  | loopNext he hv _ hn _ _ ihb ihp ihl =>
    simp only [linkS] at ihb ihp ihl ⊢; exact .loopNext ((ev1 hO).2 he) hv ihb hn ihp ihl
  | loopBreak he hv _ ihb => simp only [linkS] at ihb ⊢; exact .loopBreak ((ev1 hO).2 he) hv ihb
  | loopBodyExit he hv _ hx ihb => simp only [linkS] at ihb ⊢; exact .loopBodyExit ((ev1 hO).2 he) hv ihb hx
  | loopPostExit he hv _ hn _ hx ihb ihp =>
    simp only [linkS] at ihb ihp ⊢; exact .loopPostExit ((ev1 hO).2 he) hv ihb hn ihp hx

theorem exec_link_bwd {y : Name → Word} {st : St} {s' : Stmt} {o : OutY St H} (h : ExecY O y st s' o) :
    ∀ s, s' = linkS m s → ExecY O y st s o := by
  induction h with
  | blockNil =>
    intro s hs; obtain ⟨l, rfl, hl⟩ := inv_block hs.symm; rw [inv_nil hl.symm]; exact .blockNil
  | blockCons _ _ ih1 ih2 =>
    intro s hs
    obtain ⟨l, rfl, hl⟩ := inv_block hs.symm
    obtain ⟨a, l', rfl, h1, h2⟩ := inv_cons hl.symm
    exact .blockCons (ih1 a h1) (ih2 (.block l') (by simp [linkS, h2]))
  | blockAbrupt _ ha ih =>
    intro s hs
    obtain ⟨l, rfl, hl⟩ := inv_block hs.symm
    obtain ⟨a, l', rfl, h1, _⟩ := inv_cons hl.symm
    exact .blockAbrupt (ih a h1) ha
  | letSome he hl =>
    intro s hs; obtain ⟨e, rfl, he'⟩ := inv_letv hs.symm
    cases e with
    | none => cases he'
    | some e => cases he'; exact .letSome ((ev1 hO).1 he) hl
  | letNone =>
    intro s hs; obtain ⟨e, rfl, he'⟩ := inv_letv hs.symm
    cases e with
    | none => exact .letNone
    | some e => cases he'
  | letHalt he =>
    intro s hs; obtain ⟨e, rfl, he'⟩ := inv_letv hs.symm
    cases e with
    | none => cases he'
    | some e => cases he'; exact .letHalt ((ev1 hO).1 he)
  | assign he hl => intro s hs; obtain ⟨e, rfl, rfl⟩ := inv_assign hs.symm; exact .assign ((ev1 hO).1 he) hl
  | assignHalt he => intro s hs; obtain ⟨e, rfl, rfl⟩ := inv_assign hs.symm; exact .assignHalt ((ev1 hO).1 he)
  | expr he => intro s hs; obtain ⟨e, rfl, rfl⟩ := inv_expr hs.symm; exact .expr ((ev1 hO).1 he)
  | exprHalt he => intro s hs; obtain ⟨e, rfl, rfl⟩ := inv_expr hs.symm; exact .exprHalt ((ev1 hO).1 he)
  | ifFalse he => intro s hs; obtain ⟨c, b, rfl, rfl, _⟩ := inv_if hs.symm; exact .ifFalse ((ev1 hO).1 he)
  | ifTrue he hv _ ih =>
    intro s hs; obtain ⟨c, b, rfl, rfl, hb⟩ := inv_if hs.symm
    exact .ifTrue ((ev1 hO).1 he) hv (ih (.block b) (by simp [linkS, hb]))
  | ifHalt he => intro s hs; obtain ⟨c, b, rfl, rfl, _⟩ := inv_if hs.symm; exact .ifHalt ((ev1 hO).1 he)
  | @switchHit y st st1 e' cs' d' v b' o he hs' _ ih =>
    intro s hs
    obtain ⟨e, cs, d, rfl, rfl, rfl, rfl⟩ := inv_switch hs.symm
    rw [select_link] at hs'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs'
    exact .switchHit ((ev1 hO).1 he) hb (ih (.block b) (by simp [linkS]))
  | switchMiss he hs' =>
    intro s hs
    obtain ⟨e, cs, d, rfl, rfl, rfl, rfl⟩ := inv_switch hs.symm
    rw [select_link] at hs'
    exact .switchMiss ((ev1 hO).1 he) (Option.map_eq_none_iff.1 hs')
  | switchHalt he =>
    intro s hs; obtain ⟨e, cs, d, rfl, rfl, _, _⟩ := inv_switch hs.symm; exact .switchHalt ((ev1 hO).1 he)
  | brk => intro s hs; rw [inv_brk hs.symm]; exact .brk
  | cont => intro s hs; rw [inv_cont hs.symm]; exact .cont
  | leave => intro s hs; rw [inv_leave hs.symm]; exact .leave
  | for_ _ _ ih1 ih2 =>
    intro s hs
    obtain ⟨i, c, p, b, rfl, rfl, rfl, rfl, rfl⟩ := inv_for hs.symm
    exact .for_ (ih1 (.block i) (by simp [linkS])) (ih2 (.loop_ c p b) (by simp [linkS]))
  | forExit _ hx ih =>
    intro s hs
    obtain ⟨i, c, p, b, rfl, rfl, rfl, rfl, rfl⟩ := inv_for hs.symm
    exact .forExit (ih (.block i) (by simp [linkS])) hx
  | loopDone he =>
    intro s hs; obtain ⟨c, p, b, rfl, rfl, _, _⟩ := inv_loop hs.symm; exact .loopDone ((ev1 hO).1 he)
  | loopHalt he =>
    intro s hs; obtain ⟨c, p, b, rfl, rfl, _, _⟩ := inv_loop hs.symm; exact .loopHalt ((ev1 hO).1 he)
  | loopNext he hv _ hn _ _ ihb ihp ihl =>
    intro s hs
    obtain ⟨c, p, b, rfl, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopNext ((ev1 hO).1 he) hv (ihb (.block b) (by simp [linkS])) hn (ihp (.block p) (by simp [linkS]))
      (ihl (.loop_ c p b) (by simp [linkS]))
  | loopBreak he hv _ ihb =>
    intro s hs
    obtain ⟨c, p, b, rfl, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopBreak ((ev1 hO).1 he) hv (ihb (.block b) (by simp [linkS]))
  | loopBodyExit he hv _ hx ihb =>
    intro s hs
    obtain ⟨c, p, b, rfl, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopBodyExit ((ev1 hO).1 he) hv (ihb (.block b) (by simp [linkS])) hx
  | loopPostExit he hv _ hn _ hx ihb ihp =>
    intro s hs
    obtain ⟨c, p, b, rfl, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopPostExit ((ev1 hO).1 he) hv (ihb (.block b) (by simp [linkS])) hn (ihp (.block p) (by simp [linkS])) hx

/-- Linking changes no execution of a statement. -/
theorem exec_link_iff {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} :
    ExecY O y st (linkS m s) o ↔ ExecY O y st s o :=
  ⟨fun h => exec_link_bwd hO h s rfl, exec_link_fwd hO⟩

end exec

/-! ### Programs -/

section prog
variable {B : Oracle St H} {m : Word → Option Word} {p : Program}

/-- `linkersymbol` is a builtin (Yul reserves builtin names), so the program
semantics keeps its meaning at every call depth. -/
theorem linkSem_prog (hB : LinkSem B m) (fs : Name → Option FunDef)
    (hfs : fs "linkersymbol" = none) : ∀ n, LinkSem (ProgY B fs n) m
  | 0 => fun k a ha st r => by
    simp only [ProgY, hfs, true_and]; exact hB k a ha st r
  | n + 1 => fun k a ha st r => by
    simp only [ProgY, hfs, true_and, reduceCtorEq, false_and, exists_false, or_false]
    exact hB k a ha st r

theorem callY_link {O : Oracle St H} (hO : LinkSem O m) {fd : FunDef} {vs : List Word} {st : St} {r : Res St H} :
    CallY O (linkFd m fd) vs st r ↔ CallY O fd vs st r := by
  have key : ∀ y st o, ExecY O y st (.block (linkFd m fd).body) o ↔ ExecY O y st (.block fd.body) o := by
    intro y st o
    have := exec_link_iff hO (s := .block fd.body) (y := y) (st := st) (o := o)
    simpa [linkS, linkFd] using this
  have fr : frameY (linkFd m fd) vs = frameY fd vs := rfl
  have rt : (linkFd m fd).rets = fd.rets := rfl
  constructor
  · intro h
    cases h with
    | done he => rw [fr] at he; exact rt ▸ .done ((key _ _ _).1 he)
    | leave he => rw [fr] at he; exact rt ▸ .leave ((key _ _ _).1 he)
    | halt he => rw [fr] at he; exact .halt ((key _ _ _).1 he)
  · intro h
    cases h with
    | done he => exact rt ▸ .done (fr ▸ (key _ _ _).2 he)
    | leave he => exact rt ▸ .leave (fr ▸ (key _ _ _).2 he)
    | halt he => exact .halt (fr ▸ (key _ _ _).2 he)

/-- The linked program's semantics is the original's, at every call depth. -/
theorem prog_link (hB : LinkSem B m) (hls : p.fs "linkersymbol" = none) :
    ∀ n, ProgY B (linkProg m p).fs n = ProgY B p.fs n
  | 0 => by
    funext f vs st r
    simp only [ProgY, fs_linkProg, Option.map_eq_none_iff]
  | n + 1 => by
    have ih := prog_link hB hls n
    have hO := linkSem_prog hB p.fs hls n
    funext f vs st r
    apply propext
    simp only [ProgY, fs_linkProg, Option.map_eq_none_iff, ih]
    constructor
    · rintro (h | ⟨fd', hf, hc⟩)
      · exact Or.inl h
      · obtain ⟨fd, hfd, rfl⟩ := Option.map_eq_some_iff.1 hf
        exact Or.inr ⟨fd, hfd, (callY_link hO).1 hc⟩
    · rintro (h | ⟨fd, hf, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨linkFd m fd, by rw [hf]; rfl, (callY_link hO).2 hc⟩

/-- **The link pass is correct.** For builtins in which `linkersymbol(name)`
of every linked name evaluates to the linked address and changes nothing
(the EVM meaning: solc's linker writes that address into the code), the
linked program has exactly the executions of the original, at every call
depth. -/
theorem link_correct (hB : LinkSem B m) (hls : p.fs "linkersymbol" = none) (n : Nat)
    (y : Name → Word) (st : St) (o : OutY St H) :
    ExecY (ProgY B (linkProg m p).fs n) y st (.block (linkProg m p).code) o ↔
      ExecY (ProgY B p.fs n) y st (.block p.code) o := by
  rw [prog_link hB hls n]
  have := exec_link_iff (linkSem_prog hB p.fs hls n) (s := .block p.code) (y := y) (st := st) (o := o)
  simpa [linkS, linkProg] using this

theorem outObs_refl (o : OutY St H) : OutObs Eq o o := by cases o <;> simp [OutObs]

/-- `link_correct` as simulations, both ways. -/
theorem link_simulates (hB : LinkSem B m) (hls : p.fs "linkersymbol" = none) :
    Simulates B Eq Eq p (linkProg m p) ∧ Simulates B Eq Eq (linkProg m p) p := by
  constructor
  · intro n y st st' o hin he; subst hin
    exact ⟨o, (link_correct hB hls n y st o).2 he, outObs_refl o⟩
  · intro n y st st' o hin he; subst hin
    exact ⟨o, (link_correct hB hls n y st o).1 he, outObs_refl o⟩

end prog

/-! ## (c) The library table (link.rs `alias_of`, `check_table`; contract.rs `libs_module`) -/

/-- link.rs `alias_of`: bytes 12..32 of the big-endian class hash. -/
def aliasBytes (h : Nat) : List Nat := (CreateProof.bytesBE 32 h).drop 12

/-- The alias is the low 160 bits of the class hash. -/
theorem aliasOf_eq (h : Nat) : CreateProof.beVal (aliasBytes h) = h % 2 ^ 160 := by
  unfold aliasBytes
  rw [show (32 : Nat) = 12 + 20 from rfl, CreateProof.bytesBE_split,
    List.drop_left' (CreateProof.bytesBE_length _ _), CreateProof.bytesBE_val]

theorem beVal_zeros (k : Nat) (l : List Nat) : CreateProof.beVal (List.replicate k 0 ++ l) = CreateProof.beVal l := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, CreateProof.beVal, ih]

/-- contract.rs `libs_module`'s literal for an alias: the 32-byte word with
the alias in bytes 12..32, printed in hex: its value is the alias. -/
theorem table_word (a : List Nat) : CreateProof.beVal (List.replicate 12 0 ++ a) = CreateProof.beVal a :=
  beVal_zeros 12 a

/-- The generated `crate::libs::class_of(a)`: one `if a == alias { return
class_hash; }` per linked library, in order, then 0. Entries are
(alias, class hash). -/
def classOf : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (al, h) :: rest, a => if a = al then h else classOf rest a

/-- rt::precompile::is_precompile. -/
def isPrecompile (a : Nat) : Bool := (a != 0 && a ≤ 0x11) || a == 0x100

/-- link.rs `check_table`, which every build runs on the libraries it links
(a build fails unless it holds): each alias nonzero and not a precompile
address, each class hash nonzero, and no later library with the same alias. -/
def checkTable : List (Nat × Nat) → Bool
  | [] => true
  | (al, h) :: rest => al != 0 && !isPrecompile al && h != 0 && rest.all (fun l => l.1 != al) && checkTable rest

theorem checkTable_cons {al h : Nat} {rest : List (Nat × Nat)} (hc : checkTable ((al, h) :: rest) = true) :
    al ≠ 0 ∧ isPrecompile al = false ∧ h ≠ 0 ∧ (∀ l ∈ rest, l.1 ≠ al) ∧ checkTable rest = true := by
  simp only [checkTable, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The table finds each library.** Given `checkTable`, `class_of` of a
library's alias is that library's class hash. -/
theorem classOf_lookup : ∀ (libs : List (Nat × Nat)) (al h : Nat), checkTable libs = true → (al, h) ∈ libs →
    classOf libs al = h
  | [], _, _, _, hm => by cases hm
  | (al0, h0) :: rest, al, h, hc, hm => by
    obtain ⟨_, _, _, hd, hr⟩ := checkTable_cons hc
    simp only [classOf]
    rcases List.mem_cons.1 hm with e | e
    · cases e; simp
    · have : al ≠ al0 := hd _ e
      simp only [this, ↓reduceIte]
      exact classOf_lookup rest al h hr e

/-- Every other address gets 0: delegatecall and extcodesize take the
registry path for it, as for any contract. -/
theorem classOf_other : ∀ (libs : List (Nat × Nat)) (a : Nat), a ∉ libs.map Prod.fst → classOf libs a = 0
  | [], _, _ => rfl
  | (al0, h0) :: rest, a, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [classOf, hn.1, ↓reduceIte]
    exact classOf_other rest a hn.2

theorem checkTable_mem {libs : List (Nat × Nat)} (hc : checkTable libs = true) :
    ∀ l ∈ libs, l.1 ≠ 0 ∧ isPrecompile l.1 = false ∧ l.2 ≠ 0 := by
  induction libs with
  | nil => intro l hl; cases hl
  | cons x rest ih =>
    obtain ⟨al, h⟩ := x
    obtain ⟨h1, h2, h3, _, hr⟩ := checkTable_cons hc
    intro l hl
    rcases List.mem_cons.1 hl with e | e
    · subst e; exact ⟨h1, h2, h3⟩
    · exact ih hr l e

/-- `class_of(a) != 0` exactly for the aliases of the linked libraries. -/
theorem classOf_ne_zero (libs : List (Nat × Nat)) (hc : checkTable libs = true) (a : Nat) :
    classOf libs a ≠ 0 ↔ a ∈ libs.map Prod.fst := by
  constructor
  · intro h; exact Classical.byContradiction fun hn => h (classOf_other libs a hn)
  · intro hm
    obtain ⟨⟨al, h⟩, hl, rfl⟩ := List.mem_map.1 hm
    rw [classOf_lookup libs al h hc hl]
    exact (checkTable_mem hc _ hl).2.2

/-- rt::env::extcodesize: a library alias counts as code, else the registry
says (`isContract`); a contract that is an EIP-1167 clone (HdClone,
`cloneLen` its EVM runtime code's length, ClonesProof) has that length. -/
def extcodesize (libs : List (Nat × Nat)) (isContract : Nat → Bool) (cloneLen : Nat → Option Nat) (a : Nat) : Nat :=
  if classOf libs a ≠ 0 then 1 else if isContract a then (cloneLen a).getD 1 else 0

theorem extcodesize_lib (libs : List (Nat × Nat)) (hc : checkTable libs = true) (isContract : Nat → Bool)
    (cloneLen : Nat → Option Nat)
    (al : Nat) (hm : al ∈ libs.map Prod.fst) : extcodesize libs isContract cloneLen al = 1 := by
  simp [extcodesize, (classOf_ne_zero libs hc al).2 hm]

/-! ## (b) delegatecall to a linked library -/

/-- rt::env::LIBRARY_OWNER: 2^251, above every Starknet address. -/
def LIBRARY_OWNER : Nat := 2 ^ 251

/-- `0xffffffffffffffffffffffffffffffffffffffff`. -/
def LOW160 : Nat := 2 ^ 160 - 1

theorem low160_lt (a : Nat) : a &&& LOW160 < 2 ^ 160 := by
  unfold LOW160; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

/-- rt::env::loadimmutable: the frame's own immutable without a code owner,
`owner - LIBRARY_OWNER` for a library frame, else the code owner's
`__hd_immutable` (`remote`). -/
def loadImmutable (codeOwner own remote : Nat) : Nat :=
  if codeOwner = 0 then own else if LIBRARY_OWNER ≤ codeOwner then codeOwner - LIBRARY_OWNER else remote

/-- In a library frame, the library's `library_deploy_address` reads its
alias: the address its caller delegatecalled. -/
theorem immutable_lib (al own remote : Nat) : loadImmutable (LIBRARY_OWNER + al) own remote = al := by
  unfold loadImmutable LIBRARY_OWNER
  simp

/-- A contract code owner (a Starknet address, below 2^251) is asked. -/
theorem immutable_contract (c own remote : Nat) (h0 : c ≠ 0) (hc : c < 2 ^ 251) :
    loadImmutable c own remote = remote := by
  unfold loadImmutable LIBRARY_OWNER
  simp [h0, Nat.not_le.2 hc]

/-- rt::bytes::from_felts: the length (a u32), exactly ceil(len / 16)
chunks, then `from_felts_prefix`. -/
def fromFelts (d : Felts) : Option Bytes :=
  match d with
  | [] => none
  | len :: _ => if len < 2 ^ 32 ∧ d.length = nChunks len + 1 then fromFeltsPrefix d else none

theorem fromFelts_to (b : Bytes) (hb : b.Canon) : fromFelts (toFelts b) = some b := by
  have e := fromFeltsPrefix_to b hb []
  rw [List.append_nil] at e
  unfold fromFelts toFelts
  simp only [List.length_cons, hb.2.1, hb.1, true_and, ↓reduceIte]
  exact e

/-- rt::call::decode: Ok: `from_felts(ret[1..])` (`none`: it panics); Err
with the revert tag and more: `from_felts_prefix(panic[1..])`, else empty. -/
def decode {W : Type} : Out W → Option (Bool × Bytes)
  | .ok r _ => (fromFelts (unspan r)).map fun b => (true, b)
  | .panic p =>
    match p with
    | t :: rest =>
      if 1 < p.length ∧ t = FramesProof.TAG then (fromFeltsPrefix rest).map fun b => (false, b)
      else some (false, Bytes.empty)
    | [] => some (false, Bytes.empty)

section deleg
variable {E W V : Type} (rd : W → Nat → Nat) (wr : W → Nat → Nat → W)

/-- `run_delegate`'s writes before the library call: slot 0 of
'hd.delegate' := 1 (armed), 1 := value, 2 := static flag, 3 := code owner. -/
def arm (w : W) (value : Nat) (isStatic : Bool) (owner : Nat) : W :=
  wr (wr (wr (wr w 0 1) 1 value) 2 (if isStatic then 1 else 0)) 3 owner

/-- The world a library frame starts from: armed, then `delegate_entry`'s
`flag := 0`. -/
def entered (w : W) (value : Nat) (isStatic : Bool) (owner : Nat) : W := wr (arm wr w value isStatic owner) 0 0

/-- The world after the library call: the callee's on Ok, the caller's own
on a panic (LC-PANIC). -/
def after (w1 : W) : Out W → W
  | .ok _ w' => w'
  | .panic _ => w1

/-- `delegatecall(g, a, in, insize, out, outsize)` from `ctx::read` of the
input on: `target = a & LOW160`; the library branch when `class_of(target)
!= 0`: `run_delegate(class, LIBRARY_OWNER + target, input)`, which arms,
library-calls `__evm_delegatecall` with the Span `[len, chunks...]`,
clears the flag and decodes. The result: success flag, return data and the
world after, or `none` if decoding panics. -/
def RtDelegate (cls : Classes E W) (sel : Nat) (libs : List (Nat × Nat)) (e : E) (a value : Nat)
    (isStatic : Bool) (input : Bytes) (w : W) (res : Option (Bool × Bytes × W)) : Prop :=
  classOf libs (a &&& LOW160) ≠ 0 ∧
    ∃ o, LibCall cls e (classOf libs (a &&& LOW160)) sel (serSpan (toFelts input))
        (arm wr w value isStatic (LIBRARY_OWNER + (a &&& LOW160))) o ∧
      res = (decode o).map fun r =>
        (r.1, r.2, wr (after (arm wr w value isStatic (LIBRARY_OWNER + (a &&& LOW160))) o) 0 0)

/-- A library class's `__evm_delegatecall(calldata)`: Serde of the Span (all
input used, else some panic), `delegate_entry()` (assert the flag is 1,
clear it, read value, static flag and code owner), then
`__hd_exec(calldata, value, is_static, code_owner)` (`exec`: SplitProof's
`Unsplit`, or `SplitRun` for a split library), its Span returned. -/
def DelegEntry (exec : E → Felts → Nat → Bool → Nat → W → Out W → Prop) (notDelegate : Felts)
    (e : E) (args : Felts) (w : W) (o : Out W) : Prop :=
  match deSpan args with
  | some (cd, []) =>
    if rd w 0 = 1 then
      ∃ o1, exec e cd (rd (wr w 0 0) 1) (decide (rd (wr w 0 0) 2 = 1)) (rd (wr w 0 0) 3) (wr w 0 0) o1 ∧
        o = SplitProof.spanOut o1
    else o = .panic notDelegate
  | _ => ∃ p, o = .panic p

/-- The outcomes `finish_call` gives `__hd_exec` (H-TAG, canonical byte
strings): Ok with `to_felts(b)`; a revert, `'hd_revert' :: to_felts(b)`
(possibly followed by felts a nested library call appended); or a panic
whose first felt is not the tag (an invalid or failed frame). -/
def OutForm : Out W → Prop
  | .ok r _ => ∃ b, b.Canon ∧ r = toFelts b
  | .panic p => (∃ b x, b.Canon ∧ p = FramesProof.TAG :: (toFelts b ++ x)) ∨ (∃ t q, p = t :: q ∧ t ≠ FramesProof.TAG)

/-- The EVM's DELEGATECALL of code whose frame, run in the caller's context,
ends with `o1`: a return gives success, its data and the frame's world; a
revert gives failure, its data and the caller's world `w`; any other halt
gives failure, no data and the caller's world. Worlds are compared by
`view`, what EVM code can observe. -/
def EvmDelegate (view : W → V) (w : W) : Out W → Option (Bool × Bytes × W) → Prop
  | .ok r w', res => ∃ b w'', r = toFelts b ∧ res = some (true, b, w'') ∧ view w'' = view w'
  | .panic p, res => ∃ w'', view w'' = view w ∧
      ((∃ b x, p = FramesProof.TAG :: (toFelts b ++ x) ∧ res = some (false, b, w'')) ∨
        ((∃ t q, p = t :: q ∧ t ≠ FramesProof.TAG) ∧ res = some (false, Bytes.empty, w'')))

theorem decode_tag (b : Bytes) (hb : b.Canon) (x : Felts) :
    decode (W := W) (.panic (FramesProof.TAG :: (toFelts b ++ x))) = some (false, b) := by
  have h1 : 1 < (FramesProof.TAG :: (toFelts b ++ x)).length := by simp [toFelts]
  have hc : 1 < (FramesProof.TAG :: (toFelts b ++ x)).length ∧ FramesProof.TAG = FramesProof.TAG := ⟨h1, rfl⟩
  show (if 1 < (FramesProof.TAG :: (toFelts b ++ x)).length ∧ FramesProof.TAG = FramesProof.TAG then
      (fromFeltsPrefix (toFelts b ++ x)).map (fun b => (false, b)) else some (false, Bytes.empty)) = some (false, b)
  simp only [hc]; rw [fromFeltsPrefix_to b hb x]
  rfl

theorem decode_other (t : Nat) (q : Felts) (ht : t ≠ FramesProof.TAG) :
    decode (W := W) (.panic (t :: q)) = some (false, Bytes.empty) := by
  simp [decode, ht]

theorem decode_ok (b : Bytes) (hb : b.Canon) (w : W) : decode (.ok (serSpan (toFelts b)) w) = some (true, b) := by
  simp [decode, unspan_ser, fromFelts_to b hb]

variable (hrw : ∀ w k v, v < 2 ^ 256 → rd (wr w k v) k = v)
  (hro : ∀ w k k' v, k ≠ k' → v < 2 ^ 256 → rd (wr w k v) k' = rd w k')
include hrw hro

/-- `delegate_entry` in an armed frame reads what `run_delegate` wrote. -/
theorem entry_reads (w : W) (value : Nat) (hv : value < 2 ^ 256) (isStatic : Bool) (owner : Nat)
    (ho : owner < 2 ^ 256) :
    rd (arm wr w value isStatic owner) 0 = 1 ∧
      rd (wr (arm wr w value isStatic owner) 0 0) 1 = value ∧
      decide (rd (wr (arm wr w value isStatic owner) 0 0) 2 = 1) = isStatic ∧
      rd (wr (arm wr w value isStatic owner) 0 0) 3 = owner := by
  have hs : (if isStatic then 1 else 0) < 2 ^ 256 := by split <;> decide
  unfold arm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hro _ 3 0 _ (by decide) ho, hro _ 2 0 _ (by decide) hs, hro _ 1 0 _ (by decide) hv, hrw _ _ _ (by decide)]
  · rw [hro _ 0 1 _ (by decide) (by decide), hro _ 3 1 _ (by decide) ho, hro _ 2 1 _ (by decide) hs,
      hrw _ _ _ hv]
  · rw [hro _ 0 2 _ (by decide) (by decide), hro _ 3 2 _ (by decide) ho, hrw _ _ _ hs]
    cases isStatic <;> simp
  · rw [hro _ 0 3 _ (by decide) (by decide), hrw _ _ _ ho]

/-- **delegatecall to a linked library is the EVM's DELEGATECALL.** For a
table that passes `checkTable`, an address whose low 160 bits are library
`al`'s alias, a library class whose `__evm_delegatecall` is `DelegEntry`
over its `__hd_exec` (`exec`, with `finish_call`'s outcome forms), and
bookkeeping slots that read back what was written (`hrw`, `hro`) and that
EVM code cannot observe (`hview`): the library frame runs `exec` in the
caller's execution context `e` (LC-CONTEXT: same address and caller), with
the caller's value and static flag, the input as calldata and code owner
`LIBRARY_OWNER + al`, from a world EVM code cannot tell from the caller's;
every runtime outcome is the EVM's outcome of some run of the library code
(`EvmDelegate`: success, return data and the library's world; or failure,
revert data or none, and the caller's world), and every run of the library
code gives the runtime that outcome. -/
theorem lib_delegatecall (cls : Classes E W) (sel : Nat) (libs : List (Nat × Nat)) (hc : checkTable libs = true)
    (al h : Nat) (hm : (al, h) ∈ libs) (compiled : Class E W) (hdecl : cls h = some compiled)
    (exec : E → Felts → Nat → Bool → Nat → W → Out W → Prop) (notDelegate : Felts)
    (hentry : ∀ e args w o, compiled e sel args w o ↔ DelegEntry rd wr exec notDelegate e args w o)
    (hform : ∀ e cd v s ow w o, exec e cd v s ow w o → OutForm o)
    (view : W → V) (hview : ∀ w k v, v < 2 ^ 256 → view (wr w k v) = view w)
    (e : E) (a : Nat) (ha : a &&& LOW160 = al) (value : Nat) (hv : value < 2 ^ 256) (isStatic : Bool)
    (input : Bytes) (w : W) :
    view (entered wr w value isStatic (LIBRARY_OWNER + al)) = view w ∧
    (∀ res, RtDelegate wr cls sel libs e a value isStatic input w res →
      ∃ o1, exec e (toFelts input) value isStatic (LIBRARY_OWNER + al)
          (entered wr w value isStatic (LIBRARY_OWNER + al)) o1 ∧ EvmDelegate view w o1 res) ∧
    (∀ o1, exec e (toFelts input) value isStatic (LIBRARY_OWNER + al)
          (entered wr w value isStatic (LIBRARY_OWNER + al)) o1 →
      ∃ res, RtDelegate wr cls sel libs e a value isStatic input w res ∧ EvmDelegate view w o1 res) := by
  have hal : al < 2 ^ 160 := ha ▸ low160_lt a
  have ho : LIBRARY_OWNER + al < 2 ^ 256 := by unfold LIBRARY_OWNER; omega
  have hs : (if isStatic then 1 else 0) < 2 ^ 256 := by split <;> decide
  obtain ⟨r0, r1, r2, r3⟩ := entry_reads rd wr hrw hro w value hv isStatic _ ho
  have hcls : classOf libs al = h := classOf_lookup libs al h hc hm
  have hh : h ≠ 0 := (checkTable_mem hc _ hm).2.2
  -- the bookkeeping is invisible
  have va : view (arm wr w value isStatic (LIBRARY_OWNER + al)) = view w := by
    unfold arm; rw [hview _ _ _ ho, hview _ _ _ hs, hview _ _ _ hv, hview _ _ _ (by decide)]
  have v0 : ∀ w', view (wr w' 0 0) = view w' := fun w' => hview _ _ _ (by decide)
  have ve : view (entered wr w value isStatic (LIBRARY_OWNER + al)) = view w := by
    unfold entered; rw [v0, va]
  -- the library's entry point on the armed world
  have hds : deSpan (serSpan (toFelts input)) = some (toFelts input, []) := by
    have := deSpan_ser (toFelts input) []; rwa [List.append_nil] at this
  have entry : ∀ o, compiled e sel (serSpan (toFelts input)) (arm wr w value isStatic (LIBRARY_OWNER + al)) o ↔
      ∃ o1, exec e (toFelts input) value isStatic (LIBRARY_OWNER + al)
        (entered wr w value isStatic (LIBRARY_OWNER + al)) o1 ∧ o = SplitProof.spanOut o1 := by
    intro o
    rw [hentry]
    unfold DelegEntry
    rw [hds]
    simp only [r0, ↓reduceIte, r1, r2, r3]
    rfl
  have rt : ∀ res, RtDelegate wr cls sel libs e a value isStatic input w res ↔
      ∃ o, LibCall cls e h sel (serSpan (toFelts input)) (arm wr w value isStatic (LIBRARY_OWNER + al)) o ∧
        res = (decode o).map fun r => (r.1, r.2, wr (after (arm wr w value isStatic (LIBRARY_OWNER + al)) o) 0 0) := by
    intro res
    unfold RtDelegate
    rw [ha, hcls]
    exact ⟨fun h' => h'.2, fun h' => ⟨hh, h'⟩⟩
  refine ⟨ve, ?_, ?_⟩
  · intro res hres
    obtain ⟨o, hl, rfl⟩ := (rt res).1 hres
    cases hl with
    | ok hc' he =>
      rw [hdecl] at hc'; cases hc'
      obtain ⟨o1, hx, hsp⟩ := (entry _).1 he
      refine ⟨o1, hx, ?_⟩
      cases o1 with
      | ok r1' w1' =>
        simp only [SplitProof.spanOut, Out.ok.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        obtain ⟨b, hb, rfl⟩ := hform _ _ _ _ _ _ _ hx
        refine ⟨b, _, rfl, ?_, v0 _⟩
        rw [decode_ok b hb]; rfl
      | panic q => simp [SplitProof.spanOut] at hsp
    | panic extra hc' he =>
      rw [hdecl] at hc'; cases hc'
      obtain ⟨o1, hx, hsp⟩ := (entry _).1 he
      refine ⟨o1, hx, ?_⟩
      cases o1 with
      | ok r1' w1' => simp [SplitProof.spanOut] at hsp
      | panic q =>
        simp only [SplitProof.spanOut, Out.panic.injEq] at hsp
        subst hsp
        refine ⟨wr (arm wr w value isStatic (LIBRARY_OWNER + al)) 0 0, by rw [v0, va], ?_⟩
        rcases hform _ _ _ _ _ _ _ hx with ⟨b, x, hb, rfl⟩ | ⟨t, q', rfl, ht⟩
        · refine Or.inl ⟨b, x, rfl, ?_⟩
          rw [List.cons_append, List.append_assoc, decode_tag b hb]; rfl
        · refine Or.inr ⟨⟨t, q', rfl, ht⟩, ?_⟩
          rw [List.cons_append, decode_other t _ ht]; rfl
  · intro o1 hx
    have he := (entry (SplitProof.spanOut o1)).2 ⟨o1, hx, rfl⟩
    cases o1 with
    | ok r w' =>
      obtain ⟨b, hb, rfl⟩ := hform _ _ _ _ _ _ _ hx
      refine ⟨some (true, b, wr w' 0 0), (rt _).2 ⟨_, .ok hdecl he, ?_⟩, b, _, rfl, rfl, v0 _⟩
      rw [decode_ok b hb]; rfl
    | panic p =>
      have hl : LibCall cls e h sel (serSpan (toFelts input)) (arm wr w value isStatic (LIBRARY_OWNER + al))
          (.panic (p ++ [])) := .panic [] hdecl he
      rw [List.append_nil] at hl
      rcases hform _ _ _ _ _ _ _ hx with ⟨b, x, hb, rfl⟩ | ⟨t, q', rfl, ht⟩
      · refine ⟨some (false, b, wr (arm wr w value isStatic (LIBRARY_OWNER + al)) 0 0), (rt _).2 ⟨_, hl, ?_⟩,
          _, by rw [v0, va], Or.inl ⟨b, x, rfl, rfl⟩⟩
        rw [decode_tag b hb]; rfl
      · refine ⟨some (false, Bytes.empty, wr (arm wr w value isStatic (LIBRARY_OWNER + al)) 0 0),
          (rt _).2 ⟨_, hl, ?_⟩, _, by rw [v0, va], Or.inr ⟨⟨t, q', rfl, ht⟩, rfl⟩⟩
        rw [decode_other t _ ht]; rfl

end deleg

/-! ## The bookkeeping slots in the runtime's storage (Storage.lean) -/

/-- The laws `lib_delegatecall` asks of `rd` / `wr` hold for rt::env's
`read_slot` / `write_slot` of the namespace 'hd.delegate' (`ns`), and a
write there leaves every slot of every other namespace (contract storage,
transient storage, hyperdrive's other records) unchanged, given the
storage addressing assumption of Storage.lean (A injective). -/
theorem storage_laws (A : Nat → Nat → Nat → Nat) (hA : StorageProof.Injective A) (ns : Nat) :
    (∀ S k v, v < 2 ^ 256 → StorageProof.read A (StorageProof.write A S ns k v) ns k = v) ∧
    (∀ S k k' v, k ≠ k' → v < 2 ^ 256 →
      StorageProof.read A (StorageProof.write A S ns k v) ns k' = StorageProof.read A S ns k') ∧
    (∀ S k v, v < 2 ^ 256 → ∀ ns' s, ns' ≠ ns →
      StorageProof.read A (StorageProof.write A S ns k v) ns' s = StorageProof.read A S ns' s) := by
  have base := fun S k v (hv : v < 2 ^ 256) =>
    StorageProof.write_eq A hA S (fun ns s => StorageProof.read A S ns s) (fun _ _ => rfl) ns k v hv
  refine ⟨fun S k v hv => ?_, fun S k k' v hkk hv => ?_, fun S k v hv ns' s hn => ?_⟩
  · have := base S k v hv ns k; simpa using this
  · have := base S k v hv ns k'
    have hk : k' ≠ k := fun e => hkk e.symm
    simpa [hk] using this
  · have := base S k v hv ns' s
    simpa [hn] using this

end Hyperdrive.LinkProof
