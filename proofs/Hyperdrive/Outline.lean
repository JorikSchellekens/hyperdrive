import Hyperdrive.Split
import Hyperdrive.Keccak

/-
Outlining (crates/hd-lower/src/outline.rs, runtime/rt/outline.cairo): a
Yul function too large for its class runs in an outline class, and its
callers' classes call a stub that sends the arguments and the frame there by
library call (LibCall.lean) and takes back the results, the frame and how it
ended.

The runtime frame is modelled concretely (`Ctx`): memory as rt::memory's
u128 chunks and msize, the keccak cache, rt::ctx::Frame field by field, and
the world. The wire format is transcribed from rt/outline.cairo: `frameOut`
(`frame_out`), `frameIn` (`frame_in`), `frameBack` / `takeBack` /
`restore` (`frame_back`, `frame_restore`), `stubArgs` / `decRet` /
`StubRes` (`call`), `decEnter` / `ctxIn` (`enter`), `leaveOut` (`leave`);
memory moves with Memory.lean's transcriptions of `memory::read` and
`copy_from_bytes`. `ProgO` is the outlined program: in class c, each call of
a function stubbed there is the library call, and the outline class runs
the function's body under its own `ProgO`.

Proved here:
  - round trips: `frameIn_out` (every frame field and the memory bytes),
    `takeBack_out`, `decEnter_enc`, `decRet_val` / `decRet_halt`,
    `memB_copy` (memory below msize, through `read` and `copy_from_bytes`,
    including msize), `ctxIn_eq` (the outline class starts from the
    caller's frame with an empty keccak cache), `restore_eq` (the caller
    ends with the callee's frame and memory and its own cache);
  - `leave_fail` / `leave_panic`: failing halts panic with their own data;
    `return` and `stop` come back as values;
  - `builtin_sim`: with `keccak256` the only builtin touching the cache, as
    `cacheStep` on a content key, states that differ only in sound caches
    behave the same (KeccakProof.cache_eq), so not carrying the cache is
    safe;
  - `outline_fwd`, `outline_bwd`, `outline_correct`: the unsplit and the
    outlined program have the same outcomes, by induction on call depth,
    through generic simulation lemmas (`ev_sim`, `exec_sim`, `call_sim`) and
    a preorder that every execution respects (`exec_le`: msize grows, the
    fixed frame fields do not change).
What stays assumed (the hypotheses `Hyps`; named in ASSUMPTIONS.md):
  - A-OUTLINE-RT: the builtins (the runtime library, already trusted and
    tested against revm) keep rt's invariants (u128 chunks, memory zero from
    msize on, msize a multiple of 32 below 2^32, canonical byte strings),
    never shrink msize or change calldata, code, the static flag, value or
    code owner, return 256-bit words, and only `keccak256` touches the
    cache, as `cacheStep` on an injective content key;
  - A-SPLIT-HASH: the hash embedded for outline class k names it;
  - the library call itself (LibCall.lean: LC-CONTEXT, LC-RESULT,
    LC-PANIC).
Every class runs the runtime object's functions unchanged; that the Yul ->
Yul passes keep them equivalent is Passes.lean's business.
-/

namespace Hyperdrive.OutlineProof

open Hyperdrive Hyperdrive.LibCallProof

/-! ## Simulations of the Yul semantics

Generic facts: an execution under one oracle is matched by one under
another oracle from a related state, if the oracles' results are related
(`SimO`); and a preorder on states that every oracle step respects holds
between the start and the end of every execution (`exec_le`). -/

section generic
variable {St H : Type}

/-- Related results: values with related states and equal words; halts as `HR` says. -/
def RR (R : St → St → Prop) (HR : St → H → St → H → Prop) : Res St H → Res St H → Prop
  | .val s vs, .val s' vs' => R s s' ∧ vs = vs'
  | .halt s h, .halt s' h' => HR s h s' h'
  | _, _ => False

/-- Related outcomes: the same kind and environment, related states; halts as `HR` says. -/
def OR (R : St → St → Prop) (HR : St → H → St → H → Prop) : OutY St H → OutY St H → Prop
  | .normal y s, .normal y' s' => y = y' ∧ R s s'
  | .brk y s, .brk y' s' => y = y' ∧ R s s'
  | .cont y s, .cont y' s' => y = y' ∧ R s s'
  | .leave y s, .leave y' s' => y = y' ∧ R s s'
  | .halt s h, .halt s' h' => HR s h s' h'
  | _, _ => False

/-- Every call under O1 is matched under O2 from a related state. -/
def SimO (R : St → St → Prop) (HR : St → H → St → H → Prop) (O1 O2 : Oracle St H) : Prop :=
  ∀ f vs st st' r, R st st' → O1 f vs st r → ∃ r', O2 f vs st' r' ∧ RR R HR r r'

variable {R : St → St → Prop} {HR : St → H → St → H → Prop}

theorem rr_val {s : St} {vs : List Word} {r' : Res St H} (h : RR R HR (.val s vs) r') :
    ∃ s', r' = .val s' vs ∧ R s s' := by
  cases r' with
  | val s' vs' => obtain ⟨h1, rfl⟩ := h; exact ⟨s', rfl, h1⟩
  | halt => cases h

theorem rr_halt {s : St} {hh : H} {r' : Res St H} (h : RR R HR (.halt s hh) r') :
    ∃ s' h', r' = .halt s' h' ∧ HR s hh s' h' := by
  cases r' with
  | val => cases h
  | halt s' h' => exact ⟨s', h', rfl, h⟩

theorem or_normal {y : Name → Word} {s : St} {o' : OutY St H} (h : OR R HR (.normal y s) o') :
    ∃ s', o' = .normal y s' ∧ R s s' := by
  cases o' <;> simp only [OR] at h
  obtain ⟨rfl, h⟩ := h; exact ⟨_, rfl, h⟩

theorem or_abrupt {o o' : OutY St H} (h : OR R HR o o') (ha : o.abrupt) : o'.abrupt := by
  cases o <;> cases o' <;> simp_all [OR, OutY.abrupt]

theorem or_exit {o o' : OutY St H} (h : OR R HR o o') (ha : o.exit) : o'.exit := by
  cases o <;> cases o' <;> simp_all [OR, OutY.exit]

theorem or_next {o o' : OutY St H} {y : Name → Word} {s : St} (h : OR R HR o o') (hn : o.next y s) :
    ∃ s', o'.next y s' ∧ R s s' := by
  cases o <;> cases o' <;> simp only [OR, OutY.next] at h hn
  · obtain ⟨rfl, rfl⟩ := hn; obtain ⟨rfl, h⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, h⟩
  · obtain ⟨rfl, rfl⟩ := hn; obtain ⟨rfl, h⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, h⟩

variable {O1 O2 : Oracle St H} (hO : SimO R HR O1 O2)
include hO

theorem ev_sim {env : Name → Word} {st : St} {k : Code} {r : Res St H} (h : Ev O1 env st k r) :
    ∀ st', R st st' → ∃ r', Ev O2 env st' k r' ∧ RR R HR r r' := by
  induction h with
  | lit => intro st' hr; exact ⟨_, .lit, hr, rfl⟩
  | var => intro st' hr; exact ⟨_, .var, hr, rfl⟩
  | call _ ho ih =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ih st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨r2, o2, h2⟩ := hO _ _ _ _ _ hs1 ho
    exact ⟨r2, .call e1 o2, h2⟩
  | callHalt _ ih =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ih st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .callHalt e1, hs1⟩
  | nil => intro st' hr; exact ⟨_, .nil, hr, rfl⟩
  | cons _ _ ih1 ih2 =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ih1 st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨r2, e2, h2⟩ := ih2 s1 hs1
    obtain ⟨s2, rfl, hs2⟩ := rr_val h2
    exact ⟨_, .cons e1 e2, hs2, rfl⟩
  | haltTail _ ih =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ih st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .haltTail e1, hs1⟩
  | haltHead _ _ ih1 ih2 =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ih1 st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨r2, e2, h2⟩ := ih2 s1 hs1
    obtain ⟨s2, h2', rfl, hs2⟩ := rr_halt h2
    exact ⟨_, .haltHead e1 e2, hs2⟩

theorem exec_sim {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O1 y st s o) :
    ∀ st', R st st' → ∃ o', ExecY O2 y st' s o' ∧ OR R HR o o' := by
  induction h with
  | blockNil => intro st' hr; exact ⟨_, .blockNil, rfl, hr⟩
  | blockCons _ _ ih1 ih2 =>
    intro st' hr
    obtain ⟨o1, e1, h1⟩ := ih1 st' hr
    obtain ⟨s1, rfl, hs1⟩ := or_normal h1
    obtain ⟨o2, e2, h2⟩ := ih2 s1 hs1
    exact ⟨o2, .blockCons e1 e2, h2⟩
  | blockAbrupt _ ha ih =>
    intro st' hr
    obtain ⟨o1, e1, h1⟩ := ih st' hr
    exact ⟨o1, .blockAbrupt e1 (or_abrupt h1 ha), h1⟩
  | letSome he hl =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .letSome e1 hl, rfl, hs1⟩
  | letNone => intro st' hr; exact ⟨_, .letNone, rfl, hr⟩
  | letHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .letHalt e1, hs1⟩
  | assign he hl =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .assign e1 hl, rfl, hs1⟩
  | assignHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .assignHalt e1, hs1⟩
  | expr he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .expr e1, rfl, hs1⟩
  | exprHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .exprHalt e1, hs1⟩
  | ifFalse he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .ifFalse e1, rfl, hs1⟩
  | ifTrue he hv _ ih =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨o2, e2, h2⟩ := ih s1 hs1
    exact ⟨o2, .ifTrue e1 hv e2, h2⟩
  | ifHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .ifHalt e1, hs1⟩
  | switchHit he hs _ ih =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨o2, e2, h2⟩ := ih s1 hs1
    exact ⟨o2, .switchHit e1 hs e2, h2⟩
  | switchMiss he hs =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .switchMiss e1 hs, rfl, hs1⟩
  | switchHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .switchHalt e1, hs1⟩
  | brk => intro st' hr; exact ⟨_, .brk, rfl, hr⟩
  | cont => intro st' hr; exact ⟨_, .cont, rfl, hr⟩
  | leave => intro st' hr; exact ⟨_, .leave, rfl, hr⟩
  | for_ _ _ ih1 ih2 =>
    intro st' hr
    obtain ⟨o1, e1, h1⟩ := ih1 st' hr
    obtain ⟨s1, rfl, hs1⟩ := or_normal h1
    obtain ⟨o2, e2, h2⟩ := ih2 s1 hs1
    exact ⟨o2, .for_ e1 e2, h2⟩
  | forExit _ hx ih =>
    intro st' hr
    obtain ⟨o1, e1, h1⟩ := ih st' hr
    exact ⟨o1, .forExit e1 (or_exit h1 hx), h1⟩
  | loopDone he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    exact ⟨_, .loopDone e1, rfl, hs1⟩
  | loopHalt he =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, h1', rfl, hs1⟩ := rr_halt h1
    exact ⟨_, .loopHalt e1, hs1⟩
  | loopNext he hv _ hn _ _ ihb ihp ihl =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨ob, eb, hb⟩ := ihb s1 hs1
    obtain ⟨s2, hn', hs2⟩ := or_next hb hn
    obtain ⟨op, ep, hp⟩ := ihp s2 hs2
    obtain ⟨s3, rfl, hs3⟩ := or_normal hp
    obtain ⟨ol, el, hl⟩ := ihl s3 hs3
    exact ⟨ol, .loopNext e1 hv eb hn' ep el, hl⟩
  | loopBreak he hv _ ihb =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨ob, eb, hb⟩ := ihb s1 hs1
    cases ob <;> simp only [OR] at hb
    obtain ⟨rfl, hb⟩ := hb
    exact ⟨_, .loopBreak e1 hv eb, rfl, hb⟩
  | loopBodyExit he hv _ hx ihb =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨ob, eb, hb⟩ := ihb s1 hs1
    exact ⟨ob, .loopBodyExit e1 hv eb (or_exit hb hx), hb⟩
  | loopPostExit he hv _ hn _ hx ihb ihp =>
    intro st' hr
    obtain ⟨r1, e1, h1⟩ := ev_sim hO he st' hr
    obtain ⟨s1, rfl, hs1⟩ := rr_val h1
    obtain ⟨ob, eb, hb⟩ := ihb s1 hs1
    obtain ⟨s2, hn', hs2⟩ := or_next hb hn
    obtain ⟨op, ep, hp⟩ := ihp s2 hs2
    exact ⟨op, .loopPostExit e1 hv eb hn' ep (or_exit hp hx), hp⟩

theorem call_sim {fd : FunDef} {vs : List Word} {st : St} {r : Res St H} (h : CallY O1 fd vs st r) :
    ∀ st', R st st' → ∃ r', CallY O2 fd vs st' r' ∧ RR R HR r r' := by
  intro st' hr
  cases h with
  | done he =>
    obtain ⟨o, e, ho⟩ := exec_sim hO he st' hr
    obtain ⟨s', rfl, hs⟩ := or_normal ho
    exact ⟨_, .done e, hs, rfl⟩
  | leave he =>
    obtain ⟨o, e, ho⟩ := exec_sim hO he st' hr
    cases o <;> simp only [OR] at ho
    obtain ⟨rfl, hs⟩ := ho
    exact ⟨_, .leave e, hs, rfl⟩
  | halt he =>
    obtain ⟨o, e, ho⟩ := exec_sim hO he st' hr
    cases o <;> simp only [OR] at ho
    exact ⟨_, .halt e, ho⟩

end generic

/-! ### A preorder every step respects holds across an execution -/

section mono
variable {St H : Type} (I : St → Prop) (Le : St → St → Prop) (Q : H → Prop)
  (refl : ∀ s, I s → Le s s) (trans : ∀ a b c, Le a b → Le b c → Le a c) (inv : ∀ a b, Le a b → I a → I b)

def resSt {St H : Type} : Res St H → St
  | .val s _ => s
  | .halt s _ => s

def outSt {St H : Type} : OutY St H → St
  | .normal _ s | .brk _ s | .cont _ s | .leave _ s | .halt s _ => s

def ResQ {St H : Type} (Q : H → Prop) : Res St H → Prop
  | .val .. => True
  | .halt _ h => Q h

def OutQ {St H : Type} (Q : H → Prop) : OutY St H → Prop
  | .halt _ h => Q h
  | _ => True

/-- Every call from a state satisfying `I` ends in a state `Le`-after it,
and every halt it produces satisfies `Q`. -/
def Mono (O : Oracle St H) : Prop := ∀ f vs st r, I st → O f vs st r → Le st (resSt r) ∧ ResQ Q r

variable {O : Oracle St H} (hO : Mono I Le Q O)
include refl trans inv hO

theorem ev_le {env : Name → Word} {st : St} {k : Code} {r : Res St H} (h : Ev O env st k r) :
    I st → Le st (resSt r) ∧ ResQ Q r := by
  induction h with
  | lit | var | nil => intro i; exact ⟨refl _ i, trivial⟩
  | call _ ho ih =>
    intro i; have a := ih i; have b := hO _ _ _ _ (inv _ _ a.1 i) ho
    exact ⟨trans _ _ _ a.1 b.1, b.2⟩
  | callHalt _ ih => exact ih
  | cons _ _ ih1 ih2 =>
    intro i; have a := ih1 i; have b := ih2 (inv _ _ a.1 i); exact ⟨trans _ _ _ a.1 b.1, trivial⟩
  | haltTail _ ih => exact ih
  | haltHead _ _ ih1 ih2 =>
    intro i; have a := ih1 i; have b := ih2 (inv _ _ a.1 i); exact ⟨trans _ _ _ a.1 b.1, b.2⟩

theorem exec_le {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    I st → Le st (outSt o) ∧ OutQ Q o := by
  have ev := fun {env st k r} (h : Ev O env st k r) => ev_le I Le Q refl trans inv hO h
  have nx : ∀ {o : OutY St H} {y s}, o.next y s → outSt o = s := by
    intro o y s hn; cases o <;> simp_all [OutY.next, outSt]
  have seq : ∀ {a b : St} {o : OutY St H}, I a → Le a b → (I b → Le b (outSt o) ∧ OutQ Q o) →
      Le a (outSt o) ∧ OutQ Q o := by
    intro a b o ia l k; have := k (inv _ _ l ia); exact ⟨trans _ _ _ l this.1, this.2⟩
  induction h with
  | blockNil | letNone | brk | cont | leave => intro i; exact ⟨refl _ i, trivial⟩
  | blockCons _ _ ih1 ih2 => intro i; exact seq i (ih1 i).1 ih2
  | blockAbrupt _ _ ih => exact ih
  | letSome he | assign he | expr he | ifFalse he | switchMiss he | loopDone he =>
    intro i; exact ⟨(ev he i).1, trivial⟩
  | letHalt he | assignHalt he | exprHalt he | ifHalt he | switchHalt he | loopHalt he => exact ev he
  | ifTrue he _ _ ih => intro i; exact seq i (ev he i).1 ih
  | switchHit he _ _ ih => intro i; exact seq i (ev he i).1 ih
  | for_ _ _ ih1 ih2 => intro i; exact seq i (ih1 i).1 ih2
  | forExit _ _ ih => exact ih
  | loopNext he _ _ hn _ _ ihb ihp ihl =>
    intro i
    have a := (ev he i).1
    have b := (ihb (inv _ _ a i)).1
    rw [nx hn] at b
    have ab := trans _ _ _ a b
    have c := (ihp (inv _ _ ab i)).1
    exact seq i (trans _ _ _ ab c) ihl
  | loopBreak he _ _ ihb => intro i; exact seq i (ev he i).1 ihb
  | loopBodyExit he _ _ _ ihb => intro i; exact seq i (ev he i).1 ihb
  | loopPostExit he _ _ hn _ _ ihb ihp =>
    intro i
    have a := (ev he i).1
    have b := (ihb (inv _ _ a i)).1
    rw [nx hn] at b
    exact seq i (trans _ _ _ a b) ihp

theorem call_le {fd : FunDef} {vs : List Word} {st : St} {r : Res St H} (h : CallY O fd vs st r) :
    I st → Le st (resSt r) ∧ ResQ Q r := by
  intro i
  cases h with
  | done he => exact ⟨(exec_le I Le Q refl trans inv hO he i).1, trivial⟩
  | leave he => exact ⟨(exec_le I Le Q refl trans inv hO he i).1, trivial⟩
  | halt he => exact exec_le I Le Q refl trans inv hO he i

end mono

/-! ### Programs respect the preorder -/

theorem prog_mono {St H : Type} (I : St → Prop) (Le : St → St → Prop) (Q : H → Prop)
    (refl : ∀ s, I s → Le s s) (trans : ∀ a b c, Le a b → Le b c → Le a c) (inv : ∀ a b, Le a b → I a → I b)
    {B : Oracle St H} (fs : Name → Option FunDef) (hB : Mono I Le Q B) : ∀ n, Mono I Le Q (ProgY B fs n)
  | 0 => fun f vs st r i h => hB f vs st r i h.2
  | n + 1 => fun f vs st r i h => by
    rcases h with ⟨_, hb⟩ | ⟨fd, _, hc⟩
    · exact hB f vs st r i hb
    · exact call_le I Le Q refl trans inv (prog_mono I Le Q refl trans inv fs hB n) hc i

/-! ## 256-bit words

Yul values are 256-bit words; the semantics leaves `Word` unbounded
(builtins are uninterpreted), but the outline stub sends words as two
u128 felts, so the theorems need every word that reaches it to fit. Every
literal of the program fits (`sOK`), and every builtin returns words that
fit (`OracleB`); then so does everything else (`exec_bnd`). Calls also
have fewer than 2^32 arguments (the stub sends the count as a u32). -/

def WsB (vs : List Word) : Prop := ∀ v ∈ vs, v < 2 ^ 256
def EnvB (y : Name → Word) : Prop := ∀ x, y x < 2 ^ 256

mutual
def eOK : Expr → Prop
  | .lit v => v < 2 ^ 256
  | .var _ => True
  | .call _ args => args.length < 2 ^ 32 ∧ esOK args
def esOK : List Expr → Prop
  | [] => True
  | e :: es => eOK e ∧ esOK es
end

def oeOK : Option Expr → Prop
  | none => True
  | some e => eOK e

mutual
def sOK : Stmt → Prop
  | .block ss => ssOK ss
  | .letv _ e => oeOK e
  | .assign _ e => eOK e
  | .expr e => eOK e
  | .if_ c b => eOK c ∧ ssOK b
  | .switch e cs d => eOK e ∧ csOK cs ∧ doOK d
  | .for_ i c p b => ssOK i ∧ eOK c ∧ ssOK p ∧ ssOK b
  | .loop_ c p b => eOK c ∧ ssOK p ∧ ssOK b
  | .brk | .cont | .leave => True
def ssOK : List Stmt → Prop
  | [] => True
  | s :: ss => sOK s ∧ ssOK ss
def csOK : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => ssOK b ∧ csOK cs
def doOK : Option (List Stmt) → Prop
  | none => True
  | some b => ssOK b
end

def codeOK : Code → Prop
  | .one e => eOK e
  | .args es => esOK es

theorem select_ok (v : Word) : ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)) (b : List Stmt),
    csOK cs → doOK d → select v cs d = some b → ssOK b
  | [], d, b, _, hd, h => by
    cases d with
    | none => cases h
    | some b' => simp only [select, Option.some.injEq] at h; subst h; exact hd
  | (u, b') :: cs, d, b, hc, hd, h => by
    simp only [select] at h
    simp only [csOK] at hc
    split at h
    · cases h; exact hc.1
    · exact select_ok v cs d b hc.2 hd h

theorem upd_bnd {y : Name → Word} (hy : EnvB y) : ∀ (xs : List Name) (vs : List Word), WsB vs → EnvB (upd y xs vs)
  | [], _, _ => by simpa [upd] using hy
  | _ :: _, [], _ => by simpa [upd] using hy
  | x :: xs, v :: vs, hv => by
    intro z
    simp only [upd]
    split
    · exact hv v (by simp)
    · exact upd_bnd hy xs vs (fun w hw => hv w (by simp [hw])) z

theorem ev_args_len {St H : Type} {O : Oracle St H} {env : Name → Word} :
    ∀ (es : List Expr) {st st' : St} {vs : List Word}, Ev O env st (.args es) (.val st' vs) → vs.length = es.length
  | [], _, _, _, h => by cases h; rfl
  | _ :: es, _, _, _, h => by
    cases h with
    | cons h1 _ => simp [ev_args_len es h1]

section bnd
variable {St H : Type}

def ResB : Res St H → Prop
  | .val _ vs => WsB vs
  | .halt .. => True

def OutB : OutY St H → Prop
  | .normal y _ | .brk y _ | .cont y _ | .leave y _ => EnvB y
  | .halt .. => True

/-- Calls with 256-bit arguments (fewer than 2^32 of them) return 256-bit words. -/
def OracleB (O : Oracle St H) : Prop := ∀ f vs st r, WsB vs → O f vs st r → ResB r

/-- The oracle restricted to such calls. -/
def Bnd (O : Oracle St H) : Oracle St H := fun f vs st r => WsB vs ∧ vs.length < 2 ^ 32 ∧ O f vs st r

variable {O : Oracle St H} (hO : OracleB O)
include hO

theorem ev_bnd {env : Name → Word} {st : St} {k : Code} {r : Res St H} (h : Ev O env st k r) :
    EnvB env → codeOK k → Ev (Bnd O) env st k r ∧ ResB r := by
  induction h with
  | lit => intro _ hk; exact ⟨.lit, by simpa [codeOK, eOK, ResB, WsB] using hk⟩
  | var => intro he _; exact ⟨.var, by simpa [ResB, WsB] using he _⟩
  | @call st st1 f args vs r h1 ho ih =>
    intro he hk
    simp only [codeOK, eOK] at hk
    obtain ⟨e1, b1⟩ := ih he (by simpa [codeOK] using hk.2)
    have hl : vs.length < 2 ^ 32 := by rw [ev_args_len args h1]; exact hk.1
    exact ⟨.call e1 ⟨b1, hl, ho⟩, hO _ _ _ _ b1 ho⟩
  | callHalt _ ih =>
    intro he hk
    simp only [codeOK, eOK] at hk
    exact ⟨.callHalt (ih he (by simpa [codeOK] using hk.2)).1, trivial⟩
  | nil => intro _ _; exact ⟨.nil, by simp [ResB, WsB]⟩
  | cons _ _ ih1 ih2 =>
    intro he hk
    simp only [codeOK, esOK] at hk
    obtain ⟨e1, b1⟩ := ih1 he (by simpa [codeOK] using hk.2)
    obtain ⟨e2, b2⟩ := ih2 he (by simpa [codeOK] using hk.1)
    refine ⟨.cons e1 e2, ?_⟩
    simp only [ResB, WsB, List.mem_cons] at b1 b2 ⊢
    rintro w (rfl | hw)
    · exact b2 w (by simp)
    · exact b1 w hw
  | haltTail _ ih =>
    intro he hk
    simp only [codeOK, esOK] at hk
    exact ⟨.haltTail (ih he (by simpa [codeOK] using hk.2)).1, trivial⟩
  | haltHead _ _ ih1 ih2 =>
    intro he hk
    simp only [codeOK, esOK] at hk
    exact ⟨.haltHead (ih1 he (by simpa [codeOK] using hk.2)).1 (ih2 he (by simpa [codeOK] using hk.1)).1, trivial⟩

theorem exec_bnd {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    EnvB y → sOK s → ExecY (Bnd O) y st s o ∧ OutB o := by
  have ev := fun {env st e r} (h : Ev O env st (.one e) r) (he : EnvB env) (hk : eOK e) =>
    ev_bnd hO h he (by simpa [codeOK] using hk)
  have nx : ∀ {o : OutY St H} {y s}, o.next y s → OutB o → EnvB y := by
    intro o y s hn hb; cases o <;> simp_all [OutY.next, OutB]
  induction h with
  | blockNil => intro hy _; exact ⟨.blockNil, hy⟩
  | blockCons _ _ ih1 ih2 =>
    intro hy hs
    simp only [sOK, ssOK] at hs
    obtain ⟨e1, b1⟩ := ih1 hy hs.1
    obtain ⟨e2, b2⟩ := ih2 b1 (by simpa [sOK] using hs.2)
    exact ⟨.blockCons e1 e2, b2⟩
  | blockAbrupt _ ha ih =>
    intro hy hs
    simp only [sOK, ssOK] at hs
    obtain ⟨e1, b1⟩ := ih hy hs.1
    exact ⟨.blockAbrupt e1 ha, b1⟩
  | letSome he hl =>
    intro hy hs
    simp only [sOK, oeOK] at hs
    obtain ⟨e1, b1⟩ := ev he hy hs
    exact ⟨.letSome e1 hl, upd_bnd hy _ _ b1⟩
  | letNone =>
    intro hy _
    exact ⟨.letNone, upd_bnd hy _ _ (by simp [WsB])⟩
  | letHalt he =>
    intro hy hs
    simp only [sOK, oeOK] at hs
    exact ⟨.letHalt (ev he hy hs).1, trivial⟩
  | assign he hl =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨e1, b1⟩ := ev he hy hs
    exact ⟨.assign e1 hl, upd_bnd hy _ _ b1⟩
  | assignHalt he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.assignHalt (ev he hy hs).1, trivial⟩
  | expr he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.expr (ev he hy hs).1, hy⟩
  | exprHalt he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.exprHalt (ev he hy hs).1, trivial⟩
  | ifFalse he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.ifFalse (ev he hy hs.1).1, hy⟩
  | ifTrue he hv _ ih =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨e2, b2⟩ := ih hy (by simpa [sOK] using hs.2)
    exact ⟨.ifTrue (ev he hy hs.1).1 hv e2, b2⟩
  | ifHalt he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.ifHalt (ev he hy hs.1).1, trivial⟩
  | switchHit he hsel _ ih =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨e2, b2⟩ := ih hy (by simpa [sOK] using select_ok _ _ _ _ hs.2.1 hs.2.2 hsel)
    exact ⟨.switchHit (ev he hy hs.1).1 hsel e2, b2⟩
  | switchMiss he hsel =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.switchMiss (ev he hy hs.1).1 hsel, hy⟩
  | switchHalt he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.switchHalt (ev he hy hs.1).1, trivial⟩
  | brk => intro hy _; exact ⟨.brk, hy⟩
  | cont => intro hy _; exact ⟨.cont, hy⟩
  | leave => intro hy _; exact ⟨.leave, hy⟩
  | for_ _ _ ih1 ih2 =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨e1, b1⟩ := ih1 hy (by simpa [sOK] using hs.1)
    obtain ⟨e2, b2⟩ := ih2 b1 (by simp only [sOK]; exact hs.2)
    exact ⟨.for_ e1 e2, b2⟩
  | forExit _ hx ih =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨e1, b1⟩ := ih hy (by simpa [sOK] using hs.1)
    exact ⟨.forExit e1 hx, b1⟩
  | loopDone he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.loopDone (ev he hy hs.1).1, hy⟩
  | loopHalt he =>
    intro hy hs
    simp only [sOK] at hs
    exact ⟨.loopHalt (ev he hy hs.1).1, trivial⟩
  | loopNext he hv _ hn _ _ ihb ihp ihl =>
    intro hy hs
    have hs' := hs
    simp only [sOK] at hs
    obtain ⟨eb, bb⟩ := ihb hy (by simpa [sOK] using hs.2.2)
    obtain ⟨ep, bp⟩ := ihp (nx hn bb) (by simpa [sOK] using hs.2.1)
    obtain ⟨el, bl⟩ := ihl bp hs'
    exact ⟨.loopNext (ev he hy hs.1).1 hv eb hn ep el, bl⟩
  | loopBreak he hv _ ihb =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨eb, bb⟩ := ihb hy (by simpa [sOK] using hs.2.2)
    exact ⟨.loopBreak (ev he hy hs.1).1 hv eb, bb⟩
  | loopBodyExit he hv _ hx ihb =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨eb, bb⟩ := ihb hy (by simpa [sOK] using hs.2.2)
    exact ⟨.loopBodyExit (ev he hy hs.1).1 hv eb hx, bb⟩
  | loopPostExit he hv _ hn _ hx ihb ihp =>
    intro hy hs
    simp only [sOK] at hs
    obtain ⟨eb, bb⟩ := ihb hy (by simpa [sOK] using hs.2.2)
    obtain ⟨ep, bp⟩ := ihp (nx hn bb) (by simpa [sOK] using hs.2.1)
    exact ⟨.loopPostExit (ev he hy hs.1).1 hv eb hn ep hx, bp⟩

/-- A function whose body has 256-bit literals and fewer than 2^32 results. -/
def FunOK (fd : FunDef) : Prop := ssOK fd.body ∧ fd.rets.length < 2 ^ 32

omit hO in
theorem frame_bnd (fd : FunDef) (vs : List Word) (hv : WsB vs) : EnvB (frameY fd vs) := by
  unfold frameY
  apply upd_bnd _ _ _ hv
  apply upd_bnd (fun _ => by decide) _ _
  intro v hv'; simp [zeros] at hv'; obtain ⟨_, _, rfl⟩ := hv'; decide

theorem call_bnd {fd : FunDef} (hfd : FunOK fd) {vs : List Word} {st : St} {r : Res St H}
    (h : CallY O fd vs st r) (hv : WsB vs) : CallY (Bnd O) fd vs st r ∧ ResB r := by
  have hb : sOK (.block fd.body) := by simpa [sOK] using hfd.1
  have mapB : ∀ y, EnvB y → WsB (fd.rets.map y) := by
    intro y hy w hw; simp at hw; obtain ⟨_, _, rfl⟩ := hw; exact hy _
  cases h with
  | done he =>
    obtain ⟨e, b⟩ := exec_bnd hO he (frame_bnd fd vs hv) hb
    exact ⟨.done e, mapB _ b⟩
  | leave he =>
    obtain ⟨e, b⟩ := exec_bnd hO he (frame_bnd fd vs hv) hb
    exact ⟨.leave e, mapB _ b⟩
  | halt he => exact ⟨.halt (exec_bnd hO he (frame_bnd fd vs hv) hb).1, trivial⟩

end bnd

theorem prog_bnd {St H : Type} {B : Oracle St H} (fs : Name → Option FunDef) (hB : OracleB B)
    (hfs : ∀ f fd, fs f = some fd → FunOK fd) : ∀ n, OracleB (ProgY B fs n)
  | 0 => fun f vs st r hv h => hB f vs st r hv h.2
  | n + 1 => fun f vs st r hv h => by
    rcases h with ⟨_, hb⟩ | ⟨fd, hf, hc⟩
    · exact hB f vs st r hv hb
    · exact (call_bnd (prog_bnd fs hB hfs n) (hfs f fd hf) hc hv).2

theorem callY_len {St H : Type} {O : Oracle St H} {fd : FunDef} {vs : List Word} {st st' : St} {ws : List Word}
    (h : CallY O fd vs st (.val st' ws)) : ws.length = fd.rets.length := by
  cases h <;> simp

/-! ## Memory in the frame (rt/outline.cairo `memory_bytes`, `set_memory`) -/

section memory
open MemoryProof

theorem two128' : (2 : Nat) ^ 128 = 256 ^ 16 := by decide

/-- Chunked memory is determined by its bytes. -/
theorem chunk_ext {c c' : Nat → Nat} (hc : Chunked c) (hc' : Chunked c') (h : ∀ a, byteOf c a = byteOf c' a) :
    c = c' := by
  funext k
  have e1 := be_chunk c k 0 16 (by decide)
  have e2 := be_chunk c' k 0 16 (by decide)
  have hb : byteOf c = byteOf c' := funext h
  rw [hb] at e1
  rw [e1] at e2
  have l1 := hc k
  have l2 := hc' k
  rw [two128'] at l1 l2
  simp only [Nat.sub_zero, Nat.sub_self, Nat.pow_zero, Nat.div_one] at e2
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at e2
  exact e2

theorem storeByte_chunked (c : Nat → Nat) (hc : Chunked c) (off v : Nat) (hv : v < 256) :
    Chunked (Rt.storeByte c off v) := by
  intro j
  unfold Rt.storeByte
  split
  · rename_i hj
    have he : 15 - off % 16 ≤ 15 := by omega
    rw [pow2_128_eq _ (by omega), Nat.pow_mul]
    simp only [show (2 : Nat) ^ 8 = 256 from rfl]
    have hxl := hc (off / 16)
    rw [two128'] at hxl ⊢
    generalize c (off / 16) = x at *
    generalize 15 - off % 16 = e at *
    have hs : 0 < 256 ^ e := Nat.pow_pos (by decide)
    have h16 : 256 ^ 16 = 256 * 256 ^ (15 - e) * 256 ^ e := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [h16] at hxl ⊢
    generalize 256 ^ e = s at *
    generalize 256 ^ (15 - e) = P at *
    have ha := Nat.div_add_mod x s
    have hr := Nat.mod_lt x hs
    generalize x / s = a at *
    generalize x % s = r at *
    have hq := Nat.div_add_mod a 256
    have ho := Nat.mod_lt a (show 0 < 256 by decide)
    generalize a / 256 = q at *
    generalize a % 256 = old at *
    subst ha
    have haP : a < 256 * P := by
      apply Nat.lt_of_mul_lt_mul_left (a := s)
      rw [Nat.mul_comm s (256 * P)]; omega
    have hqP : q + 1 ≤ P := by omega
    have k1 : s * (q + 1) ≤ s * P := Nat.mul_le_mul_left _ hqP
    have k2 : v * s ≤ 255 * s := Nat.mul_le_mul_right _ (by omega)
    subst hq
    rw [Nat.mul_add, Nat.mul_one] at k1
    have eq1 : s * (256 * q + old) = 256 * (s * q) + s * old := by rw [Nat.mul_add, Nat.mul_left_comm]
    have eq2 : 256 * P * s = 256 * (s * P) := by rw [Nat.mul_assoc, Nat.mul_comm P s]
    rw [eq1, eq2, Nat.mul_comm old s]
    generalize s * q = SQ at *
    generalize s * old = SO at *
    generalize s * P = SP at *
    generalize v * s = VS at *
    omega
  · exact hc j

theorem slow_chunked (sc : Nat → Nat) (srcLen dst srcOff stop : Nat) :
    ∀ (i : Nat) (c : Nat → Nat), Chunked c → Chunked (Rt.slow sc srcLen dst srcOff stop i c) := by
  intro i c hc
  rw [Rt.slow]
  split
  · apply slow_chunked
    apply storeByte_chunked _ hc
    split
    · exact sbyte_lt _ _
    · decide
  · exact hc
termination_by i => stop - i

theorem fast_chunked (sc : Nat → Nat) (hsc : Chunked sc) (srcLen dst srcOff len : Nat) :
    ∀ (i : Nat) (c : Nat → Nat), Chunked c → Chunked (Rt.fast sc srcLen dst srcOff len i c).2 := by
  intro i c hc
  rw [Rt.fast]
  split
  · refine fast_chunked sc hsc srcLen dst srcOff len _ _ ?_
    intro j
    show (if j = (dst + i) / 16 then (if srcOff + i < srcLen then Rt.chunkAt sc (srcOff + i) else 0) else c j) < 2 ^ 128
    split
    · split
      · exact chunkAt_lt sc hsc _
      · decide
    · exact hc j
  · exact hc
termination_by i => len - i

theorem copy_chunked (sc : Nat → Nat) (hsc : Chunked sc) (srcLen dst srcOff len : Nat) (c : Nat → Nat)
    (hc : Chunked c) : Chunked (Rt.copy sc srcLen dst srcOff len c) := by
  unfold Rt.copy
  exact slow_chunked _ _ _ _ _ _ _ (fast_chunked _ hsc _ _ _ _ _ _ (slow_chunked _ _ _ _ _ _ _ hc))

/-- `memory_bytes`: memory below msize, as a `Bytes` value. -/
def memB (mem : Nat → Nat) (size : Nat) : Bytes :=
  if size = 0 then Bytes.empty else ⟨size, Rt.read mem 0 size⟩

/-- `memory::expand(m, off, len)`'s new msize. -/
def expandSize (size off len : Nat) : Nat :=
  if len = 0 then size else if off + len > size then (off + len + 31) / 32 * 32 else size

/-- `set_memory(c, b)`: `copy_from_bytes(c.mem, 0, b, 0, b.len)` unless b is empty. -/
def setMemory (mem : Nat → Nat) (size : Nat) (b : Bytes) : (Nat → Nat) × Nat :=
  if b.len = 0 then (mem, size)
  else (Rt.copy (fun j => b.chunks.getD j 0) b.len 0 0 b.len mem, expandSize size 0 b.len)

/-- The memory invariant of the runtime: u128 chunks, zero at and above msize,
msize a multiple of 32 below 2^32 (memory::off32 halts beyond). -/
def MemInv (mem : Nat → Nat) (size : Nat) : Prop :=
  Chunked mem ∧ (∀ a, size ≤ a → byteOf mem a = 0) ∧ size % 32 = 0 ∧ size < 2 ^ 32

theorem memB_canon {mem : Nat → Nat} {size : Nat} (h : MemInv mem size) : (memB mem size).Canon := by
  unfold memB
  split
  · exact Bytes.empty_canon
  · obtain ⟨hc, _, h32, hlt⟩ := h
    obtain ⟨hl, _, _⟩ := read_spec mem 0 size
    have ch := (read_eq mem hc 0 size).2.2
    refine ⟨hlt, by simpa [nChunks] using hl, ?_, by intro h; simp only at h; omega⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := ch i
    simp only at this
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

/-- **Memory round trip.** Writing `memory_bytes` of (mem, size) over any
memory M that is zero from s0 ≤ size on gives back (mem, size). -/
theorem memB_copy {mem : Nat → Nat} {size : Nat} (h : MemInv mem size) (M : Nat → Nat) (s0 : Nat)
    (hM : Chunked M) (hz : ∀ a, s0 ≤ a → byteOf M a = 0) (hs : s0 ≤ size) (h0 : s0 % 32 = 0) :
    setMemory M s0 (memB mem size) = (mem, size) := by
  obtain ⟨hc, hzm, h32, _⟩ := h
  unfold memB
  split
  · rename_i e
    simp only [setMemory, Bytes.empty, ↓reduceIte, Prod.mk.injEq]
    exact ⟨chunk_ext hM hc (fun a => by rw [hz a (by omega), hzm a (by omega)]), by omega⟩
  · rename_i e
    simp only [setMemory, e, ↓reduceIte, Prod.mk.injEq]
    obtain ⟨r1, r2, r3⟩ := read_eq mem hc 0 size
    constructor
    · apply chunk_ext (copy_chunked _ r3 _ _ _ _ _ hM) hc
      intro a
      rw [copy_eq _ _ _ _ _ _ r3 (fun d hd => r2 _ (by omega))]
      unfold copied srcAt
      by_cases ha : a < size
      · have : 0 ≤ a ∧ a < 0 + size := by omega
        simp only [this, ↓reduceIte, Nat.zero_add, Nat.sub_zero, ha]
        simpa using r1 a ha
      · have : ¬ (0 ≤ a ∧ a < 0 + size) := by omega
        simp only [this, ↓reduceIte]
        rw [hz a (by omega), hzm a (by omega)]
    · unfold expandSize
      simp only [e, ↓reduceIte, Nat.zero_add]
      split <;> omega

end memory

/-! ## The frame on the wire (rt/outline.cairo) -/

/-- `push_word`: high, then low. -/
def serWord (v : Nat) : Felts := [v / 2 ^ 128, v % 2 ^ 128]

/-- `take_word`: two felts, each `try_into` u128. -/
def takeWord : Felts → Option (Nat × Felts)
  | h :: l :: rest => if h < 2 ^ 128 ∧ l < 2 ^ 128 then some (h * 2 ^ 128 + l, rest) else none
  | _ => none

/-- `take_felt(..).try_into::<u32>()`. -/
def takeU32 : Felts → Option (Nat × Felts)
  | x :: rest => if x < 2 ^ 32 then some (x, rest) else none
  | [] => none

/-- `n` words, in order (the loops of `call` and `enter`). -/
def takeWords : Nat → Felts → Option (List Nat × Felts)
  | 0, d => some ([], d)
  | n + 1, d => match takeWord d with
    | none => none
    | some (v, d) => match takeWords n d with
      | none => none
      | some (vs, d) => some (v :: vs, d)

theorem takeWord_ser (v : Nat) (hv : v < 2 ^ 256) (rest : Felts) : takeWord (serWord v ++ rest) = some (v, rest) := by
  have h1 : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have h2 : v / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hv)
  simp only [serWord, List.cons_append, List.nil_append, takeWord, h1, h2, and_self, ↓reduceIte]
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem takeWord_bnd {d : Felts} {v : Nat} {r : Felts} (h : takeWord d = some (v, r)) : v < 2 ^ 256 := by
  match d, h with
  | a :: b :: rest, h =>
    simp only [takeWord] at h
    split at h
    · rename_i hab
      cases h
      have : a * 2 ^ 128 + b < (a + 1) * 2 ^ 128 := by rw [Nat.succ_mul]; omega
      calc a * 2 ^ 128 + b < (a + 1) * 2 ^ 128 := this
        _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 256 := by rw [← Nat.pow_add]
    · cases h

theorem takeU32_of (x : Nat) (hx : x < 2 ^ 32) (rest : Felts) : takeU32 (x :: rest) = some (x, rest) := by
  simp [takeU32, hx]

theorem takeWords_ser : ∀ (vs : List Nat) (rest : Felts), WsB vs →
    takeWords vs.length (vs.flatMap serWord ++ rest) = some (vs, rest)
  | [], rest, _ => rfl
  | v :: vs, rest, hv => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, takeWords]
    rw [takeWord_ser v (hv v (by simp))]
    simp only
    rw [takeWords_ser vs rest (fun w hw => hv w (by simp [hw]))]

theorem takeWords_bnd : ∀ (n : Nat) {d : Felts} {vs : List Nat} {r : Felts}, takeWords n d = some (vs, r) → WsB vs
  | 0, _, _, _, h => by simp only [takeWords, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; simp [WsB]
  | n + 1, d, vs, r, h => by
    simp only [takeWords] at h
    split at h
    · cases h
    · rename_i v d1 hw
      split at h
      · cases h
      · rename_i vs1 d2 hws
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro w hw'
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | hw'
        · exact takeWord_bnd hw
        · exact takeWords_bnd n hws w hw'

/-- The frame invariant: canonical byte strings, a u256 value and caller
cache, a u32 child length. -/
def FrameInv (f : Frame) : Prop :=
  f.calldata.Canon ∧ f.returndata.Canon ∧ f.code.Canon ∧ f.value < 2 ^ 256 ∧ f.childLen < 2 ^ 32 ∧ f.caller < 2 ^ 256

/-- `frame_out`, given the frame and `memory_bytes`. -/
def frameOut (f : Frame) (m : Bytes) : Felts :=
  toFelts f.calldata ++ (toFelts f.returndata ++ (toFelts f.code ++ ((if f.isStatic then 1 else 0) ::
    (serWord f.value ++ (f.child :: f.childLen :: f.codeOwner :: (serWord f.caller ++ toFelts m))))))

/-- `frame_in`, up to `set_memory`: the frame it builds (`ctx::new`, then the
setters) and the memory bytes. -/
def frameIn (d : Felts) : Option (Frame × Bytes × Felts) := do
  let (calldata, d) ← takeBytes d
  let (returndata, d) ← takeBytes d
  let (code, d) ← takeBytes d
  let (st, d) ← deFelt d
  let (value, d) ← takeWord d
  let (child, d) ← deFelt d
  let (childLen, d) ← takeU32 d
  let (codeOwner, d) ← deFelt d
  let (caller, d) ← takeWord d
  let (m, d) ← takeBytes d
  let f0 := ctxNew calldata code (st != 0)
  pure ({ f0 with returndata, value, child, childLen, codeOwner, caller }, m, d)

theorem frameIn_out (f : Frame) (hf : FrameInv f) (m : Bytes) (hm : m.Canon) (rest : Felts) :
    frameIn (frameOut f m ++ rest) = some (f, m, rest) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  simp only [frameOut, frameIn, List.append_assoc, List.cons_append, takeBytes_to _ h1, takeBytes_to _ h2,
    takeBytes_to _ h3, deFelt_ser, takeWord_ser _ h4, takeWord_ser _ h6, takeU32_of _ h5, takeBytes_to _ hm,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true, ctxNew]
  cases f
  rename_i isStatic _ _ _ _ _
  cases isStatic <;> rfl

/-- `frame_back`, given the frame and `memory_bytes`. -/
def frameBack (f : Frame) (m : Bytes) : Felts :=
  toFelts f.returndata ++ (f.child :: f.childLen :: (serWord f.caller ++ toFelts m))

/-- The decoding half of `frame_restore`. -/
def takeBack (d : Felts) : Option ((Bytes × Nat × Nat × Nat × Bytes) × Felts) := do
  let (returndata, d) ← takeBytes d
  let (child, d) ← deFelt d
  let (childLen, d) ← takeU32 d
  let (caller, d) ← takeWord d
  let (m, d) ← takeBytes d
  pure ((returndata, child, childLen, caller, m), d)

theorem takeBack_out (f : Frame) (hf : FrameInv f) (m : Bytes) (hm : m.Canon) (rest : Felts) :
    takeBack (frameBack f m ++ rest) = some ((f.returndata, f.child, f.childLen, f.caller, m), rest) := by
  obtain ⟨_, h2, _, _, h5, h6⟩ := hf
  simp only [frameBack, takeBack, List.append_assoc, List.cons_append, takeBytes_to _ h2, deFelt_ser,
    takeWord_ser _ h6, takeU32_of _ h5, takeBytes_to _ hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## The runtime frame, halts, and the outlined program -/

/-- rt::ctx::Halt, and a Cairo panic (with its data) raised inside the frame. -/
inductive Halt where
  | ret (b : Bytes)
  | revert (b : Bytes)
  | stop
  | invalid
  | panic (p : Felts)

/-- rt::ctx::Ctx: memory (chunks and msize), the keccak cache (in the runtime
it shares the memory dictionary at keys from 2^32 on, which no chunk key
reaches), the frame record, and the world the frame runs on. -/
structure Ctx (W : Type) where
  mem : Nat → Nat
  size : Nat
  kc : Nat → Option Nat
  f : Frame
  w : W

section model
variable {E W : Type}

def memBytes (c : Ctx W) : Bytes := memB c.mem c.size

/-- The runtime's invariant on a frame. -/
def CtxInv (c : Ctx W) : Prop := MemInv c.mem c.size ∧ FrameInv c.f

/-- Equal but for the keccak cache. -/
def Same (a b : Ctx W) : Prop := a.mem = b.mem ∧ a.size = b.size ∧ a.f = b.f ∧ a.w = b.w

/-- What a frame's execution preserves: the invariant, msize only grows, and
calldata, code, the static flag, value and code owner never change. -/
def Grows (a b : Ctx W) : Prop :=
  CtxInv b ∧ a.size ≤ b.size ∧ a.f.calldata = b.f.calldata ∧ a.f.code = b.f.code ∧
    a.f.isStatic = b.f.isStatic ∧ a.f.value = b.f.value ∧ a.f.codeOwner = b.f.codeOwner

/-- `return` carries a canonical byte string. -/
def QH (h : Halt) : Prop := ∀ b, h = .ret b → b.Canon

theorem same_refl (a : Ctx W) : Same a a := ⟨rfl, rfl, rfl, rfl⟩
theorem same_symm {a b : Ctx W} (h : Same a b) : Same b a := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem same_trans {a b c : Ctx W} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
theorem same_kc (a : Ctx W) (k : Nat → Option Nat) : Same a { a with kc := k } := ⟨rfl, rfl, rfl, rfl⟩
theorem same_eq {a b : Ctx W} (h : Same a b) : b = { a with kc := b.kc } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases a; cases b; simp_all

theorem inv_same {a b : Ctx W} (h : Same a b) (ha : CtxInv a) : CtxInv b := by
  obtain ⟨h1, h2, h3, _⟩ := h
  unfold CtxInv at *; rw [← h1, ← h2, ← h3]; exact ha

theorem grows_same {a b a' b' : Ctx W} (h : Grows a b) (ha : Same a a') (hb : Same b b') : Grows a' b' := by
  obtain ⟨i, s, c1, c2, c3, c4, c5⟩ := h
  obtain ⟨_, ha2, ha3, _⟩ := ha
  refine ⟨inv_same hb i, ?_⟩
  obtain ⟨_, hb2, hb3, _⟩ := hb
  rw [← ha2, ← hb2, ← ha3, ← hb3]
  exact ⟨s, c1, c2, c3, c4, c5⟩

theorem grows_refl (a : Ctx W) (h : CtxInv a) : Grows a a := ⟨h, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
theorem grows_trans (a b c : Ctx W) (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩
theorem grows_inv (a b : Ctx W) (h : Grows a b) (_ : CtxInv a) : CtxInv b := h.1

/-- The parameters of the outlined program. -/
structure Model (E W : Type) where
  /-- The builtins (runtime library), in execution context `E`. -/
  B : E → Oracle (Ctx W) Halt
  /-- The runtime object's functions (every class has all of them). -/
  fs : Name → Option FunDef
  /-- In class c, function f is a stub for outlined function `id` of outline class `k`. -/
  stub : Nat → Name → Option (Nat × Nat)
  /-- Outline class k's outlined functions, by id (`outlined(ref ctx, id, args)`). -/
  ids : Nat → Nat → Option FunDef
  /-- The class hash embedded for outline class k (`outline_class(k)`). -/
  hashOf : Nat → Nat
  /-- Which outline class a declared class hash is (none: not an outline class). -/
  outIdx : Nat → Option Nat
  /-- `selector!("__hd_outline")`. -/
  selO : Nat
  /-- `entry::revert_data`. -/
  revertData : Bytes → Felts
  /-- The felt 'hd_invalid'. -/
  invF : Nat

variable (M : Model E W)

/-- The panic data of a failing halt (what `finish_call` and `leave` panic with). -/
def failData : Halt → Option Felts
  | .revert b => some (M.revertData b)
  | .invalid => some [M.invF]
  | .panic p => some p
  | _ => none

/-- `leave`: how the outlined function ended, and the frame, as the entry
point's result (a returned Span<felt252>, serialized), or its panic. -/
def leaveOut : Res (Ctx W) Halt → Out W
  | .val s ws => .ok (serSpan (0 :: ws.length :: (ws.flatMap serWord ++ frameBack s.f (memBytes s)))) s.w
  | .halt s (.ret b) => .ok (serSpan (1 :: 0 :: (frameBack s.f (memBytes s) ++ toFelts b))) s.w
  | .halt s .stop => .ok (serSpan (2 :: 0 :: frameBack s.f (memBytes s))) s.w
  | .halt _ (.revert b) => .panic (M.revertData b)
  | .halt _ .invalid => .panic [M.invF]
  | .halt _ (.panic p) => .panic p

/-- `enter`, after the entry point's Span<felt252> deserialization (which
rejects trailing input): function id, arguments, frame and memory bytes. -/
def decEnter (a : Felts) : Option (Nat × List Word × Frame × Bytes) :=
  match deSpan a with
  | some (data, []) => do
    let (id, d) ← deFelt data
    let (n, d) ← takeU32 d
    let (args, d) ← takeWords n d
    let (fr, m, _) ← frameIn d
    pure (id, args, fr, m)
  | _ => none

/-- The context `frame_in` builds: a fresh memory (so an empty keccak cache)
with the bytes written back, on the world of the library call. -/
def ctxIn (fr : Frame) (m : Bytes) (w : W) : Ctx W :=
  let ms := setMemory (fun _ => 0) 0 m
  ⟨ms.1, ms.2, fun _ => none, fr, w⟩

/-- The decoding half of `call` after the library call: status, results, frame back. -/
def decRet (r : Felts) : Option (Nat × List Word × (Bytes × Nat × Nat × Nat × Bytes) × Felts) := do
  let (status, d) ← deFelt r
  let (n, d) ← takeU32 d
  let (res, d) ← takeWords n d
  let (back, d) ← takeBack d
  pure (status, res, back, d)

/-- `frame_restore` (on the world the library call returned). -/
def restore (c : Ctx W) (w : W) : Bytes × Nat × Nat × Nat × Bytes → Ctx W
  | (rd, ch, cl, ca, m) =>
    let ms := setMemory c.mem c.size m
    { c with mem := ms.1, size := ms.2, f := { c.f with returndata := rd, child := ch, childLen := cl, caller := ca }, w := w }

/-- What `call` makes of the library call's outcome. A panic is re-raised
with the same data; a decoding failure (`unwrap`) is a panic. -/
def StubRes (st : Ctx W) : Out W → Res (Ctx W) Halt → Prop
  | .panic p, r => r = .halt st (.panic p)
  | .ok rr w', r =>
    match decRet (unspan rr) with
    | none => ∃ p, r = .halt st (.panic p)
    | some (status, res, back, d) =>
      if status = 1 then
        (match takeBytes d with
         | none => ∃ p, r = .halt st (.panic p)
         | some (b, _) => r = .halt (restore st w' back) (.ret b))
      else if status = 2 then r = .halt (restore st w' back) .stop
      else r = .val (restore st w' back) res

/-- Outline class k's `__hd_outline` entry point, its functions meaning `P`. -/
def Entry (P : Oracle (Ctx W) Halt) (k : Nat) (a : Felts) (w : W) (o : Out W) : Prop :=
  match decEnter a with
  | none => ∃ p, o = .panic p
  | some (id, args, fr, m) =>
    match M.ids k id with
    | none => ∃ p, o = .panic p
    | some fd => ∃ r, CallY P fd args (ctxIn fr m w) r ∧ o = leaveOut M r

/-- The declared outline classes, their functions meaning `P e k` in context e. -/
def clsO (P : E → Nat → Oracle (Ctx W) Halt) : Classes E W :=
  fun h => (M.outIdx h).map fun k e sel a w o => sel = M.selO ∧ Entry M (P e k) k a w o

/-- What `call(ref c, class, id, args)` sends. -/
def stubArgs (id : Nat) (vs : List Word) (st : Ctx W) : Felts :=
  serSpan (id :: vs.length :: (vs.flatMap serWord ++ frameOut st.f (memBytes st)))

/-- **The outlined program**, in class c, up to call depth n: builtins, the
functions the class runs itself, and stubs, each a library call to its
outline class (whose functions run at depth n, as a call's body does). -/
def ProgO : Nat → E → Nat → Oracle (Ctx W) Halt
  | 0, e, _ => fun f vs st r => M.fs f = none ∧ M.B e f vs st r
  | n + 1, e, c => fun f vs st r =>
    (M.fs f = none ∧ M.B e f vs st r) ∨
    (∃ fd, M.fs f = some fd ∧ M.stub c f = none ∧ CallY (ProgO n e c) fd vs st r) ∨
    (∃ k id, M.stub c f = some (k, id) ∧ ∃ o,
      LibCall (clsO M (ProgO n)) e (M.hashOf k) M.selO (stubArgs id vs st) st.w o ∧ StubRes st o r)

/-! ### The round trips -/

theorem decEnter_enc (id : Nat) (vs : List Word) (hv : WsB vs) (hl : vs.length < 2 ^ 32) (st : Ctx W)
    (hst : CtxInv st) : decEnter (stubArgs id vs st) = some (id, vs, st.f, memBytes st) := by
  have hd : deSpan (stubArgs id vs st) = some (id :: vs.length :: (vs.flatMap serWord ++ frameOut st.f (memBytes st)), []) := by
    have := deSpan_ser (id :: vs.length :: (vs.flatMap serWord ++ frameOut st.f (memBytes st))) []
    rwa [List.append_nil] at this
  unfold decEnter
  rw [hd]
  have hf := frameIn_out st.f hst.2 (memBytes st) (memB_canon hst.1) []
  rw [List.append_nil] at hf
  simp only [deFelt_ser, takeU32_of _ hl, Option.bind_eq_bind, Option.bind_some, takeWords_ser vs _ hv, hf,
    Option.pure_def]

theorem decRet_val (s : Ctx W) (hs : CtxInv s) (ws : List Word) (hv : WsB ws) (hl : ws.length < 2 ^ 32) :
    decRet (0 :: ws.length :: (ws.flatMap serWord ++ frameBack s.f (memBytes s))) =
      some (0, ws, (s.f.returndata, s.f.child, s.f.childLen, s.f.caller, memBytes s), []) := by
  have hb := takeBack_out s.f hs.2 (memBytes s) (memB_canon hs.1) []
  rw [List.append_nil] at hb
  simp only [decRet, deFelt_ser, takeU32_of _ hl, Option.bind_eq_bind, Option.bind_some, takeWords_ser ws _ hv, hb,
    Option.pure_def]

theorem decRet_halt (s : Ctx W) (hs : CtxInv s) (status : Nat) (rest : Felts) :
    decRet (status :: 0 :: (frameBack s.f (memBytes s) ++ rest)) =
      some (status, [], (s.f.returndata, s.f.child, s.f.childLen, s.f.caller, memBytes s), rest) := by
  have hb := takeBack_out s.f hs.2 (memBytes s) (memB_canon hs.1) rest
  simp only [decRet, deFelt_ser, takeU32_of 0 (by decide), Option.bind_eq_bind, Option.bind_some, takeWords, hb,
    Option.pure_def]

theorem decRet_bnd {d : Felts} {status : Nat} {res : List Word} {back : Bytes × Nat × Nat × Nat × Bytes} {d' : Felts}
    (h : decRet d = some (status, res, back, d')) : WsB res := by
  unfold decRet at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  match h1 : deFelt d, h with
  | some (s, d1), h =>
    simp only [Option.bind_some] at h
    match h2 : takeU32 d1, h with
    | some (n, d2), h =>
      simp only [Option.bind_some] at h
      match h3 : takeWords n d2, h with
      | some (r, d3), h =>
        simp only [Option.bind_some] at h
        match h4 : takeBack d3, h with
        | some (b, d4), h =>
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          exact takeWords_bnd n h3

/-- `frame_in` rebuilds the caller's context but for the keccak cache, which
starts empty. -/
theorem ctxIn_eq (st : Ctx W) (hst : CtxInv st) :
    ctxIn st.f (memBytes st) st.w = { st with kc := fun _ => none } := by
  have := memB_copy hst.1 (fun _ => 0) 0 (fun _ => (by decide : (0 : Nat) < 2 ^ 128)) (fun a _ => by simp [MemoryProof.byteOf])
    (Nat.zero_le _) rfl
  unfold ctxIn memBytes
  rw [this]

/-- `frame_back` then `frame_restore` give the caller the callee's frame and
memory, keeping its own keccak cache. -/
theorem restore_eq (st s : Ctx W) (hst : CtxInv st) (hg : Grows st s) :
    restore st s.w (s.f.returndata, s.f.child, s.f.childLen, s.f.caller, memBytes s) = { s with kc := st.kc } := by
  obtain ⟨hs, hle, c1, c2, c3, c4, c5⟩ := hg
  have hm := memB_copy hs.1 st.mem st.size hst.1.1 hst.1.2.1 hle hst.1.2.2.1
  unfold restore memBytes
  simp only [hm]
  obtain ⟨m1, s1, k1, f1, w1⟩ := st
  obtain ⟨m2, s2, k2, f2, w2⟩ := s
  simp only at c1 c2 c3 c4 c5 ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := f1
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := f2
  simp only at c1 c2 c3 c4 c5
  subst c1 c2 c3 c4 c5
  rfl

/-- `leave` re-raises a failing halt's data; successful ends come back. -/
theorem leave_fail {s : Ctx W} {h : Halt} {p : Felts} (hf : failData M h = some p) :
    leaveOut M (.halt s h) = .panic p := by
  cases h <;> simp_all [failData, leaveOut]

theorem leave_panic {r : Res (Ctx W) Halt} {p : Felts} (h : leaveOut M r = .panic p) :
    ∃ s hh, r = .halt s hh ∧ failData M hh = some p := by
  cases r with
  | val => simp [leaveOut] at h
  | halt s hh => cases hh <;> simp [leaveOut] at h <;> exact ⟨s, _, rfl, by subst h; rfl⟩

end model

/-! ## The keccak cache is not carried

`keccak256` looks its input up in the frame's cache, keyed by a hash of the
input bytes (KeccakProof.cacheStep); an outline class starts with an empty
cache and the caller keeps its own. A sound cache (every entry is the digest
of an input with that key) answers with the digest (KeccakProof.cache_eq),
so states that differ only in sound caches behave the same. -/

/-- The keccak256 model: a content key `Hk` and digest `Kk` of the input,
which `inp` reads from memory; `grow` is the new msize. -/
structure Kec (α : Type) where
  Hk : α → Nat
  Kk : α → Nat
  inp : (Nat → Nat) → Nat → Nat → α
  grow : Nat → Nat → Nat → Nat

section kec
variable {E W α : Type} (K : Kec α)

/-- `memory::expand(m, off, len)` does not overflow its u32 arithmetic
(`off + len`, then `end + 31` when memory grows). -/
def expandOk (size off len : Nat) : Prop :=
  len = 0 ∨ (off + len < 2 ^ 32 ∧ (off + len ≤ size ∨ off + len + 31 < 2 ^ 32))

instance (size off len : Nat) : Decidable (expandOk size off len) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `keccak256(off, len)` on a frame, as the runtime computes it. The word
returned is read as the u256 the cache stores (`cache_get`: two u128
halves), so it is below 2^256 whatever the cache holds. -/
def keccakRes (st : Ctx W) (off len : Nat) : Res (Ctx W) Halt :=
  let x := K.inp st.mem off len
  let p := KeccakProof.cacheStep st.kc (K.Hk x) (K.Kk x)
  .val { st with size := K.grow st.size off len, kc := p.2 } [p.1 % 2 ^ 256]

def Res.setKc : Res (Ctx W) Halt → (Nat → Option Nat) → Res (Ctx W) Halt
  | .val s vs, k => .val { s with kc := k } vs
  | .halt s h, k => .halt { s with kc := k } h

/-- **The state relation**: equal but for the keccak caches, both sound, and
the runtime invariant. -/
def Rk (a b : Ctx W) : Prop :=
  CtxInv a ∧ Same a b ∧ KeccakProof.Sound K.Hk K.Kk a.kc ∧ KeccakProof.Sound K.Hk K.Kk b.kc

/-- Related halts: the same halt from related states, or two failing halts
whose panic data agree up to felts appended after (which every receiver of
panic data ignores: LibCall.lean `Ext`). -/
def HRk (M : Model E W) (s : Ctx W) (h : Halt) (s' : Ctx W) (h' : Halt) : Prop :=
  (Rk K s s' ∧ h = h') ∨ ∃ p x, failData M h = some p ∧ failData M h' = some (p ++ x)

/-- The same, read from the other side. -/
def HRk' (M : Model E W) (s' : Ctx W) (h' : Halt) (s : Ctx W) (h : Halt) : Prop := HRk K M s h s' h'

theorem rk_symm {a b : Ctx W} (h : Rk K a b) : Rk K b a :=
  ⟨inv_same h.2.1 h.1, same_symm h.2.1, h.2.2.2, h.2.2.1⟩

theorem rk_refl (a : Ctx W) (h : CtxInv a) (hk : KeccakProof.Sound K.Hk K.Kk a.kc) : Rk K a a :=
  ⟨h, same_refl a, hk, hk⟩

/-- **Builtins do not see the cache.** If every builtin but `keccak256`
neither reads nor writes the cache, and `keccak256` is `cacheStep` on a
content key (injective `Hk`), the builtins are blind to sound caches. -/
theorem builtin_sim (M : Model E W) (e : E) (hHk : Function.Injective K.Hk)
    (hBM : Mono CtxInv Grows QH (M.B e))
    (hBlind : ∀ f vs st r, M.B e f vs st r →
      ((resSt r).kc = st.kc ∧ ∀ k, M.B e f vs { st with kc := k } (Res.setKc r k)) ∨
      (∃ off len, f = "keccak256" ∧ vs = [off, len] ∧ off < 2 ^ 31 ∧ len < 2 ^ 31 ∧ expandOk st.size off len ∧
        r = keccakRes K st off len))
    (hKec : ∀ st off len, off < 2 ^ 31 → len < 2 ^ 31 → expandOk st.size off len →
      M.B e "keccak256" [off, len] st (keccakRes K st off len)) :
    SimO (Rk K) (fun s h s' h' => Rk K s s' ∧ h = h') (M.B e) (M.B e) := by
  intro f vs st st' r hr hb
  have hinv := (hBM f vs st r hr.1 hb).1.1
  rcases hBlind f vs st r hb with ⟨hk, hall⟩ | ⟨off, len, rfl, rfl, ho, hl, hx, rfl⟩
  · refine ⟨Res.setKc r st'.kc, ?_, ?_⟩
    · rw [same_eq hr.2.1]; exact hall _
    · cases r with
      | val s vs =>
        simp only [resSt] at hk hinv
        refine ⟨⟨hinv, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
        rw [hk]; exact hr.2.2.1
      | halt s h =>
        simp only [resSt] at hk hinv
        refine ⟨⟨hinv, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
        rw [hk]; exact hr.2.2.1
  · refine ⟨keccakRes K st' off len, hKec st' off len ho hl (hr.2.1.2.1 ▸ hx), ?_⟩
    obtain ⟨m1, s1, w1⟩ := hr.2.1.1, hr.2.1.2.1, hr.2.1.2.2
    have e1 := KeccakProof.cache_eq K.Hk K.Kk hHk st.kc hr.2.2.1 (K.inp st.mem off len)
    have e2 := KeccakProof.cache_eq K.Hk K.Kk hHk st'.kc hr.2.2.2 (K.inp st'.mem off len)
    simp only [keccakRes, resSt] at hinv ⊢
    rw [← m1] at e2 ⊢
    rw [← s1]
    refine ⟨⟨hinv, ⟨rfl, rfl, w1.1, w1.2⟩, e1.2, e2.2⟩, ?_⟩
    rw [e1.1, e2.1]

theorem rr_weak {St H : Type} {R : St → St → Prop} {H1 H2 : St → H → St → H → Prop}
    (hw : ∀ s h s' h', H1 s h s' h' → H2 s h s' h') {r r' : Res St H} (h : RR R H1 r r') : RR R H2 r r' := by
  cases r <;> cases r' <;> simp only [RR] at h ⊢
  · exact h
  · exact hw _ _ _ _ h

end kec

/-! ## Outlining preserves behaviour -/

section main
variable {E W α : Type} (K : Kec α) (M : Model E W)

/-- The hypotheses of the outlining theorems. -/
structure Hyps (e : E) : Prop where
  /-- Content keys do not collide (as in Keccak.lean). -/
  hHk : Function.Injective K.Hk
  /-- Builtins keep the runtime invariant, never shrink msize or change the
  fixed frame fields, and `return` canonical bytes (runtime library). -/
  hBM : Mono CtxInv Grows QH (M.B e)
  /-- Builtins return 256-bit words. -/
  hBB : OracleB (M.B e)
  /-- Only `keccak256` touches the cache, as `cacheStep`. -/
  hBlind : ∀ f vs st r, M.B e f vs st r →
      ((resSt r).kc = st.kc ∧ ∀ k, M.B e f vs { st with kc := k } (Res.setKc r k)) ∨
      (∃ off len, f = "keccak256" ∧ vs = [off, len] ∧ off < 2 ^ 31 ∧ len < 2 ^ 31 ∧ expandOk st.size off len ∧
        r = keccakRes K st off len)
  /-- `keccak256` on offsets `off32` accepts (below 2^31) and whose `expand`
  does not overflow is `cacheStep`. -/
  hKec : ∀ st off len, off < 2 ^ 31 → len < 2 ^ 31 → expandOk st.size off len →
    M.B e "keccak256" [off, len] st (keccakRes K st off len)
  /-- The program's literals are words, its functions return fewer than 2^32 results. -/
  hfs : ∀ f fd, M.fs f = some fd → FunOK fd
  /-- A stub stands for a function of the program, outlined under its id. -/
  hid : ∀ c f k id, M.stub c f = some (k, id) → ∃ fd, M.fs f = some fd ∧ M.ids k id = some fd
  /-- The embedded hash of outline class k names it (A-SPLIT-HASH). -/
  hout : ∀ c f k id, M.stub c f = some (k, id) → M.outIdx (M.hashOf k) = some k

variable {K M} {e : E} (H : Hyps K M e)
include H

theorem progY_mono : ∀ n, Mono CtxInv Grows QH (ProgY (M.B e) M.fs n) :=
  prog_mono CtxInv Grows QH grows_refl grows_trans grows_inv M.fs H.hBM

theorem progY_bnd : ∀ n, OracleB (ProgY (M.B e) M.fs n) := prog_bnd M.fs H.hBB H.hfs

theorem progO_bnd : ∀ n c, OracleB (ProgO M n e c)
  | 0, _ => fun f vs st r hv h => H.hBB f vs st r hv h.2
  | n + 1, c => fun f vs st r hv h => by
    rcases h with ⟨_, hb⟩ | ⟨fd, hf, _, hc⟩ | ⟨k, id, _, o, _, hs⟩
    · exact H.hBB f vs st r hv hb
    · exact (call_bnd (progO_bnd n c) (H.hfs f fd hf) hc hv).2
    · cases o with
      | panic p => simp only [StubRes] at hs; subst hs; trivial
      | ok rr w' =>
        simp only [StubRes] at hs
        split at hs
        · obtain ⟨p, rfl⟩ := hs; trivial
        · rename_i status res back d hd
          split at hs
          · split at hs
            · obtain ⟨p, rfl⟩ := hs; trivial
            · subst hs; trivial
          · split at hs
            · subst hs; trivial
            · subst hs; exact decRet_bnd hd

theorem class_eq (n : Nat) {c : Nat} {f : Name} {k id : Nat} (hs : M.stub c f = some (k, id)) :
    clsO M (ProgO M n) (M.hashOf k) = some (fun e sel a w o => sel = M.selO ∧ Entry M (ProgO M n e k) k a w o) := by
  simp [clsO, H.hout c f k id hs]

/-- **Outlining, forward**: every behaviour of the unsplit program (calls
with 256-bit arguments) is one of the outlined program's, in any class,
from a state that differs only in a sound keccak cache. -/
theorem outline_fwd : ∀ n c, SimO (Rk K) (HRk K M) (Bnd (ProgY (M.B e) M.fs n)) (ProgO M n e c)
  | 0, _ => fun f vs st st' r hr ⟨_, _, hf, hb⟩ => by
    obtain ⟨r', h1, h2⟩ := builtin_sim K M e H.hHk H.hBM H.hBlind H.hKec f vs st st' r hr hb
    exact ⟨r', ⟨hf, h1⟩, rr_weak (fun _ _ _ _ h => Or.inl h) h2⟩
  | n + 1, c => fun f vs st st' r hr ⟨hv, hl, h⟩ => by
    rcases h with ⟨hf, hb⟩ | ⟨fd, hf, hc⟩
    · obtain ⟨r', h1, h2⟩ := builtin_sim K M e H.hHk H.hBM H.hBlind H.hKec f vs st st' r hr hb
      exact ⟨r', Or.inl ⟨hf, h1⟩, rr_weak (fun _ _ _ _ h => Or.inl h) h2⟩
    have hfd := H.hfs f fd hf
    obtain ⟨hcb, hrb⟩ := call_bnd (progY_bnd H n) hfd hc hv
    cases hs : M.stub c f with
    | none =>
      obtain ⟨r', h1, h2⟩ := call_sim (outline_fwd n c) hcb st' hr
      exact ⟨r', Or.inr (Or.inl ⟨fd, hf, hs, h1⟩), h2⟩
    | some ki =>
      obtain ⟨k, id⟩ := ki
      obtain ⟨fd', hf', hid⟩ := H.hid c f k id hs
      rw [hf] at hf'; cases hf'
      have hst' : CtxInv st' := inv_same hr.2.1 hr.1
      -- the callee's context: the caller's, with an empty cache
      have hsc := ctxIn_eq st' hst'
      have hrc : Rk K st { st' with kc := fun _ => none } :=
        ⟨hr.1, same_trans hr.2.1 (same_kc _ _), hr.2.2.1, KeccakProof.cache_empty _ _⟩
      obtain ⟨r', hc', hrr⟩ := call_sim (outline_fwd n k) hcb _ hrc
      have hmono := call_le CtxInv Grows QH grows_refl grows_trans grows_inv (progY_mono H n) hc hr.1
      have hent : ∀ o, o = leaveOut M r' →
          (fun e sel a w o => sel = M.selO ∧ Entry M (ProgO M n e k) k a w o) e M.selO (stubArgs id vs st') st'.w o := by
        intro o ho
        refine ⟨rfl, ?_⟩
        unfold Entry
        rw [decEnter_enc id vs hv hl st' hst']
        simp only [hid]
        rw [hsc]
        exact ⟨r', hc', ho⟩
      have hcls := class_eq H n hs
      cases r with
      | val s1 ws =>
        obtain ⟨s1', rfl, hs1⟩ := rr_val hrr
        have hg : Grows st' s1' := grows_same hmono.1 hr.2.1 hs1.2.1
        have hs1' : CtxInv s1' := hg.1
        have hwl : ws.length < 2 ^ 32 := by rw [callY_len hc]; exact hfd.2
        refine ⟨.val (restore st' s1'.w (s1'.f.returndata, s1'.f.child, s1'.f.childLen, s1'.f.caller, memBytes s1')) ws,
          Or.inr (Or.inr ⟨k, id, hs, _, .ok hcls (hent _ rfl), ?_⟩), ?_⟩
        · simp only [StubRes, unspan_ser, decRet_val s1' hs1' ws hrb hwl]
          simp
        · rw [restore_eq st' s1' hst' hg]
          exact ⟨⟨hs1.1, same_trans hs1.2.1 (same_kc _ _), hs1.2.2.1, hr.2.2.2⟩, rfl⟩
      | halt s1 h1 =>
        obtain ⟨s1', h1', rfl, hh⟩ := rr_halt hrr
        cases hfd' : failData M h1' with
        | some p =>
          refine ⟨.halt st' (.panic (p ++ [])), Or.inr (Or.inr ⟨k, id, hs, _,
            .panic [] hcls (hent _ (leave_fail M hfd').symm), rfl⟩), Or.inr ?_⟩
          rcases hh with ⟨_, rfl⟩ | ⟨q, x, hq, hq'⟩
          · exact ⟨p, [], hfd', by simp [failData]⟩
          · rw [hfd'] at hq'; cases hq'
            exact ⟨q, x ++ [], hq, by simp [failData]⟩
        | none =>
          have hh' : Rk K s1 s1' ∧ h1 = h1' := by
            rcases hh with hh | ⟨q, x, _, hq'⟩
            · exact hh
            · rw [hfd'] at hq'; cases hq'
          obtain ⟨hs1, rfl⟩ := hh'
          have hg : Grows st' s1' := grows_same hmono.1 hr.2.1 hs1.2.1
          have hs1' : CtxInv s1' := hg.1
          have hrel : Rk K s1 (restore st' s1'.w (s1'.f.returndata, s1'.f.child, s1'.f.childLen, s1'.f.caller, memBytes s1')) := by
            rw [restore_eq st' s1' hst' hg]
            exact ⟨hs1.1, same_trans hs1.2.1 (same_kc _ _), hs1.2.2.1, hr.2.2.2⟩
          cases h1 with
          | ret b =>
            have hb : b.Canon := hmono.2 b rfl
            have ht := takeBytes_to b hb []
            rw [List.append_nil] at ht
            refine ⟨.halt (restore st' s1'.w (s1'.f.returndata, s1'.f.child, s1'.f.childLen, s1'.f.caller, memBytes s1')) (.ret b),
              Or.inr (Or.inr ⟨k, id, hs, _, .ok hcls (hent _ rfl), ?_⟩), Or.inl ⟨hrel, rfl⟩⟩
            simp only [StubRes, unspan_ser, decRet_halt s1' hs1' 1, ↓reduceIte, ht]
          | stop =>
            have e := decRet_halt s1' hs1' 2 []
            rw [List.append_nil] at e
            refine ⟨.halt (restore st' s1'.w (s1'.f.returndata, s1'.f.child, s1'.f.childLen, s1'.f.caller, memBytes s1')) .stop,
              Or.inr (Or.inr ⟨k, id, hs, _, .ok hcls (hent _ rfl), ?_⟩), Or.inl ⟨hrel, rfl⟩⟩
            simp only [StubRes, unspan_ser, e]
            simp
          | revert b => simp [failData] at hfd'
          | invalid => simp [failData] at hfd'
          | panic p => simp [failData] at hfd'

/-- **Outlining, backward**: every behaviour of the outlined program, in any
class (calls with 256-bit arguments), is one of the unsplit program's. -/
theorem outline_bwd : ∀ n c, SimO (Rk K) (HRk' K M) (Bnd (ProgO M n e c)) (ProgY (M.B e) M.fs n)
  | 0, _ => fun f vs st st' r hr ⟨_, _, hf, hb⟩ => by
    obtain ⟨r', h1, h2⟩ := builtin_sim K M e H.hHk H.hBM H.hBlind H.hKec f vs st st' r hr hb
    exact ⟨r', ⟨hf, h1⟩, rr_weak (fun _ _ _ _ hh => Or.inl ⟨rk_symm K hh.1, hh.2.symm⟩) h2⟩
  | n + 1, c => fun f vs st st' r hr ⟨hv, hl, h⟩ => by
    rcases h with ⟨hf, hb⟩ | ⟨fd, hf, _, hc⟩ | ⟨k, id, hs, o, hlc, hsr⟩
    · obtain ⟨r', h1, h2⟩ := builtin_sim K M e H.hHk H.hBM H.hBlind H.hKec f vs st st' r hr hb
      exact ⟨r', Or.inl ⟨hf, h1⟩, rr_weak (fun _ _ _ _ hh => Or.inl ⟨rk_symm K hh.1, hh.2.symm⟩) h2⟩
    · obtain ⟨hcb, _⟩ := call_bnd (progO_bnd H n c) (H.hfs f fd hf) hc hv
      obtain ⟨r', h1, h2⟩ := call_sim (outline_bwd n c) hcb st' hr
      exact ⟨r', Or.inr ⟨fd, hf, h1⟩, h2⟩
    · obtain ⟨fd, hf, hid⟩ := H.hid c f k id hs
      have hfd := H.hfs f fd hf
      have hst : CtxInv st := hr.1
      have hst' : CtxInv st' := inv_same hr.2.1 hr.1
      have hsc := ctxIn_eq st hst
      have hrc : Rk K { st with kc := fun _ => none } st' :=
        ⟨inv_same (same_kc _ _) hst, same_trans (same_symm (same_kc _ _)) hr.2.1, KeccakProof.cache_empty _ _, hr.2.2.2⟩
      have hcls := class_eq H n hs
      -- what the outline class did
      have hentry : ∀ o, (fun e sel a w o => sel = M.selO ∧ Entry M (ProgO M n e k) k a w o) e M.selO
          (stubArgs id vs st) st.w o →
          ∃ r1, CallY (ProgO M n e k) fd vs { st with kc := fun _ => none } r1 ∧ o = leaveOut M r1 := by
        intro o ⟨_, he⟩
        unfold Entry at he
        rw [decEnter_enc id vs hv hl st hst] at he
        simp only [hid] at he
        rw [hsc] at he
        exact he
      -- the unsplit run of the same function
      have run : ∀ r1, CallY (ProgO M n e k) fd vs { st with kc := fun _ => none } r1 →
          ∃ r2, CallY (ProgY (M.B e) M.fs n) fd vs st' r2 ∧ RR (Rk K) (HRk' K M) r1 r2 ∧ ResB r1 ∧
            Grows st' (resSt r2) ∧ ResQ QH r2 := by
        intro r1 h1
        obtain ⟨hb1, hrb⟩ := call_bnd (progO_bnd H n k) hfd h1 hv
        obtain ⟨r2, h2, hrr⟩ := call_sim (outline_bwd n k) hb1 st' hrc
        have hm := call_le CtxInv Grows QH grows_refl grows_trans grows_inv (progY_mono H n) h2 hst'
        exact ⟨r2, h2, hrr, hrb, hm⟩
      cases hlc with
      | ok hc' he =>
        rw [hcls] at hc'; cases hc'
        obtain ⟨r1, h1, ho⟩ := hentry _ he
        obtain ⟨r2, h2, hrr, hrb, hg, hq⟩ := run r1 h1
        cases r1 with
        | val s1 ws =>
          obtain ⟨s2, rfl, hs12⟩ := rr_val hrr
          simp only [leaveOut, Out.ok.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          have hg1 : Grows st s1 := grows_same hg (same_symm hr.2.1) (same_symm hs12.2.1)
          have hwl : ws.length < 2 ^ 32 := by rw [callY_len h1]; exact hfd.2
          simp only [StubRes, unspan_ser, decRet_val s1 hs12.1 ws hrb hwl] at hsr
          simp at hsr
          subst hsr
          refine ⟨_, Or.inr ⟨fd, hf, h2⟩, ?_⟩
          rw [restore_eq st s1 hst hg1]
          exact ⟨⟨inv_same (same_kc _ _) hs12.1, same_trans (same_symm (same_kc _ _)) hs12.2.1, hr.2.2.1,
            hs12.2.2.2⟩, rfl⟩
        | halt s1 h1' =>
          obtain ⟨s2, h2', rfl, hh⟩ := rr_halt hrr
          have succ : ∀ hh1, h1' = hh1 → failData M hh1 = none → Rk K s2 s1 ∧ h2' = hh1 := by
            intro hh1 e1 e2
            subst e1
            rcases hh with hh | ⟨q, x, _, hq'⟩
            · exact hh
            · rw [e2] at hq'; cases hq'
          cases h1' with
          | ret b =>
            simp only [leaveOut, Out.ok.injEq] at ho
            obtain ⟨rfl, rfl⟩ := ho
            obtain ⟨hs21, rfl⟩ := succ _ rfl rfl
            have hg1 : Grows st s1 := grows_same hg (same_symm hr.2.1) hs21.2.1
            have hb : b.Canon := hq b rfl
            have ht := takeBytes_to b hb []
            rw [List.append_nil] at ht
            simp only [StubRes, unspan_ser, decRet_halt s1 (rk_symm K hs21).1 1, ↓reduceIte, ht] at hsr
            subst hsr
            refine ⟨_, Or.inr ⟨fd, hf, h2⟩, Or.inl ⟨?_, rfl⟩⟩
            rw [restore_eq st s1 hst hg1]
            exact ⟨hs21.1, same_trans hs21.2.1 (same_kc _ _), hs21.2.2.1, hr.2.2.1⟩
          | stop =>
            simp only [leaveOut, Out.ok.injEq] at ho
            obtain ⟨rfl, rfl⟩ := ho
            obtain ⟨hs21, rfl⟩ := succ _ rfl rfl
            have hg1 : Grows st s1 := grows_same hg (same_symm hr.2.1) hs21.2.1
            have e2 := decRet_halt s1 (rk_symm K hs21).1 2 []
            rw [List.append_nil] at e2
            simp only [StubRes, unspan_ser, e2] at hsr
            simp at hsr
            subst hsr
            refine ⟨_, Or.inr ⟨fd, hf, h2⟩, Or.inl ⟨?_, rfl⟩⟩
            rw [restore_eq st s1 hst hg1]
            exact ⟨hs21.1, same_trans hs21.2.1 (same_kc _ _), hs21.2.2.1, hr.2.2.1⟩
          | revert b => simp [leaveOut] at ho
          | invalid => simp [leaveOut] at ho
          | panic p => simp [leaveOut] at ho
      | panic extra hc' he =>
        rename_i p
        rw [hcls] at hc'; cases hc'
        obtain ⟨r1, h1, ho⟩ := hentry _ he
        obtain ⟨s1, h1', rfl, hfd1⟩ := leave_panic M ho.symm
        obtain ⟨r2, h2, hrr, -, -, -⟩ := run _ h1
        obtain ⟨s2, h2', rfl, hh⟩ := rr_halt hrr
        simp only [StubRes] at hsr
        subst hsr
        refine ⟨_, Or.inr ⟨fd, hf, h2⟩, Or.inr ?_⟩
        rcases hh with ⟨_, rfl⟩ | ⟨q, x, hq, hq'⟩
        · exact ⟨p, extra, hfd1, rfl⟩
        · rw [hfd1] at hq'; cases hq'
          exact ⟨q, x ++ extra, hq, by simp [failData]⟩

omit H in
theorem or_flip {o' o : OutY (Ctx W) Halt} (h : OR (Rk K) (HRk' K M) o' o) : OR (Rk K) (HRk K M) o o' := by
  cases o' <;> cases o <;> simp only [OR] at h ⊢
  all_goals first
    | exact ⟨h.1.symm, rk_symm K h.2⟩
    | exact h

/-- **Outlining preserves behaviour.** A statement of the program (256-bit
literals, fewer than 2^32 arguments per call), run from a frame that
satisfies the runtime invariant and has a sound keccak cache, has the same
outcomes under the unsplit program and under the outlined program in any
class c: the same kind of ending with the same variables, the same frame and
world but for the keccak cache, and the same halt, where a failing halt
(revert, invalid, panic) may come back as a panic with the same data
followed by felts the OS appends. -/
theorem outline_correct (n c : Nat) {y : Name → Word} {st : Ctx W} {s : Stmt} (hs : sOK s) (hy : EnvB y)
    (hst : CtxInv st) (hk : KeccakProof.Sound K.Hk K.Kk st.kc) :
    (∀ o, ExecY (ProgY (M.B e) M.fs n) y st s o →
      ∃ o', ExecY (ProgO M n e c) y st s o' ∧ OR (Rk K) (HRk K M) o o') ∧
    (∀ o', ExecY (ProgO M n e c) y st s o' →
      ∃ o, ExecY (ProgY (M.B e) M.fs n) y st s o ∧ OR (Rk K) (HRk K M) o o') := by
  constructor
  · intro o h
    exact exec_sim (outline_fwd H n c) (exec_bnd (progY_bnd H n) h hy hs).1 st (rk_refl K st hst hk)
  · intro o' h
    obtain ⟨o, e1, r1⟩ := exec_sim (outline_bwd H n c) (exec_bnd (progO_bnd H n c) h hy hs).1 st (rk_refl K st hst hk)
    exact ⟨o, e1, or_flip r1⟩

end main

end Hyperdrive.OutlineProof
