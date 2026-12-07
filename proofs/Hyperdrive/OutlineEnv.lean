import Hyperdrive.OutlineRt

/-!
# The runtime invariants of outlining, for every other builtin

OutlineRt.lean proves A-OUTLINE-RT's invariants for the 20 frame builtins
of rt/ctx.cairo. This file does the same for every other builtin the
lowering accepts (lower.rs `call`; every other name, `callcode` and
`verbatim` among them, is refused): the word builtins (rt/word.cairo),
storage, the environment queries, logs, immutables, `linkersymbol`, calls
(rt/call.cairo), creates (rt/create.cairo), `selfdestruct`, `datasize`,
`dataoffset`, `datacopy` and hyperdrive's slot hash builtins, so that
A-OUTLINE-RT is no longer an assumption (`outline_correct_env`).

## How the runtime is transcribed

Each builtin is its rt function written line by line as a program of the
frame monad `RtM` (`Ctx W → Except (frame, halt) (frame, value)`): reading
the frame record, `forget_caller`, `require_not_static`, `set_returndata`,
`set_child`, `set_caller`, `off32`, `memory::expand`, `memory::read`,
`copy_from_bytes`, `ctx::read`, `store_returndata`, `decode`,
`from_felts(_prefix)`, the keccak cache of `ctx::keccak256`, panics and
halts are transcribed exactly (the memory ones through Memory.lean and
OutlineRt.lean).

A run of lines that neither reads nor writes `ctx` (Starknet syscalls, and
runtime functions without a `ctx` parameter: rt::alias, rt::value,
read_slot / write_slot, Poseidon, the registry calls, a literal's
selector) is a world step `world (S name args)`: an arbitrary function `S`
of the world and the run's inputs, returning the world after it and either
felts or panic data. Nothing is assumed about `S`: every theorem here holds
for every `S`. The word builtins (rt/word.cairo) read neither frame nor
world and are transcribed as functions (WordProof where it has them). Results cross back into the frame through their Cairo types
(u256 below 2^256, u32 below 2^32, felt252 below the Stark prime), and a
`Bytes` value is never taken from a world step: the transcription goes
down to where it is built (`from_felts`, `from_felts_prefix`,
`bytes::empty`, `memory::read`), because the `Bytes` type does not carry
its invariant (chunks u128, zero past the length).

That a run without `ctx` cannot touch the frame is Cairo's ownership:
`Ctx` is passed by `ref` and there are no globals, so a function without a
`Ctx` parameter can neither read nor change it, and the keccak cache lives
in `ctx.mem`.

## What is proved

`full_good`: every builtin of `full` keeps rt's frame invariants (memory
chunked and zero from msize on, msize a multiple of 32 below 2^32 that
never shrinks, calldata, code, static flag, value and code owner fixed,
canonical returndata, a u32 child length, a u256 caller cache), returns
256-bit words, and behaves the same from frames that differ only in sound
keccak caches (`GoodR.sim`). Only `keccak256` and `create2` (which hashes
its init code with `ctx::keccak256`) use the cache.

`outline_correct_env`: `OutlineProof.outline_correct` with A-OUTLINE-RT
replaced by "each builtin is its transcription here" (`HypsEnv.hT`, for
some Starknet `S` and slot trace flag; `datacopy` and `datasize` are
relations, as lower.rs picks their runtime call from the syntax of an
argument) and "the lowering accepts no other builtin" (`HypsEnv.hNone`).

Checked by running: `hddiff runtime` suites `pure` (every word builtin of
`pureFns`) and `frame` (call's `decode` / `store_returndata`,
`create::prepare`, `env::log`'s event, `ctx::slot_hash`'s Poseidon input
and trace, with msize, memory, returndata and child after each) against
the Cairo runtime (crates/hd-cairo/tests/lean_diff.rs); `hddiff builtins`
against lower.rs for every Yul builtin name (crates/hd-lower/tests/lean_diff.rs
`builtins_match_lean`, for `hNone`).
-/

namespace Hyperdrive.OutlineEnvProof

open Hyperdrive Hyperdrive.LibCallProof Hyperdrive.OutlineProof Hyperdrive.MemoryProof Hyperdrive.OutlineRtProof

/-! ## The frame monad -/

/-- A runtime computation on a frame: the frame after it and a value, or the
frame and how it halted. -/
def RtM (W α : Type) := Ctx W → Except (Ctx W × Halt) (Ctx W × α)

section monad
variable {W α β : Type}

def RtM.pure' (a : α) : RtM W α := fun st => .ok (st, a)

def RtM.bind' (p : RtM W α) (f : α → RtM W β) : RtM W β := fun st =>
  match p st with
  | .error e => .error e
  | .ok (s, a) => f a s

instance : Monad (RtM W) where
  pure := RtM.pure'
  bind := RtM.bind'

theorem bind_apply (p : RtM W α) (f : α → RtM W β) (st : Ctx W) :
    (p >>= f) st = match p st with
      | .error e => .error e
      | .ok (s, a) => f a s := rfl

theorem pure_apply (a : α) (st : Ctx W) : (pure a : RtM W α) st = .ok (st, a) := rfl

/-- The frame a computation ends in. -/
def stOf : Except (Ctx W × Halt) (Ctx W × α) → Ctx W
  | .ok (s, _) => s
  | .error (s, _) => s

/-- The same outcome with another keccak cache. -/
def setKcE : Except (Ctx W × Halt) (Ctx W × α) → (Nat → Option Nat) → Except (Ctx W × Halt) (Ctx W × α)
  | .ok (s, a), k => .ok ({ s with kc := k }, a)
  | .error (s, h), k => .error ({ s with kc := k }, h)

/-- **Keeps the frame invariants**: from a frame satisfying `CtxInv`, the
frame it ends in has grown from it (`Grows`), and a halt carries a canonical
`return` string. -/
def Pres (p : RtM W α) : Prop :=
  ∀ st, CtxInv st → Grows st (stOf (p st)) ∧ ∀ s h, p st = .error (s, h) → QH h

/-- **Blind to the keccak cache**: neither reads nor writes it. -/
def Bl (p : RtM W α) : Prop :=
  ∀ st, (stOf (p st)).kc = st.kc ∧ ∀ k, p { st with kc := k } = setKcE (p st) k

theorem Pres.pure (a : α) : Pres (pure a : RtM W α) := fun st h =>
  ⟨grows_refl st h, fun _ _ e => nomatch e⟩

theorem Bl.pure (a : α) : Bl (pure a : RtM W α) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem Pres.bind {p : RtM W α} {f : α → RtM W β} (hp : Pres p) (hf : ∀ a, Pres (f a)) : Pres (p >>= f) := by
  intro st hi
  rw [bind_apply]
  have h1 := hp st hi
  revert h1
  cases p st with
  | error e =>
    obtain ⟨s, h⟩ := e
    intro h1
    exact ⟨h1.1, fun s' h' e => by cases e; exact h1.2 s h rfl⟩
  | ok x =>
    obtain ⟨s, a⟩ := x
    intro h1
    have h2 := hf a s h1.1.1
    exact ⟨grows_trans _ _ _ h1.1 h2.1, h2.2⟩

theorem Bl.bind {p : RtM W α} {f : α → RtM W β} (hp : Bl p) (hf : ∀ a, Bl (f a)) : Bl (p >>= f) := by
  intro st
  have h1 := hp st
  refine ⟨?_, fun k => ?_⟩
  · rw [bind_apply]
    revert h1
    cases p st with
    | error e => obtain ⟨s, h⟩ := e; intro h1; exact h1.1
    | ok x => obtain ⟨s, a⟩ := x; intro h1; exact (hf a s).1.trans h1.1
  · rw [bind_apply, bind_apply, h1.2 k]
    revert h1
    cases p st with
    | error e => obtain ⟨s, h⟩ := e; intro _; rfl
    | ok x =>
      obtain ⟨s, a⟩ := x
      intro h1
      simp only [stOf] at h1
      exact (hf a s).2 k

theorem Pres.ite {c : Prop} [Decidable c] {p q : RtM W α} (hp : Pres p) (hq : Pres q) :
    Pres (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem Bl.ite {c : Prop} [Decidable c] {p q : RtM W α} (hp : Bl p) (hq : Bl q) : Bl (if c then p else q) := by
  split
  · exact hp
  · exact hq

end monad

/-! ## Primitives -/

section prims
variable {W α : Type}

/-- Halt the frame. -/
def halt (h : Halt) : RtM W α := fun st => .error (st, h)

/-- A Cairo panic with data `p`. -/
def panic (p : Felts) : RtM W α := halt (.panic p)

/-- Read the frame record (`ctx.f`). -/
def frame : RtM W Frame := fun st => .ok (st, st.f)

/-- A run of lines without `ctx`: a step of the world, which returns felts
or panics. -/
def world (g : W → W × Except Felts (List Nat)) : RtM W (List Nat) := fun st =>
  match g st.w with
  | (w', .ok r) => .ok ({ st with w := w' }, r)
  | (w', .error p) => .error ({ st with w := w' }, .panic p)

/-- A syscall whose `SyscallResult` the code inspects: its `Err` is a value,
not a panic. -/
def worldR (g : W → W × Except Felts (List Nat)) : RtM W (Except Felts (List Nat)) := fun st =>
  match g st.w with
  | (w', r) => .ok ({ st with w := w' }, r)

/-- `ctx::set_returndata(b)`. -/
def setRd (b : Bytes) : RtM W Unit := fun st => .ok ({ st with f := { st.f with returndata := b } }, ())

/-- `ctx::set_child(name, len)`. -/
def setChild (n l : Nat) : RtM W Unit := fun st => .ok ({ st with f := { st.f with child := n, childLen := l } }, ())

/-- `ctx::set_caller(c)`. -/
def setCaller (c : Nat) : RtM W Unit := fun st => .ok ({ st with f := { st.f with caller := c } }, ())

/-- `ctx::forget_caller`: `if ctx.f.caller != NO_CALLER { set_caller(NO_CALLER) }`. -/
def forgetCaller : RtM W Unit := fun st =>
  if st.f.caller ≠ NO_CALLER then .ok ({ st with f := { st.f with caller := NO_CALLER } }, ()) else .ok (st, ())

/-- 'hd_static' -/
def HD_STATIC : Nat := 0x68645f737461746963

/-- `ctx::require_not_static`: panic with 'hd_static' in a static frame. -/
def requireNotStatic : RtM W Unit := fun st =>
  if st.f.isStatic then .error (st, .panic [HD_STATIC]) else .ok (st, ())

/-- `memory::off32(x)`: out of gas from 2^31 on. -/
def off32 (P : Panics) (x : Nat) : RtM W Nat := if x < 2 ^ 31 then pure x else panic P.oog

/-- `memory::expand(ref ctx.mem, o, l)`: msize grows, or its u32 arithmetic overflows. -/
def expandM (P : Panics) (o l : Nat) : RtM W Unit := fun st =>
  if expandOk st.size o l then .ok ({ st with size := expandSize st.size o l }, ()) else .error (st, .panic P.ovf)

/-- `memory::read(ref ctx.mem, o, l)`: its `expand`, then the bytes. -/
def readM (P : Panics) (o l : Nat) : RtM W Bytes := fun st =>
  if expandOk st.size o l then .ok ({ st with size := expandSize st.size o l }, ⟨l, Rt.read st.mem o l⟩)
  else .error (st, .panic P.ovf)

/-- `memory::chunks2` / `chunks4` at a chunk-aligned offset: `expand(off,
16 n)`, then chunks off / 16 .. off / 16 + n - 1. -/
def chunksM (P : Panics) (off n : Nat) : RtM W (List Nat) := fun st =>
  if expandOk st.size off (16 * n) then
    .ok ({ st with size := expandSize st.size off (16 * n) }, (List.range n).map fun j => mc st.mem (off / 16 + j))
  else .error (st, .panic P.ovf)

/-- A `Res` of OutlineRt.lean as a computation. -/
def ofRes : Res (Ctx W) Halt → Except (Ctx W × Halt) (Ctx W × Unit)
  | .val s _ => .ok (s, ())
  | .halt s h => .error (s, h)

/-- `memory::copy_from_bytes(ref ctx.mem, dst, @b, src_off, len)` (OutlineRt `copyX`). -/
def copyM (P : Panics) (dst : Nat) (b : Bytes) (srcOff len : Nat) : RtM W Unit := fun st =>
  ofRes (copyX P st (bc b) b.len dst srcOff len)

/-- `ctx::read(ref ctx, p, s)`: `len = off32(s)`; empty if 0; else
`memory::read(off32(p), len)`. -/
def ctxRead (P : Panics) (p s : Nat) : RtM W Bytes := do
  let len ← off32 P s
  if len = 0 then pure Bytes.empty else do
    let o ← off32 P p
    readM P o len

theorem Pres.halt (h : Halt) (hq : QH h) : Pres (halt h : RtM W α) := fun st hi =>
  ⟨grows_refl st hi, fun _ _ e => by cases e; exact hq⟩

theorem Bl.halt (h : Halt) : Bl (halt h : RtM W α) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem Pres.panic (p : Felts) : Pres (panic p : RtM W α) := Pres.halt _ (fun _ e => nomatch e)

theorem Bl.panic (p : Felts) : Bl (panic p : RtM W α) := Bl.halt _

theorem Pres.frame : Pres (frame : RtM W Frame) := fun st hi => ⟨grows_refl st hi, fun _ _ e => nomatch e⟩

theorem Bl.frame : Bl (frame : RtM W Frame) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem grows_w (st : Ctx W) (hi : CtxInv st) (w : W) : Grows st { st with w := w } :=
  grows_of hi rfl hi.1 (Nat.le_refl _)

theorem Pres.world (g : W → W × Except Felts (List Nat)) : Pres (world g) := by
  intro st hi
  unfold OutlineEnvProof.world
  split
  · exact ⟨grows_w st hi _, fun _ _ e => nomatch e⟩
  · exact ⟨grows_w st hi _, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩

theorem Bl.world (g : W → W × Except Felts (List Nat)) : Bl (world g) := by
  intro st
  unfold OutlineEnvProof.world
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.worldR (g : W → W × Except Felts (List Nat)) : Pres (worldR g) := by
  intro st hi
  unfold OutlineEnvProof.worldR
  exact ⟨grows_w st hi _, fun _ _ e => nomatch e⟩

theorem Bl.worldR (g : W → W × Except Felts (List Nat)) : Bl (worldR g) := fun _ => ⟨rfl, fun _ => rfl⟩

/-- The frame invariant with one field replaced. -/
theorem grows_f (st : Ctx W) (hi : CtxInv st) (f : Frame) (hf : FrameInv f) (h1 : f.calldata = st.f.calldata)
    (h2 : f.code = st.f.code) (h3 : f.isStatic = st.f.isStatic) (h4 : f.value = st.f.value)
    (h5 : f.codeOwner = st.f.codeOwner) : Grows st { st with f := f } :=
  ⟨⟨hi.1, hf⟩, Nat.le_refl _, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩

theorem Pres.setRd (b : Bytes) (hb : b.Canon) : Pres (setRd b : RtM W Unit) := by
  intro st hi
  obtain ⟨c1, _, c3, c4, c5, c6⟩ := hi.2
  exact ⟨grows_f st hi _ ⟨c1, hb, c3, c4, c5, c6⟩ rfl rfl rfl rfl rfl, fun _ _ e => nomatch e⟩

theorem Bl.setRd (b : Bytes) : Bl (setRd b : RtM W Unit) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem Pres.setChild (n l : Nat) (hl : l < 2 ^ 32) : Pres (setChild n l : RtM W Unit) := by
  intro st hi
  obtain ⟨c1, c2, c3, c4, _, c6⟩ := hi.2
  exact ⟨grows_f st hi _ ⟨c1, c2, c3, c4, hl, c6⟩ rfl rfl rfl rfl rfl, fun _ _ e => nomatch e⟩

theorem Bl.setChild (n l : Nat) : Bl (setChild n l : RtM W Unit) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem Pres.setCaller (c : Nat) (hc : c < 2 ^ 256) : Pres (setCaller c : RtM W Unit) := by
  intro st hi
  obtain ⟨c1, c2, c3, c4, c5, _⟩ := hi.2
  exact ⟨grows_f st hi _ ⟨c1, c2, c3, c4, c5, hc⟩ rfl rfl rfl rfl rfl, fun _ _ e => nomatch e⟩

theorem Bl.setCaller (c : Nat) : Bl (setCaller c : RtM W Unit) := fun _ => ⟨rfl, fun _ => rfl⟩

theorem Pres.forgetCaller : Pres (forgetCaller : RtM W Unit) := by
  intro st hi
  obtain ⟨c1, c2, c3, c4, c5, _⟩ := hi.2
  unfold OutlineEnvProof.forgetCaller
  split
  · exact ⟨grows_f st hi _ ⟨c1, c2, c3, c4, c5, (show NO_CALLER < 2 ^ 256 by unfold NO_CALLER; decide)⟩ rfl rfl rfl rfl rfl,
      fun _ _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => nomatch e⟩

theorem Bl.forgetCaller : Bl (forgetCaller : RtM W Unit) := by
  intro st
  unfold OutlineEnvProof.forgetCaller
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.requireNotStatic : Pres (requireNotStatic : RtM W Unit) := by
  intro st hi
  unfold OutlineEnvProof.requireNotStatic
  split
  · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => nomatch e⟩

theorem Bl.requireNotStatic : Bl (requireNotStatic : RtM W Unit) := by
  intro st
  unfold OutlineEnvProof.requireNotStatic
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.off32 (P : Panics) (x : Nat) : Pres (off32 P x : RtM W Nat) :=
  Pres.ite (Pres.pure _) (Pres.panic _)

theorem Bl.off32 (P : Panics) (x : Nat) : Bl (off32 P x : RtM W Nat) := Bl.ite (Bl.pure _) (Bl.panic _)

theorem Pres.expandM (P : Panics) (o l : Nat) : Pres (expandM P o l : RtM W Unit) := by
  intro st hi
  unfold OutlineEnvProof.expandM
  split
  · rename_i hx; exact ⟨expand_grows st hi o l hx, fun _ _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩

theorem Bl.expandM (P : Panics) (o l : Nat) : Bl (expandM P o l : RtM W Unit) := by
  intro st
  unfold OutlineEnvProof.expandM
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.readM (P : Panics) (o l : Nat) : Pres (readM P o l : RtM W Bytes) := by
  intro st hi
  unfold OutlineEnvProof.readM
  split
  · rename_i hx; exact ⟨expand_grows st hi o l hx, fun _ _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩

theorem Bl.readM (P : Panics) (o l : Nat) : Bl (readM P o l : RtM W Bytes) := by
  intro st
  unfold OutlineEnvProof.readM
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.chunksM (P : Panics) (o n : Nat) : Pres (chunksM P o n : RtM W (List Nat)) := by
  intro st hi
  unfold OutlineEnvProof.chunksM
  split
  · rename_i hx; exact ⟨expand_grows st hi o _ hx, fun _ _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩

theorem Bl.chunksM (P : Panics) (o n : Nat) : Bl (chunksM P o n : RtM W (List Nat)) := by
  intro st
  unfold OutlineEnvProof.chunksM
  split <;> exact ⟨rfl, fun k => by simp [*, setKcE]⟩

theorem Pres.copyM (P : Panics) (dst : Nat) (b : Bytes) (hb : b.Canon) (srcOff len : Nat) :
    Pres (copyM P dst b srcOff len : RtM W Unit) := by
  intro st hi
  have m := copyX_mono P st hi (bc b) (bc_chunked b) b.len dst srcOff len (fun d hd => canon_zero b hb _ hd)
  unfold OutlineEnvProof.copyM
  revert m
  cases copyX P st (bc b) b.len dst srcOff len with
  | val s vs => intro m; exact ⟨m.1, fun _ _ e => nomatch e⟩
  | halt s h => intro m; exact ⟨m.1, fun _ _ e => by cases e; exact m.2⟩

theorem Bl.copyM (P : Panics) (dst : Nat) (b : Bytes) (srcOff len : Nat) : Bl (copyM P dst b srcOff len : RtM W Unit) := by
  intro st
  have k1 := copyX_kc P st (bc b) b.len dst srcOff len
  unfold OutlineEnvProof.copyM
  refine ⟨?_, fun k => ?_⟩
  · revert k1
    cases copyX P st (bc b) b.len dst srcOff len <;> intro k1 <;> exact k1.1
  · rw [k1.2 k]
    cases copyX P st (bc b) b.len dst srcOff len <;> rfl

theorem Pres.ctxRead (P : Panics) (p s : Nat) : Pres (ctxRead P p s : RtM W Bytes) :=
  Pres.bind (Pres.off32 _ _) fun _ => Pres.ite (Pres.pure _) (Pres.bind (Pres.off32 _ _) fun _ => Pres.readM _ _ _)

theorem Bl.ctxRead (P : Panics) (p s : Nat) : Bl (ctxRead P p s : RtM W Bytes) :=
  Bl.bind (Bl.off32 _ _) fun _ => Bl.ite (Bl.pure _) (Bl.bind (Bl.off32 _ _) fun _ => Bl.readM _ _ _)

end prims

/-! ## Values a computation returns -/

section ret
variable {W α β : Type}

/-- Every value `p` returns satisfies `Q`. -/
def Ret (p : RtM W α) (Q : α → Prop) : Prop := ∀ st s a, p st = .ok (s, a) → Q a

theorem Pres.bindQ {p : RtM W α} {Q : α → Prop} {f : α → RtM W β} (hp : Pres p) (hq : Ret p Q)
    (hf : ∀ a, Q a → Pres (f a)) : Pres (p >>= f) := by
  intro st hi
  rw [bind_apply]
  have h1 := hp st hi
  have hq' := hq st
  revert h1 hq'
  cases p st with
  | error e =>
    obtain ⟨s, h⟩ := e
    intro h1 _
    exact ⟨h1.1, fun s' h' e => by cases e; exact h1.2 s h rfl⟩
  | ok x =>
    obtain ⟨s, a⟩ := x
    intro h1 hq'
    have h2 := hf a (hq' s a rfl) s h1.1.1
    exact ⟨grows_trans _ _ _ h1.1 h2.1, h2.2⟩

theorem Ret.pure {Q : α → Prop} (a : α) (h : Q a) : Ret (pure a : RtM W α) Q := fun _ _ _ e => by
  cases e; exact h

theorem Ret.bind {p : RtM W α} {f : α → RtM W β} {Q : β → Prop} (hf : ∀ a, Ret (f a) Q) : Ret (p >>= f) Q := by
  intro st s b e
  rw [bind_apply] at e
  revert e
  cases p st with
  | error => intro e; cases e
  | ok x => obtain ⟨s1, a⟩ := x; exact hf a s1 s b

theorem Ret.bindQ {p : RtM W α} {R : α → Prop} {f : α → RtM W β} {Q : β → Prop} (hp : Ret p R)
    (hf : ∀ a, R a → Ret (f a) Q) : Ret (p >>= f) Q := by
  intro st s b e
  rw [bind_apply] at e
  have hp' := hp st
  revert e hp'
  cases p st with
  | error => intro e; cases e
  | ok x => obtain ⟨s1, a⟩ := x; intro e hp'; exact hf a (hp' s1 a rfl) s1 s b e

theorem Ret.ite {c : Prop} [Decidable c] {p q : RtM W α} {Q : α → Prop} (hp : Ret p Q) (hq : Ret q Q) :
    Ret (if c then p else q) Q := by
  split
  · exact hp
  · exact hq

theorem Ret.halt {Q : α → Prop} (h : Halt) : Ret (halt h : RtM W α) Q := fun _ _ _ e => nomatch e

theorem Ret.panic {Q : α → Prop} (p : Felts) : Ret (panic p : RtM W α) Q := Ret.halt _

end ret

/-! ## Byte strings from felts (rt/bytes.cairo, rt/call.cairo) -/

section bytes
variable {W : Type}

/-- A Cairo short string as its felt. -/
def sstr (s : String) : Nat := s.toList.foldl (fun acc c => acc * 256 + c.toNat) 0

/-- `bytes::from_felts(data)`: `len` (a u32, else 'hd: bad length'),
exactly ceil(len / 16) chunks after it (else 'hd: bad calldata chunks'),
then `from_felts_prefix`. -/
def fromFelts (d : Felts) : Option Bytes :=
  match d with
  | [] => none
  | len :: _ => if len < 2 ^ 32 ∧ d.length = nChunks len + 1 then fromFeltsPrefix d else none

/-- An `Option` the code unwraps: its value, or a panic. -/
def optM {α : Type} (o : Option α) (msg : String) : RtM W α :=
  match o with
  | some a => pure a
  | none => panic [sstr msg]

theorem Pres.optM {α : Type} (o : Option α) (msg : String) : Pres (optM o msg : RtM W α) := by
  cases o
  · exact Pres.panic _
  · exact Pres.pure _

theorem Bl.optM {α : Type} (o : Option α) (msg : String) : Bl (optM o msg : RtM W α) := by
  cases o
  · exact Bl.panic _
  · exact Bl.pure _

theorem Ret.optM {α : Type} {Q : α → Prop} (o : Option α) (msg : String) (h : ∀ a, o = some a → Q a) :
    Ret (optM o msg : RtM W α) Q := by
  cases o
  · exact Ret.panic _
  · exact Ret.pure _ (h _ rfl)

theorem getD_append_last (l : List Nat) (x : Nat) : (l ++ [x]).getD l.length 0 = x := by
  rw [List.getD_eq_getElem?_getD]; simp

/-- **`from_felts_prefix` builds canonical bytes**: u128 chunks, as many as
the length needs, the last one masked past the length. -/
theorem fromFeltsPrefix_canon {d : Felts} {b : Bytes} (h : fromFeltsPrefix d = some b) : b.Canon := by
  match d with
  | [] => simp [fromFeltsPrefix] at h
  | len :: rest =>
    simp only [fromFeltsPrefix] at h
    by_cases hc : len < 2 ^ 32 ∧ nChunks len ≤ rest.length
    case neg => rw [if_neg hc] at h; cases h
    rw [if_pos hc] at h
    by_cases k0 : len % 16 = 0
    · simp only [k0, ↓reduceIte] at h
      by_cases hall : (rest.take (nChunks len)).all (· < 2 ^ 128) = true
      case neg => rw [if_neg hall] at h; cases h
      rw [if_pos hall] at h
      cases h
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      refine ⟨hc.1, ?_, fun c hc' => hall c hc', fun h => absurd k0 h⟩
      simp only [List.length_take]; omega
    · simp only [k0, ↓reduceIte] at h
      by_cases hall : (rest.take (nChunks len - 1)).all (· < 2 ^ 128) = true
      case neg => rw [if_neg hall] at h; cases h
      rw [if_pos hall] at h
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      by_cases hlt : rest.getD (nChunks len - 1) 0 < 2 ^ 128
      case neg => rw [if_neg hlt] at h; cases h
      rw [if_pos hlt] at h
      cases h
      have n1 : 1 ≤ nChunks len := by unfold nChunks; omega
      have hl : (rest.take (nChunks len - 1)).length = nChunks len - 1 := by
        simp only [List.length_take]; omega
      have hq : 8 * (16 - len % 16) < 128 := by omega
      have hp : MemoryProof.Rt.pow2_128 (8 * (16 - len % 16)) = 256 ^ (16 - len % 16) := by
        rw [MemoryProof.pow2_128_eq _ hq, Nat.pow_mul]
      refine ⟨hc.1, ?_, ?_, fun _ => ?_⟩
      · simp only [List.length_append, hl, List.length_singleton]; omega
      · intro c hc'
        simp only [List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · exact hall c hc'
        · exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hlt
      · have e := getD_append_last (rest.take (nChunks len - 1))
          (rest.getD (nChunks len - 1) 0 / Rt.pow2_128 (8 * (16 - len % 16)) * Rt.pow2_128 (8 * (16 - len % 16)))
        rw [hl] at e
        simp only
        rw [e, hp]
        exact Nat.mul_mod_left _ _

theorem fromFelts_canon {d : Felts} {b : Bytes} (h : fromFelts d = some b) : b.Canon := by
  unfold fromFelts at h
  split at h
  · cases h
  · split at h
    · exact fromFeltsPrefix_canon h
    · cases h

/-- 'hd_revert' -/
def TAG : Nat := 0x68645f726576657274

/-- `call::decode(r)`: `Ok(ret)`: success and `from_felts(ret.slice(1,
ret.len() - 1))`; `Err(p)`: failure and `from_felts_prefix(p.slice(1, ..))`
when p has more than one felt and starts with 'hd_revert', else empty. -/
def decodeM (r : Except Felts (List Nat)) : RtM W (Bool × Bytes) :=
  match r with
  | .ok ret =>
    if ret = [] then panic [sstr "u32_sub Overflow"] else do
      let b ← optM (fromFelts (ret.drop 1)) "hd: bad calldata chunks"
      pure (true, b)
  | .error p =>
    if p.length > 1 ∧ p.headD 0 = TAG then do
      let b ← optM (fromFeltsPrefix (p.drop 1)) "hd: truncated bytes"
      pure (false, b)
    else pure (false, Bytes.empty)

theorem Pres.decodeM (r : Except Felts (List Nat)) : Pres (decodeM r : RtM W (Bool × Bytes)) := by
  unfold OutlineEnvProof.decodeM
  split
  · exact Pres.ite (Pres.panic _) (Pres.bind (Pres.optM _ _) fun _ => Pres.pure _)
  · exact Pres.ite (Pres.bind (Pres.optM _ _) fun _ => Pres.pure _) (Pres.pure _)

theorem Bl.decodeM (r : Except Felts (List Nat)) : Bl (decodeM r : RtM W (Bool × Bytes)) := by
  unfold OutlineEnvProof.decodeM
  split
  · exact Bl.ite (Bl.panic _) (Bl.bind (Bl.optM _ _) fun _ => Bl.pure _)
  · exact Bl.ite (Bl.bind (Bl.optM _ _) fun _ => Bl.pure _) (Bl.pure _)

theorem Ret.decodeM (r : Except Felts (List Nat)) : Ret (decodeM r : RtM W (Bool × Bytes)) (fun x => x.2.Canon) := by
  unfold OutlineEnvProof.decodeM
  split
  · exact Ret.ite (Ret.panic _) (Ret.bindQ (Ret.optM _ _ fun _ h => fromFelts_canon h) fun b hb => Ret.pure _ hb)
  · exact Ret.ite (Ret.bindQ (Ret.optM _ _ fun _ h => fromFeltsPrefix_canon h) fun b hb => Ret.pure _ hb)
      (Ret.pure _ Bytes.empty_canon)

/-- `call::store_returndata(ref ctx, data, o, osz)`: returndata := data;
`n = if osz < len { off32(osz) } else { len }`; if n > 0,
`copy_from_bytes(off32(o), @ctx.f.returndata, 0, n)`. -/
def storeRd (P : Panics) (b : Bytes) (o osz : Nat) : RtM W Unit := do
  setRd b
  let n ← (if osz < b.len then off32 P osz else pure b.len)
  if n > 0 then do
    let t ← off32 P o
    copyM P t b 0 n
  else pure ()

theorem Pres.storeRd (P : Panics) (b : Bytes) (hb : b.Canon) (o osz : Nat) : Pres (storeRd P b o osz : RtM W Unit) :=
  Pres.bind (Pres.setRd b hb) fun _ => Pres.bind (Pres.ite (Pres.off32 _ _) (Pres.pure _)) fun _ =>
    Pres.ite (Pres.bind (Pres.off32 _ _) fun _ => Pres.copyM _ _ _ hb _ _) (Pres.pure _)

theorem Bl.storeRd (P : Panics) (b : Bytes) (o osz : Nat) : Bl (storeRd P b o osz : RtM W Unit) :=
  Bl.bind (Bl.setRd b) fun _ => Bl.bind (Bl.ite (Bl.off32 _ _) (Bl.pure _)) fun _ =>
    Bl.ite (Bl.bind (Bl.off32 _ _) fun _ => Bl.copyM _ _ _ _ _) (Bl.pure _)

end bytes

/-! ## A computation as a builtin -/

section builtin
variable {W α : Type}

/-- How the builtin ends: its u256 results (read through their type), or its halt. -/
def toRes : Except (Ctx W × Halt) (Ctx W × List Word) → Res (Ctx W) Halt
  | .ok (s, ws) => .val s (ws.map (· % 2 ^ 256))
  | .error (s, h) => .halt s h

/-- The builtin of `n` arguments that runs `body`. -/
def ofM (n : Nat) (body : List Word → RtM W (List Word)) : Bi W := fun vs st =>
  if vs.length = n then some (toRes (body vs st)) else none

theorem toRes_setKc (e : Except (Ctx W × Halt) (Ctx W × List Word)) (k : Nat → Option Nat) :
    toRes (setKcE e k) = Res.setKc (toRes e) k := by
  cases e with
  | error x => obtain ⟨s, h⟩ := x; rfl
  | ok x => obtain ⟨s, ws⟩ := x; rfl

/-- **A computation that keeps the frame invariants and is blind to the
cache is a good builtin.** -/
theorem good_ofM (K : Kec α) (f : Name) (n : Nat) (body : List Word → RtM W (List Word))
    (hp : ∀ vs, WsB vs → Pres (body vs)) (hb : ∀ vs, Bl (body vs)) : Good K f (ofM n body) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold ofM at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      have := hp vs hv st hi
      revert this
      cases body vs st with
      | ok x => obtain ⟨s, ws⟩ := x; intro this; exact ⟨this.1, trivial⟩
      | error x => obtain ⟨s, hh⟩ := x; intro this; exact ⟨this.1, this.2 s hh rfl⟩
    · cases h
  · intro vs st r _ h
    unfold ofM at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      cases body vs st with
      | ok x =>
        obtain ⟨s, ws⟩ := x
        intro w hw
        simp only [List.mem_map] at hw
        obtain ⟨a, _, rfl⟩ := hw
        exact Nat.mod_lt _ (by decide)
      | error x => exact trivial
    · cases h
  · intro vs st r h
    unfold ofM at h; split at h
    · rename_i hl
      simp only [Option.some.injEq] at h; subst h
      left
      refine ⟨?_, fun k => ?_⟩
      · have := (hb vs st).1
        revert this
        cases body vs st with
        | ok x => obtain ⟨s, ws⟩ := x; intro this; exact this
        | error x => obtain ⟨s, hh⟩ := x; intro this; exact this
      · simp only [ofM, if_pos hl, (hb vs st).2 k, toRes_setKc]
    · cases h

/-! ### Relational builtins

`datacopy` and `datasize` lower to one of two runtime calls depending on
the syntax of an argument (a nested creation object or not), so as
builtins of values they are relations. -/

/-- A builtin as a relation: arguments, frame, outcome. -/
abbrev RB (W : Type) := List Word → Ctx W → Res (Ctx W) Halt → Prop

/-- A functional builtin as a relation. -/
def lift (g : Bi W) : RB W := fun vs st r => g vs st = some r

/-- The invariants of A-OUTLINE-RT for a relational builtin: the frame
invariant, 256-bit results, and the cache simulation (`builtin_sim`'s
conclusion for this builtin). -/
structure GoodR (K : Kec α) (R : RB W) : Prop where
  mono : ∀ vs st r, WsB vs → R vs st r → CtxInv st → Grows st (resSt r) ∧ ResQ QH r
  bnd : ∀ vs st r, WsB vs → R vs st r → ResB r
  sim : ∀ vs st st' r, WsB vs → Rk K st st' → R vs st r →
    ∃ r', R vs st' r' ∧ RR (Rk K) (fun s h s' h' => Rk K s s' ∧ h = h') r r'

theorem goodR_lift (K : Kec α) (hHk : Function.Injective K.Hk) {f : Name} {g : Bi W} (hg : Good K f g) :
    GoodR K (lift g) :=
  ⟨hg.mono, hg.bnd, fun vs st st' r hv hr h => good_sim K hHk hg vs st st' r hv hr h⟩

theorem goodR_or (K : Kec α) {R1 R2 : RB W} (h1 : GoodR K R1) (h2 : GoodR K R2) :
    GoodR K (fun vs st r => R1 vs st r ∨ R2 vs st r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro vs st r hv (h | h) hi
    · exact h1.mono vs st r hv h hi
    · exact h2.mono vs st r hv h hi
  · rintro vs st r hv (h | h)
    · exact h1.bnd vs st r hv h
    · exact h2.bnd vs st r hv h
  · rintro vs st st' r hv hr (h | h)
    · obtain ⟨r', a, b⟩ := h1.sim vs st st' r hv hr h; exact ⟨r', Or.inl a, b⟩
    · obtain ⟨r', a, b⟩ := h2.sim vs st st' r hv hr h; exact ⟨r', Or.inr a, b⟩

theorem goodR_ex (K : Kec α) {ι : Type} {R : ι → RB W} (h : ∀ i, GoodR K (R i)) :
    GoodR K (fun vs st r => ∃ i, R i vs st r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro vs st r hv ⟨i, h'⟩ hi; exact (h i).mono vs st r hv h' hi
  · rintro vs st r hv ⟨i, h'⟩; exact (h i).bnd vs st r hv h'
  · rintro vs st st' r hv hr ⟨i, h'⟩
    obtain ⟨r', a, b⟩ := (h i).sim vs st st' r hv hr h'
    exact ⟨r', ⟨i, a⟩, b⟩

end builtin

/-! ## The keccak cache inside a builtin (`create2`) -/

section kec
variable {W α β : Type} (K : Kec α)

/-- Related outcomes: related frames and the same value or halt. -/
def RelE : Except (Ctx W × Halt) (Ctx W × β) → Except (Ctx W × Halt) (Ctx W × β) → Prop
  | .ok (s, a), .ok (s', a') => Rk K s s' ∧ a = a'
  | .error (s, h), .error (s', h') => Rk K s s' ∧ h = h'
  | _, _ => False

/-- From frames that differ only in sound caches, related outcomes. -/
def SimM (p : RtM W β) : Prop := ∀ st st', Rk K st st' → RelE K (p st) (p st')

variable {K}

theorem SimM.bind {p : RtM W β} {γ : Type} {f : β → RtM W γ} (hp : SimM K p) (hf : ∀ a, SimM K (f a)) :
    SimM K (p >>= f) := by
  intro st st' hr
  rw [bind_apply, bind_apply]
  have h1 := hp st st' hr
  revert h1
  cases p st with
  | error e =>
    obtain ⟨s, h⟩ := e
    cases p st' with
    | error e' => obtain ⟨s', h'⟩ := e'; intro h1; exact h1
    | ok x' => intro h1; exact h1.elim
  | ok x =>
    obtain ⟨s, a⟩ := x
    cases p st' with
    | error e' => intro h1; exact h1.elim
    | ok x' =>
      obtain ⟨s', a'⟩ := x'
      intro h1
      obtain ⟨hs, rfl⟩ := h1
      exact hf a s s' hs

theorem SimM.ite {c : Prop} [Decidable c] {p q : RtM W β} (hp : SimM K p) (hq : SimM K q) :
    SimM K (if c then p else q) := by
  split
  · exact hp
  · exact hq

/-- A blind computation that keeps the invariants simulates itself. -/
theorem SimM.of {p : RtM W β} (hp : Pres p) (hb : Bl p) : SimM K p := by
  intro st st' hr
  rw [same_eq hr.2.1, (hb st).2 st'.kc]
  have hk := (hb st).1
  have hi := (hp st hr.1).1.1
  revert hk hi
  cases p st with
  | error e =>
    obtain ⟨s, h⟩ := e
    intro hk hi
    simp only [stOf] at hk hi
    refine ⟨⟨hi, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
    rw [hk]; exact hr.2.2.1
  | ok x =>
    obtain ⟨s, a⟩ := x
    intro hk hi
    simp only [stOf] at hk hi
    refine ⟨⟨hi, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
    rw [hk]; exact hr.2.2.1

variable (K)

/-- `ctx::keccak256(ref ctx, p, n)` inside another builtin: `memory::read(off32(p),
off32(n))` (its `expand` may overflow), then the cache (`keccakRes`). -/
def keccakM (P : Panics) (p n : Nat) : RtM W Nat := fun st =>
  if p < 2 ^ 31 ∧ n < 2 ^ 31 then
    (if expandOk st.size p n then
      .ok ({ st with size := K.grow st.size p n,
                     kc := (KeccakProof.cacheStep st.kc (K.Hk (K.inp st.mem p n)) (K.Kk (K.inp st.mem p n))).2 },
           (KeccakProof.cacheStep st.kc (K.Hk (K.inp st.mem p n)) (K.Kk (K.inp st.mem p n))).1 % 2 ^ 256)
     else .error (st, .panic P.ovf))
  else .error (st, .panic P.oog)

variable {K}

theorem Pres.keccakM (hg : ∀ s o l, K.grow s o l = expandSize s o l) (P : Panics) (p n : Nat) :
    Pres (keccakM K P p n : RtM W Nat) := by
  intro st hi
  unfold OutlineEnvProof.keccakM
  split
  · split
    · rename_i hx
      have g := expand_grows st hi p n hx
      refine ⟨?_, fun _ _ e => nomatch e⟩
      simp only [stOf, hg]
      exact grows_same g (same_refl st) (same_kc _ _)
    · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩
  · exact ⟨grows_refl st hi, fun _ _ e => by cases e; exact fun _ e => nomatch e⟩

theorem SimM.keccakM (hHk : Function.Injective K.Hk) (hg : ∀ s o l, K.grow s o l = expandSize s o l)
    (P : Panics) (p n : Nat) : SimM K (keccakM K P p n : RtM W Nat) := by
  intro st st' hr
  obtain ⟨m1, s1, f1, w1⟩ := hr.2.1
  have hinv := (Pres.keccakM hg P p n st hr.1).1.1
  unfold OutlineEnvProof.keccakM at hinv ⊢
  rw [← s1, ← m1]
  split
  · split
    · rename_i hpn hx
      rw [if_pos hx, if_pos hpn] at hinv
      have e1 := KeccakProof.cache_eq K.Hk K.Kk hHk st.kc hr.2.2.1 (K.inp st.mem p n)
      have e2 := KeccakProof.cache_eq K.Hk K.Kk hHk st'.kc hr.2.2.2 (K.inp st.mem p n)
      refine ⟨⟨hinv, ⟨rfl, rfl, f1, w1⟩, e1.2, e2.2⟩, ?_⟩
      rw [e1.1, e2.1]
    · exact ⟨hr, rfl⟩
  · exact ⟨hr, rfl⟩

end kec

/-! ## Calls into the world, and the helpers the builtins share -/

section shared
variable {W : Type}

/-- Starknet as the runtime sees it: a run of lines without `ctx`, by the
name of the rt function (or syscall) it is, on the felts it reads: the
world after it and its result felts, or its panic data (for a syscall
whose `SyscallResult` the code inspects, `Err` is a value: `worldR`). -/
abbrev Sn (W : Type) := String → List Nat → W → W × Except Felts (List Nat)

/-- A u256 result read through its type. -/
def u256 (r : List Nat) : Nat := r.headD 0 % 2 ^ 256

/-- The Stark prime: a felt252 is below it. -/
def FP : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- A felt252 result read through its type. -/
def fe (x : Nat) : Nat := x % FP

def boolW (b : Bool) : Nat := if b then 1 else 0

/-- `precompile::is_precompile(addr)`: `(addr != 0 && addr <= 0x11) || addr == 0x100`. -/
def isPrecompile (a : Nat) : Bool := (a ≠ 0 ∧ a ≤ 0x11) ∨ a = 0x100

/-- `call::expand(ref ctx, i, isz, o, osz)`: `memory::expand(off32(i),
off32(isz))` if isz != 0, then the same for the output range. -/
def expandIO (P : Panics) (i isz o osz : Nat) : RtM W Unit := do
  (if isz ≠ 0 then do
    let a ← off32 P i
    let b ← off32 P isz
    expandM P a b
   else pure ())
  if osz ≠ 0 then do
    let a ← off32 P o
    let b ← off32 P osz
    expandM P a b
  else pure ()

/-- `precompile::call(addr, input)` from the library call's result `r` on
(the registry lookup and the library call are a world step): `r[1] == 0`
is a failure (None), else `Some(from_felts(r.slice(2, r.len() - 2)))`. -/
def precompileCall (S : Sn W) (t : Nat) (input : Bytes) : RtM W (Option Bytes) := do
  let r ← world (S "rt::precompile::call:run" (t :: toFelts input))
  if r.length < 2 then panic [sstr "Index out of bounds"] else
  if r.getD 1 0 = 0 then pure none else do
    let b ← optM (fromFelts (r.drop 2)) "hd: bad calldata chunks"
    pure (some b)

/-- The precompile arm of `invoke` and `delegatecall`: `Some(out)`:
`store_returndata(out)`, 1; `None`: empty returndata, 0. -/
def preStore (P : Panics) (out : Option Bytes) (o osz : Nat) : RtM W (List Word) :=
  match out with
  | some b => do storeRd P b o osz; pure [1]
  | none => do setRd Bytes.empty; pure [0]

def precompileRun (S : Sn W) (P : Panics) (t : Nat) (input : Bytes) (o osz : Nat) : RtM W (List Word) := do
  let out ← precompileCall S t input
  preStore P out o osz

/-- `let (ok, data) = decode(r); store_returndata(ref ctx, data, o, osz)`: `ok`. -/
def decodeStore (P : Panics) (r : Except Felts (List Nat)) (o osz : Nat) : RtM W Bool := do
  let x ← decodeM r
  storeRd P x.2 o osz
  pure x.1

theorem Pres.expandIO (P : Panics) (i isz o osz : Nat) : Pres (expandIO P i isz o osz : RtM W Unit) :=
  Pres.bind (Pres.ite (Pres.bind (Pres.off32 _ _) fun _ => Pres.bind (Pres.off32 _ _) fun _ => Pres.expandM _ _ _)
    (Pres.pure _)) fun _ =>
    Pres.ite (Pres.bind (Pres.off32 _ _) fun _ => Pres.bind (Pres.off32 _ _) fun _ => Pres.expandM _ _ _) (Pres.pure _)

theorem Bl.expandIO (P : Panics) (i isz o osz : Nat) : Bl (expandIO P i isz o osz : RtM W Unit) :=
  Bl.bind (Bl.ite (Bl.bind (Bl.off32 _ _) fun _ => Bl.bind (Bl.off32 _ _) fun _ => Bl.expandM _ _ _)
    (Bl.pure _)) fun _ =>
    Bl.ite (Bl.bind (Bl.off32 _ _) fun _ => Bl.bind (Bl.off32 _ _) fun _ => Bl.expandM _ _ _) (Bl.pure _)

theorem Pres.precompileCall (S : Sn W) (t : Nat) (input : Bytes) : Pres (precompileCall S t input) :=
  Pres.bind (Pres.world _) fun _ => Pres.ite (Pres.panic _) (Pres.ite (Pres.pure _)
    (Pres.bind (Pres.optM _ _) fun _ => Pres.pure _))

theorem Bl.precompileCall (S : Sn W) (t : Nat) (input : Bytes) : Bl (precompileCall S t input) :=
  Bl.bind (Bl.world _) fun _ => Bl.ite (Bl.panic _) (Bl.ite (Bl.pure _)
    (Bl.bind (Bl.optM _ _) fun _ => Bl.pure _))

theorem Ret.precompileCall (S : Sn W) (t : Nat) (input : Bytes) :
    Ret (precompileCall S t input) (fun o => ∀ b, o = some b → b.Canon) :=
  Ret.bind fun _ => Ret.ite (Ret.panic _) (Ret.ite (Ret.pure _ fun _ e => nomatch e)
    (Ret.bindQ (Ret.optM _ _ fun _ h => fromFelts_canon h) fun b hb => Ret.pure _ fun _ e => by cases e; exact hb))

theorem Pres.preStore (P : Panics) (out : Option Bytes) (h : ∀ b, out = some b → b.Canon) (o osz : Nat) :
    Pres (preStore P out o osz : RtM W (List Word)) := by
  unfold OutlineEnvProof.preStore
  split
  · exact Pres.bind (Pres.storeRd _ _ (h _ rfl) _ _) fun _ => Pres.pure _
  · exact Pres.bind (Pres.setRd _ Bytes.empty_canon) fun _ => Pres.pure _

theorem Bl.preStore (P : Panics) (out : Option Bytes) (o osz : Nat) : Bl (preStore P out o osz : RtM W (List Word)) := by
  unfold OutlineEnvProof.preStore
  split
  · exact Bl.bind (Bl.storeRd _ _ _ _) fun _ => Bl.pure _
  · exact Bl.bind (Bl.setRd _) fun _ => Bl.pure _

theorem Pres.precompileRun (S : Sn W) (P : Panics) (t : Nat) (input : Bytes) (o osz : Nat) :
    Pres (precompileRun S P t input o osz) :=
  Pres.bindQ (Pres.precompileCall _ _ _) (Ret.precompileCall _ _ _) fun out h => Pres.preStore _ out h _ _

theorem Bl.precompileRun (S : Sn W) (P : Panics) (t : Nat) (input : Bytes) (o osz : Nat) :
    Bl (precompileRun S P t input o osz) :=
  Bl.bind (Bl.precompileCall _ _ _) fun _ => Bl.preStore _ _ _ _

theorem Pres.decodeStore (P : Panics) (r : Except Felts (List Nat)) (o osz : Nat) :
    Pres (decodeStore P r o osz : RtM W Bool) :=
  Pres.bindQ (Pres.decodeM r) (Ret.decodeM r) fun _ hx => Pres.bind (Pres.storeRd _ _ hx _ _) fun _ => Pres.pure _

theorem Bl.decodeStore (P : Panics) (r : Except Felts (List Nat)) (o osz : Nat) :
    Bl (decodeStore P r o osz : RtM W Bool) :=
  Bl.bind (Bl.decodeM r) fun _ => Bl.bind (Bl.storeRd _ _ _ _) fun _ => Bl.pure _

end shared

/-- Proves `Pres` of a transcription from its primitives. -/
macro "pres" : tactic => `(tactic| repeat' (first
  | exact Pres.pure _
  | exact Pres.panic _
  | exact Pres.halt _ (fun _ e => nomatch e)
  | exact Pres.frame
  | exact Pres.world _
  | exact Pres.worldR _
  | exact Pres.setRd _ Bytes.empty_canon
  | exact Pres.setCaller _ (Nat.mod_lt _ (by decide))
  | exact Pres.forgetCaller
  | exact Pres.requireNotStatic
  | exact Pres.off32 _ _
  | exact Pres.expandM _ _ _
  | exact Pres.readM _ _ _
  | exact Pres.chunksM _ _ _
  | exact Pres.ctxRead _ _ _
  | exact Pres.expandIO _ _ _ _ _
  | exact Pres.decodeStore _ _ _ _
  | exact Pres.decodeM _
  | exact Pres.precompileRun _ _ _ _ _ _
  | exact Pres.optM _ _
  | exact Pres.storeRd _ _ (by assumption) _ _
  | exact Pres.copyM _ _ _ (by assumption) _ _
  | exact Pres.setRd _ (by assumption)
  | exact Pres.setChild _ _ (by assumption)
  | apply Pres.bindQ (Pres.decodeM _) (Ret.decodeM _)
  | apply Pres.bind
  | apply Pres.ite
  | intro _))

/-- Proves `Bl` of a transcription from its primitives. -/
macro "blind" : tactic => `(tactic| repeat' (first
  | exact Bl.pure _
  | exact Bl.panic _
  | exact Bl.halt _
  | exact Bl.frame
  | exact Bl.world _
  | exact Bl.worldR _
  | exact Bl.setRd _
  | exact Bl.setCaller _
  | exact Bl.setChild _ _
  | exact Bl.forgetCaller
  | exact Bl.requireNotStatic
  | exact Bl.off32 _ _
  | exact Bl.expandM _ _ _
  | exact Bl.readM _ _ _
  | exact Bl.chunksM _ _ _
  | exact Bl.ctxRead _ _ _
  | exact Bl.copyM _ _ _ _ _
  | exact Bl.expandIO _ _ _ _ _
  | exact Bl.decodeStore _ _ _ _
  | exact Bl.decodeM _
  | exact Bl.precompileRun _ _ _ _ _ _
  | exact Bl.optM _ _
  | exact Bl.storeRd _ _ _ _
  | apply Bl.bind
  | apply Bl.ite
  | intro _))

/-! ## The builtins, transcribed -/

section rt
variable {W : Type}

/-- Argument `i`. -/
def wd (vs : List Word) (i : Nat) : Nat := vs.getD i 0

/-- `rt::word::clz`'s loop: `while n < 256 && !is_neg(v) { v = mul(v, 2); n += 1 }`
(`k` the iterations left, 256 - n). -/
def clzGo : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | k + 1, n, v => if WordProof.Rt.is_neg v then n else clzGo k (n + 1) (v * 2 % 2 ^ 256)

/-- The word builtins (rt/word.cairo, which reads no frame and no world;
WordProof proves the ones with nontrivial arithmetic against the EVM) and
`pop`: Yul name, arity, results. u256 arithmetic is Cairo's (wrapping
operators `% 2^256`, `/` and `%` by a nonzero divisor). -/
def pureFns : List (Name × Nat × (List Word → List Word)) :=
  [("add", 2, fun v => [(wd v 0 + wd v 1) % 2 ^ 256]),
   ("sub", 2, fun v => [WordProof.Rt.wsub (wd v 0) (wd v 1)]),
   ("mul", 2, fun v => [wd v 0 * wd v 1 % 2 ^ 256]),
   ("div", 2, fun v => [if wd v 1 = 0 then 0 else wd v 0 / wd v 1]),
   ("mod", 2, fun v => [if wd v 1 = 0 then 0 else wd v 0 % wd v 1]),
   ("sdiv", 2, fun v => [WordProof.Rt.sdiv (wd v 0) (wd v 1)]),
   ("smod", 2, fun v => [WordProof.Rt.smod (wd v 0) (wd v 1)]),
   ("exp", 2, fun v => [WordProof.Rt.exp (wd v 0) (wd v 1)]),
   ("lt", 2, fun v => [boolW (decide (wd v 0 < wd v 1))]),
   ("gt", 2, fun v => [boolW (decide (wd v 0 > wd v 1))]),
   ("slt", 2, fun v => [boolW (WordProof.Rt.slt (wd v 0) (wd v 1))]),
   ("sgt", 2, fun v => [boolW (WordProof.Rt.slt (wd v 1) (wd v 0))]),
   ("eq", 2, fun v => [boolW (decide (wd v 0 = wd v 1))]),
   ("and", 2, fun v => [wd v 0 &&& wd v 1]),
   ("or", 2, fun v => [wd v 0 ||| wd v 1]),
   ("xor", 2, fun v => [wd v 0 ^^^ wd v 1]),
   ("byte", 2, fun v => [WordProof.Rt.byte (wd v 0) (wd v 1)]),
   ("shl", 2, fun v => [WordProof.Rt.shl (wd v 0) (wd v 1)]),
   ("shr", 2, fun v => [WordProof.Rt.shr (wd v 0) (wd v 1)]),
   ("sar", 2, fun v => [WordProof.Rt.sar (wd v 0) (wd v 1)]),
   ("signextend", 2, fun v => [WordProof.Rt.signextend (wd v 0) (wd v 1)]),
   ("not", 1, fun v => [WordProof.Rt.not (wd v 0)]),
   ("iszero", 1, fun v => [boolW (WordProof.Rt.is_zero (wd v 0))]),
   ("clz", 1, fun v => [clzGo 256 0 (wd v 0)]),
   ("addmod", 3, fun v => [WordProof.Rt.addmod (wd v 0) (wd v 1) (wd v 2)]),
   ("mulmod", 3, fun v => [if wd v 2 = 0 then 0 else wd v 0 * wd v 1 % wd v 2]),
   ("pop", 1, fun _ => [])]

/-- Builtins that are a constant (rt::env::gas, rt::env::zero,
rt::ctx::dataoffset; `blobhash` drops its argument): Yul name, arity, value. -/
def constFns : List (Name × Nat × Nat) :=
  [("gas", 0, 0xffffffffffffffff), ("gaslimit", 0, 0), ("basefee", 0, 0), ("gasprice", 0, 0),
   ("blobbasefee", 0, 0), ("blobhash", 1, 0), ("dataoffset", 1, 0)]

/-- Builtins whose rt function has no `ctx` parameter and reads Starknet (or
storage, or the registry): one world step. Yul name, arity, rt function.
`linkersymbol` and the slot hash words fold the literal's selector and
Poseidon into the step. -/
def envFns : List (Name × Nat × String) :=
  [("address", 0, "rt::env::address"), ("origin", 0, "rt::env::origin"),
   ("timestamp", 0, "rt::env::timestamp"), ("number", 0, "rt::env::number"),
   ("chainid", 0, "rt::env::chainid"), ("coinbase", 0, "rt::env::coinbase"),
   ("selfbalance", 0, "rt::env::selfbalance"), ("balance", 1, "rt::env::balance"),
   ("extcodesize", 1, "rt::env::extcodesize"), ("extcodehash", 1, "rt::env::extcodehash"),
   ("blockhash", 1, "rt::env::blockhash"), ("prevrandao", 0, "rt::env::prevrandao"),
   ("difficulty", 0, "rt::env::prevrandao"), ("sload", 1, "rt::env::sload"), ("tload", 1, "rt::env::tload"),
   ("linkersymbol", 1, "rt::env::linkersymbol"), ("hd.slot_hash_words", 2, "rt::ctx::slot_hash_words"),
   ("hd.slot_hash_word", 1, "rt::ctx::slot_hash_word")]

variable (S : Sn W) (P : Panics)

/-- One world step, its result a u256. -/
def stepB (k : String) (vs : List Word) : RtM W (List Word) := do
  let r ← world (S k vs)
  pure [u256 r]

/-- `rt::env::caller(ref ctx)`: the remembered alias, or `caller_lookup()`
(a world step) remembered with `set_caller`. -/
def callerB (_ : List Word) : RtM W (List Word) := do
  let f ← frame
  if f.caller ≠ NO_CALLER then pure [f.caller] else do
    let r ← world (S "rt::env::caller_lookup" [])
    setCaller (u256 r)
    pure [u256 r]

/-- 2^251: `rt::env::LIBRARY_OWNER`. -/
def LIBRARY_OWNER : Nat := 2 ^ 251

/-- `rt::env::loadimmutable(ref ctx, name)`: code owner 0: `read_slot`; from
LIBRARY_OWNER on: owner - LIBRARY_OWNER; else the owner's `__hd_immutable`. -/
def loadimmB (vs : List Word) : RtM W (List Word) := do
  let f ← frame
  if f.codeOwner = 0 then do
    let r ← world (S "rt::env::read_slot:hd.immutable" vs)
    pure [u256 r]
  else if f.codeOwner ≥ LIBRARY_OWNER then pure [f.codeOwner - LIBRARY_OWNER]
  else do
    let r ← world (S "rt::env::loadimmutable:__hd_immutable" (f.codeOwner :: vs))
    pure [u256 r]

/-- `rt::env::setimmutable(name, v)` (the offset argument is dropped). -/
def setimmB (vs : List Word) : RtM W (List Word) := do
  let _ ← world (S "rt::env::setimmutable" [wd vs 1, wd vs 2])
  pure []

/-- `sstore` / `tstore`: `require_not_static`, then `write_slot`. -/
def storeB (k : String) (vs : List Word) : RtM W (List Word) := do
  requireNotStatic
  let _ ← world (S k vs)
  pure []

/-- `rt::env::log(ref ctx, p, s, topics)`: `require_not_static`, `ctx::read`,
then `emit_event` with keys (high, low) per topic and the data's felts. -/
def logB (vs : List Word) : RtM W (List Word) := do
  requireNotStatic
  let d ← ctxRead P (wd vs 0) (wd vs 1)
  let _ ← world (S "emit_event_syscall" ((vs.drop 2).flatMap (fun t => [t / 2 ^ 128, t % 2 ^ 128]) ++ toFelts d))
  pure []

/-- `rt::env::selfdestruct(ref ctx, b)`, then `return Err(Halt::Stop)`. -/
def selfdestructB (vs : List Word) : RtM W (List Word) := do
  requireNotStatic
  let _ ← world (S "rt::env::selfdestruct" vs)
  halt .stop

/-- `call::invoke(ref ctx, a, v, i, isz, o, osz, is_static)`. -/
def invokeM (a v i isz o osz : Nat) (s : Bool) : RtM W (List Word) := do
  expandIO P i isz o osz
  let input ← ctxRead P i isz
  if isPrecompile (a % 2 ^ 160) then
    (if v ≠ 0 then panic [sstr "hd: value to a precompile"] else precompileRun S P (a % 2 ^ 160) input o osz)
  else do
    let r ← world (S "rt::alias::resolve_adapter" [a % 2 ^ 160])
    if fe (r.getD 2 0) ≠ 0 then
      (if v ≠ 0 then panic [sstr "hd: value to a native link"] else do
        let res ← worldR (S "library_call_syscall:__evm_adapt" (fe (r.getD 2 0) :: fe (r.getD 0 0) :: toFelts input))
        let ok ← decodeStore P res o osz
        pure [boolW ok])
    else if r.getD 1 0 = 0 then do
      setRd Bytes.empty
      if v ≠ 0 then do
        let t ← world (S "rt::value::transfer" [fe (r.getD 0 0), v])
        pure [boolW (decide (t.headD 0 ≠ 0))]
      else pure [1]
    else do
      (if ¬ s ∧ v ≠ 0 then do let _ ← world (S "rt::value::approve" [fe (r.getD 0 0), v]); pure () else pure ())
      let res ← worldR (S "call_contract_syscall" (fe (r.getD 0 0) :: boolW s :: v :: toFelts input))
      let x ← decodeM res
      (if x.1 = false ∧ v ≠ 0 then do let _ ← world (S "rt::value::approve" [fe (r.getD 0 0), 0]); pure ()
       else pure ())
      storeRd P x.2 o osz
      pure [boolW x.1]

/-- `call::call(ref ctx, g, a, v, i, isz, o, osz)`. -/
def callB (vs : List Word) : RtM W (List Word) := do
  forgetCaller
  if wd vs 2 ≠ 0 then do
    requireNotStatic
    let b ← world (S "rt::value::balance_of:self" [])
    if u256 b < wd vs 2 then do
      expandIO P (wd vs 3) (wd vs 4) (wd vs 5) (wd vs 6)
      setRd Bytes.empty
      pure [0]
    else do
      let f ← frame
      invokeM S P (wd vs 1) (wd vs 2) (wd vs 3) (wd vs 4) (wd vs 5) (wd vs 6) f.isStatic
  else do
    let f ← frame
    invokeM S P (wd vs 1) (wd vs 2) (wd vs 3) (wd vs 4) (wd vs 5) (wd vs 6) f.isStatic

/-- `call::staticcall(ref ctx, g, a, i, isz, o, osz)`. -/
def staticcallB (vs : List Word) : RtM W (List Word) := do
  forgetCaller
  invokeM S P (wd vs 1) 0 (wd vs 2) (wd vs 3) (wd vs 4) (wd vs 5) true

/-- `call::run_delegate(ref ctx, class, owner, input, o, osz)`. -/
def runDelegate (cls owner : Nat) (input : Bytes) (o osz : Nat) : RtM W (List Word) := do
  let f ← frame
  let _ ← world (S "rt::call::run_delegate:arm" [f.value, boolW f.isStatic, owner])
  let res ← worldR (S "library_call_syscall:__evm_delegatecall" (cls :: toFelts input))
  let x ← decodeM res
  let _ ← world (S "rt::call::run_delegate:disarm" [])
  storeRd P x.2 o osz
  pure [boolW x.1]

/-- `call::delegatecall(ref ctx, g, a, i, isz, o, osz)`. -/
def delegatecallB (vs : List Word) : RtM W (List Word) := do
  forgetCaller
  expandIO P (wd vs 2) (wd vs 3) (wd vs 4) (wd vs 5)
  let input ← ctxRead P (wd vs 2) (wd vs 3)
  let lib ← world (S "crate::libs::class_of" [wd vs 1 % 2 ^ 160])
  if fe (lib.headD 0) ≠ 0 then
    runDelegate S P (fe (lib.headD 0)) (LIBRARY_OWNER + wd vs 1 % 2 ^ 160) input (wd vs 4) (wd vs 5)
  else if isPrecompile (wd vs 1 % 2 ^ 160) then
    precompileRun S P (wd vs 1 % 2 ^ 160) input (wd vs 4) (wd vs 5)
  else do
    let r ← world (S "rt::alias::resolve" [wd vs 1 % 2 ^ 160])
    if r.getD 1 0 = 0 then do
      setRd Bytes.empty
      pure [1]
    else do
      let c ← world (S "get_class_hash_at_syscall" [fe (r.getD 0 0)])
      runDelegate S P (fe (c.headD 0)) (fe (r.getD 0 0)) input (wd vs 4) (wd vs 5)

/-- The revert data of a failed deployment: `from_felts_prefix` after
'hd_revert', else empty. -/
def revertData (p : Felts) : RtM W Bytes :=
  if p.length > 1 ∧ p.headD 0 = TAG then optM (fromFeltsPrefix (p.drop 1)) "hd: truncated bytes"
  else pure Bytes.empty

/-- The end of `create::deploy`: `Ok(addr)`: empty returndata, the alias;
`Err(panic)`: `create_failed`, the revert data as returndata, 0. -/
def createEnd (res : Except Felts (List Nat)) : RtM W (List Word) :=
  match res with
  | .ok r => do
    setRd Bytes.empty
    let a ← world (S "rt::alias::alias_of" [fe (r.headD 0)])
    pure [u256 a]
  | .error p => do
    let _ ← world (S "registry:create_failed" [])
    let d ← revertData p
    setRd d
    pure [0]

variable {α : Type} (K : Kec α)

/-- `create::deploy` after the value check: the Starknet salt (for CREATE2
from `ctx::keccak256` of the init code), `expand`, `ctx::read` of the
constructor arguments (`p + code_len` a u256 addition), the deployment
(one world step whose `Err` is inspected), then `createEnd`. -/
def deployRest (name codeLen p n : Nat) (salt : Option Nat) : RtM W (List Word) := do
  let sn ← (match salt with
    | none => pure 0
    | some s => do
      let h ← keccakM K P p n
      let r ← world (S "rt::create::deploy:create2_salt" [s, h])
      pure (fe (r.headD 0)))
  (if n ≠ 0 then do
    let o ← off32 P p
    let l ← off32 P n
    expandM P o l
   else pure ())
  if p + codeLen ≥ 2 ^ 256 then panic [sstr "u256_add Overflow"] else do
    let args ← ctxRead P (p + codeLen) (n - codeLen)
    let res ← worldR (S "rt::create::deploy:deploy_syscall" (name :: sn :: toFelts args))
    createEnd S res

/-- `create::deploy(ref ctx, v, p, n, salt)`. -/
def deployB (salt : Option Nat) (vs : List Word) : RtM W (List Word) := do
  forgetCaller
  requireNotStatic
  let f ← frame
  if f.child = 0 then panic [sstr "hd: create of unknown object"] else do
    setChild 0 0
    if wd vs 2 < f.childLen then panic [sstr "hd: init code too short"] else
    if wd vs 0 ≠ 0 then do
      let b ← world (S "rt::value::balance_of:self" [])
      if u256 b < wd vs 0 then do
        setRd Bytes.empty
        pure [0]
      else do
        let _ ← world (S "rt::create::deploy:fund_create" [wd vs 0])
        deployRest S P K f.child f.childLen (wd vs 1) (wd vs 2) salt
    else deployRest S P K f.child f.childLen (wd vs 1) (wd vs 2) salt

/-- `rt::ctx::slot_hash(ref ctx, p, n)`: Poseidon (a world step) of
`chunks4` / `chunks2` at chunk-aligned offsets, else of `memory::read`'s
`[len, chunks...]` (`keccak_key`); plus 2^255 (`high + SLOT_TAG`: a felt
is below 2^252); `slot_trace::record` of the bytes read when `on`. -/
def slotHashB (on : Bool) (vs : List Word) : RtM W (List Word) := do
  let off ← off32 P (wd vs 0)
  let len ← off32 P (wd vs 1)
  let h ← (if len = 64 ∧ off % 16 = 0 then do
      let cs ← chunksM P off 4
      world (S "poseidon" (64 :: cs))
    else if len = 32 ∧ off % 16 = 0 then do
      let cs ← chunksM P off 2
      world (S "poseidon" (32 :: cs))
    else do
      let b ← readM P off len
      world (S "poseidon" (toFelts b)))
  (if on then do
    let b ← readM P off len
    let _ ← world (S "rt::slot_trace::record" ((fe (h.headD 0) + 2 ^ 255) :: toFelts b))
    pure ()
   else pure ())
  pure [fe (h.headD 0) + 2 ^ 255]

/-- `rt::create::prepare(ref ctx, name, code, t, f, s)`: copy the child's
creation code, then `set_child(name, code.len)`. -/
def prepareB (name : Nat) (code : Bytes) (vs : List Word) : RtM W (List Word) := do
  let len ← off32 P (wd vs 2)
  (if len ≠ 0 then do
    let t ← off32 P (wd vs 0)
    copyM P t code (if wd vs 1 ≥ code.len then code.len else wd vs 1) len
   else pure ())
  setChild name code.len
  pure []

end rt

/-! ## Each transcription keeps the invariants -/

section proofs
variable {W α : Type} (S : Sn W) (P : Panics) (K : Kec α)

theorem Pres.stepB (k : String) (vs : List Word) : Pres (stepB S k vs) := by unfold OutlineEnvProof.stepB; pres
theorem Bl.stepB (k : String) (vs : List Word) : Bl (stepB S k vs) := by unfold OutlineEnvProof.stepB; blind

theorem Pres.callerB (vs : List Word) : Pres (callerB S vs) := by
  unfold OutlineEnvProof.callerB
  refine Pres.bind Pres.frame fun f => Pres.ite (Pres.pure _) (Pres.bind (Pres.world _) fun r =>
    Pres.bind (Pres.setCaller _ (Nat.mod_lt _ (by decide))) fun _ => Pres.pure _)
theorem Bl.callerB (vs : List Word) : Bl (callerB S vs) := by unfold OutlineEnvProof.callerB; blind

theorem Pres.loadimmB (vs : List Word) : Pres (loadimmB S vs) := by unfold OutlineEnvProof.loadimmB; pres
theorem Bl.loadimmB (vs : List Word) : Bl (loadimmB S vs) := by unfold OutlineEnvProof.loadimmB; blind

theorem Pres.setimmB (vs : List Word) : Pres (setimmB S vs) := by unfold OutlineEnvProof.setimmB; pres
theorem Bl.setimmB (vs : List Word) : Bl (setimmB S vs) := by unfold OutlineEnvProof.setimmB; blind

theorem Pres.storeB (k : String) (vs : List Word) : Pres (storeB S k vs) := by unfold OutlineEnvProof.storeB; pres
theorem Bl.storeB (k : String) (vs : List Word) : Bl (storeB S k vs) := by unfold OutlineEnvProof.storeB; blind

theorem Pres.logB (vs : List Word) : Pres (logB S P vs) := by unfold OutlineEnvProof.logB; pres
theorem Bl.logB (vs : List Word) : Bl (logB S P vs) := by unfold OutlineEnvProof.logB; blind

theorem Pres.selfdestructB (vs : List Word) : Pres (selfdestructB S vs) := by unfold OutlineEnvProof.selfdestructB; pres
theorem Bl.selfdestructB (vs : List Word) : Bl (selfdestructB S vs) := by unfold OutlineEnvProof.selfdestructB; blind

theorem Pres.invokeM (a v i isz o osz : Nat) (s : Bool) : Pres (invokeM S P a v i isz o osz s) := by
  unfold OutlineEnvProof.invokeM
  refine Pres.bind (Pres.expandIO _ _ _ _ _) fun _ => Pres.bind (Pres.ctxRead _ _ _) fun input => ?_
  refine Pres.ite (Pres.ite (Pres.panic _) (Pres.precompileRun _ _ _ _ _ _)) (Pres.bind (Pres.world _) fun r => ?_)
  refine Pres.ite (Pres.ite (Pres.panic _) (Pres.bind (Pres.worldR _) fun _ => Pres.bind (Pres.decodeStore _ _ _ _)
    fun _ => Pres.pure _)) (Pres.ite ?_ ?_)
  · exact Pres.bind (Pres.setRd _ Bytes.empty_canon) fun _ =>
      Pres.ite (Pres.bind (Pres.world _) fun _ => Pres.pure _) (Pres.pure _)
  · refine Pres.bind (Pres.ite (Pres.bind (Pres.world _) fun _ => Pres.pure _) (Pres.pure _)) fun _ =>
      Pres.bind (Pres.worldR _) fun _ => Pres.bindQ (Pres.decodeM _) (Ret.decodeM _) fun x hx => ?_
    exact Pres.bind (Pres.ite (Pres.bind (Pres.world _) fun _ => Pres.pure _) (Pres.pure _)) fun _ =>
      Pres.bind (Pres.storeRd _ _ hx _ _) fun _ => Pres.pure _
theorem Bl.invokeM (a v i isz o osz : Nat) (s : Bool) : Bl (invokeM S P a v i isz o osz s) := by
  unfold OutlineEnvProof.invokeM; blind

theorem Pres.callB (vs : List Word) : Pres (callB S P vs) := by
  unfold OutlineEnvProof.callB
  exact Pres.bind Pres.forgetCaller fun _ => Pres.ite
    (Pres.bind Pres.requireNotStatic fun _ => Pres.bind (Pres.world _) fun _ => Pres.ite
      (Pres.bind (Pres.expandIO _ _ _ _ _) fun _ => Pres.bind (Pres.setRd _ Bytes.empty_canon) fun _ => Pres.pure _)
      (Pres.bind Pres.frame fun _ => Pres.invokeM _ _ _ _ _ _ _ _ _))
    (Pres.bind Pres.frame fun _ => Pres.invokeM _ _ _ _ _ _ _ _ _)
theorem Bl.callB (vs : List Word) : Bl (callB S P vs) := by
  unfold OutlineEnvProof.callB
  exact Bl.bind Bl.forgetCaller fun _ => Bl.ite
    (Bl.bind Bl.requireNotStatic fun _ => Bl.bind (Bl.world _) fun _ => Bl.ite
      (Bl.bind (Bl.expandIO _ _ _ _ _) fun _ => Bl.bind (Bl.setRd _) fun _ => Bl.pure _)
      (Bl.bind Bl.frame fun _ => Bl.invokeM _ _ _ _ _ _ _ _ _))
    (Bl.bind Bl.frame fun _ => Bl.invokeM _ _ _ _ _ _ _ _ _)

theorem Pres.staticcallB (vs : List Word) : Pres (staticcallB S P vs) :=
  Pres.bind Pres.forgetCaller fun _ => Pres.invokeM _ _ _ _ _ _ _ _ _
theorem Bl.staticcallB (vs : List Word) : Bl (staticcallB S P vs) :=
  Bl.bind Bl.forgetCaller fun _ => Bl.invokeM _ _ _ _ _ _ _ _ _

theorem Pres.runDelegate (cls owner : Nat) (input : Bytes) (o osz : Nat) :
    Pres (runDelegate S P cls owner input o osz) := by unfold OutlineEnvProof.runDelegate; pres
theorem Bl.runDelegate (cls owner : Nat) (input : Bytes) (o osz : Nat) :
    Bl (runDelegate S P cls owner input o osz) := by unfold OutlineEnvProof.runDelegate; blind

theorem Pres.delegatecallB (vs : List Word) : Pres (delegatecallB S P vs) := by
  unfold OutlineEnvProof.delegatecallB
  repeat' (first
      | exact Pres.runDelegate _ _ _ _ _ _ _
      | exact Pres.precompileRun _ _ _ _ _ _
      | exact Pres.expandIO _ _ _ _ _
      | exact Pres.ctxRead _ _ _
      | exact Pres.pure _
      | exact Pres.world _
      | exact Pres.setRd _ Bytes.empty_canon
      | exact Pres.forgetCaller
      | apply Pres.bind
      | apply Pres.ite
      | intro _)
theorem Bl.delegatecallB (vs : List Word) : Bl (delegatecallB S P vs) := by
  unfold OutlineEnvProof.delegatecallB
  repeat' (first
      | exact Bl.runDelegate _ _ _ _ _ _ _
      | exact Bl.precompileRun _ _ _ _ _ _
      | exact Bl.expandIO _ _ _ _ _
      | exact Bl.ctxRead _ _ _
      | exact Bl.pure _
      | exact Bl.world _
      | exact Bl.setRd _
      | exact Bl.forgetCaller
      | apply Bl.bind
      | apply Bl.ite
      | intro _)

theorem Pres.revertData (p : Felts) : Pres (revertData p : RtM W Bytes) := by
  unfold OutlineEnvProof.revertData; exact Pres.ite (Pres.optM _ _) (Pres.pure _)
theorem Bl.revertData (p : Felts) : Bl (revertData p : RtM W Bytes) := by
  unfold OutlineEnvProof.revertData; exact Bl.ite (Bl.optM _ _) (Bl.pure _)
theorem Ret.revertData (p : Felts) : Ret (revertData p : RtM W Bytes) Bytes.Canon := by
  unfold OutlineEnvProof.revertData
  exact Ret.ite (Ret.optM _ _ fun _ h => fromFeltsPrefix_canon h) (Ret.pure _ Bytes.empty_canon)

theorem Pres.createEnd (res : Except Felts (List Nat)) : Pres (createEnd S res) := by
  unfold OutlineEnvProof.createEnd
  split
  · pres
  · exact Pres.bind (Pres.world _) fun _ => Pres.bindQ (Pres.revertData _) (Ret.revertData _) fun d hd =>
      Pres.bind (Pres.setRd d hd) fun _ => Pres.pure _
theorem Bl.createEnd (res : Except Felts (List Nat)) : Bl (createEnd S res) := by
  unfold OutlineEnvProof.createEnd
  split
  · blind
  · exact Bl.bind (Bl.world _) fun _ => Bl.bind (Bl.revertData _) fun _ => Bl.bind (Bl.setRd _) fun _ => Bl.pure _

theorem Pres.deployRest (hg : ∀ s o l, K.grow s o l = expandSize s o l) (name codeLen p n : Nat)
    (salt : Option Nat) : Pres (deployRest S P K name codeLen p n salt) := by
  unfold OutlineEnvProof.deployRest
  refine Pres.bind ?_ fun _ => ?_
  · split
    · exact Pres.pure _
    · exact Pres.bind (Pres.keccakM hg _ _ _) fun _ => Pres.bind (Pres.world _) fun _ => Pres.pure _
  · repeat' (first
      | exact Pres.createEnd _ _
      | exact Pres.ctxRead _ _ _
      | exact Pres.worldR _
      | exact Pres.off32 _ _
      | exact Pres.expandM _ _ _
      | exact Pres.pure _
      | exact Pres.panic _
      | apply Pres.bind
      | apply Pres.ite
      | intro _)

theorem SimM.deployRest (hHk : Function.Injective K.Hk) (hg : ∀ s o l, K.grow s o l = expandSize s o l)
    (name codeLen p n : Nat) (salt : Option Nat) : SimM K (deployRest S P K name codeLen p n salt) := by
  unfold OutlineEnvProof.deployRest
  refine SimM.bind ?_ fun _ => ?_
  · split
    · exact SimM.of (Pres.pure _) (Bl.pure _)
    · exact SimM.bind (SimM.keccakM hHk hg _ _ _) fun _ =>
        SimM.of (Pres.bind (Pres.world _) fun _ => Pres.pure _) (Bl.bind (Bl.world _) fun _ => Bl.pure _)
  · refine SimM.of ?_ ?_
    · repeat' (first
        | exact Pres.createEnd _ _
        | exact Pres.ctxRead _ _ _
        | exact Pres.worldR _
        | exact Pres.off32 _ _
        | exact Pres.expandM _ _ _
        | exact Pres.pure _
        | exact Pres.panic _
        | apply Pres.bind
        | apply Pres.ite
        | intro _)
    · repeat' (first
        | exact Bl.createEnd _ _
        | exact Bl.ctxRead _ _ _
        | exact Bl.worldR _
        | exact Bl.off32 _ _
        | exact Bl.expandM _ _ _
        | exact Bl.pure _
        | exact Bl.panic _
        | apply Bl.bind
        | apply Bl.ite
        | intro _)

theorem Bl.deployRest (name codeLen p n : Nat) : Bl (deployRest S P K name codeLen p n none) := by
  unfold OutlineEnvProof.deployRest
  refine Bl.bind (Bl.pure _) fun _ => ?_
  repeat' (first
      | exact Bl.createEnd _ _
      | exact Bl.ctxRead _ _ _
      | exact Bl.worldR _
      | exact Bl.off32 _ _
      | exact Bl.expandM _ _ _
      | exact Bl.pure _
      | exact Bl.panic _
      | apply Bl.bind
      | apply Bl.ite
      | intro _)

/-- The frame steps of `deploy` before `deployRest`. -/
theorem deployB_eq (salt : Option Nat) (vs : List Word) : deployB S P K salt vs =
    (do
      forgetCaller
      requireNotStatic
      let f ← frame
      if f.child = 0 then panic [sstr "hd: create of unknown object"] else do
        setChild 0 0
        if wd vs 2 < f.childLen then panic [sstr "hd: init code too short"] else
        if wd vs 0 ≠ 0 then do
          let b ← world (S "rt::value::balance_of:self" [])
          if u256 b < wd vs 0 then do
            setRd Bytes.empty
            pure [0]
          else do
            let _ ← world (S "rt::create::deploy:fund_create" [wd vs 0])
            deployRest S P K f.child f.childLen (wd vs 1) (wd vs 2) salt
        else deployRest S P K f.child f.childLen (wd vs 1) (wd vs 2) salt) := rfl

/-- `deploy` keeps the invariants: `set_child(0, 0)` keeps the u32 child length. -/
theorem Pres.deployB (hg : ∀ s o l, K.grow s o l = expandSize s o l) (salt : Option Nat) (vs : List Word) :
    Pres (deployB S P K salt vs) := by
  rw [deployB_eq]
  repeat' (first
      | exact Pres.deployRest _ _ _ hg _ _ _ _ _
      | exact Pres.setChild _ _ (by decide)
      | exact Pres.pure _
      | exact Pres.panic _
      | exact Pres.frame
      | exact Pres.world _
      | exact Pres.setRd _ Bytes.empty_canon
      | exact Pres.forgetCaller
      | exact Pres.requireNotStatic
      | apply Pres.bind
      | apply Pres.ite
      | intro _)

theorem SimM.deployB (hHk : Function.Injective K.Hk) (hg : ∀ s o l, K.grow s o l = expandSize s o l)
    (salt : Option Nat) (vs : List Word) : SimM K (deployB S P K salt vs) := by
  rw [deployB_eq]
  repeat' (first
      | exact SimM.deployRest _ _ _ hHk hg _ _ _ _ _
      | exact SimM.of (Pres.setChild _ _ (by decide)) (Bl.setChild _ _)
      | exact SimM.of (Pres.pure _) (Bl.pure _)
      | exact SimM.of (Pres.panic _) (Bl.panic _)
      | exact SimM.of Pres.frame Bl.frame
      | exact SimM.of (Pres.world _) (Bl.world _)
      | exact SimM.of (Pres.setRd _ Bytes.empty_canon) (Bl.setRd _)
      | exact SimM.of Pres.forgetCaller Bl.forgetCaller
      | exact SimM.of Pres.requireNotStatic Bl.requireNotStatic
      | apply SimM.bind
      | apply SimM.ite
      | intro _)

theorem Bl.deployB_none (vs : List Word) : Bl (deployB S P K none vs) := by
  rw [deployB_eq]
  repeat' (first
      | exact Bl.deployRest _ _ _ _ _ _ _
      | exact Bl.setChild _ _
      | exact Bl.pure _
      | exact Bl.panic _
      | exact Bl.frame
      | exact Bl.world _
      | exact Bl.setRd _
      | exact Bl.forgetCaller
      | exact Bl.requireNotStatic
      | apply Bl.bind
      | apply Bl.ite
      | intro _)

theorem Pres.slotHashB (on : Bool) (vs : List Word) : Pres (slotHashB S P on vs) := by
  unfold OutlineEnvProof.slotHashB
  exact Pres.bind (Pres.off32 _ _) fun _ => Pres.bind (Pres.off32 _ _) fun _ => Pres.bind
    (Pres.ite (Pres.bind (Pres.chunksM _ _ _) fun _ => Pres.world _)
      (Pres.ite (Pres.bind (Pres.chunksM _ _ _) fun _ => Pres.world _) (Pres.bind (Pres.readM _ _ _) fun _ => Pres.world _)))
    fun _ => Pres.bind (Pres.ite (Pres.bind (Pres.readM _ _ _) fun _ => Pres.bind (Pres.world _) fun _ => Pres.pure _)
      (Pres.pure _)) fun _ => Pres.pure _
theorem Bl.slotHashB (on : Bool) (vs : List Word) : Bl (slotHashB S P on vs) := by
  unfold OutlineEnvProof.slotHashB
  exact Bl.bind (Bl.off32 _ _) fun _ => Bl.bind (Bl.off32 _ _) fun _ => Bl.bind
    (Bl.ite (Bl.bind (Bl.chunksM _ _ _) fun _ => Bl.world _)
      (Bl.ite (Bl.bind (Bl.chunksM _ _ _) fun _ => Bl.world _) (Bl.bind (Bl.readM _ _ _) fun _ => Bl.world _)))
    fun _ => Bl.bind (Bl.ite (Bl.bind (Bl.readM _ _ _) fun _ => Bl.bind (Bl.world _) fun _ => Bl.pure _)
      (Bl.pure _)) fun _ => Bl.pure _

theorem Pres.prepareB (name : Nat) (code : Bytes) (hc : code.Canon) (vs : List Word) :
    Pres (prepareB P name code vs : RtM W (List Word)) := by
  have hl : code.len < 2 ^ 32 := hc.1
  unfold OutlineEnvProof.prepareB; pres
theorem Bl.prepareB (name : Nat) (code : Bytes) (vs : List Word) : Bl (prepareB P name code vs : RtM W (List Word)) := by
  unfold OutlineEnvProof.prepareB; blind

end proofs

/-! ## The table of every builtin the lowering accepts -/

section table
variable {W α : Type} (K : Kec α)

/-- **A computation that keeps the frame invariants and simulates itself
across sound caches is a good builtin.** -/
theorem goodR_ofM (n : Nat) (body : List Word → RtM W (List Word)) (hp : ∀ vs, Pres (body vs))
    (hs : ∀ vs, SimM K (body vs)) : GoodR K (lift (ofM n body)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold lift ofM at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      have := hp vs st hi
      revert this
      cases body vs st with
      | ok x => obtain ⟨s, ws⟩ := x; intro this; exact ⟨this.1, trivial⟩
      | error x => obtain ⟨s, hh⟩ := x; intro this; exact ⟨this.1, this.2 s hh rfl⟩
    · cases h
  · intro vs st r _ h
    unfold lift ofM at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      cases body vs st with
      | ok x =>
        obtain ⟨s, ws⟩ := x
        intro w hw
        simp only [List.mem_map] at hw
        obtain ⟨a, _, rfl⟩ := hw
        exact Nat.mod_lt _ (by decide)
      | error x => obtain ⟨s, hh⟩ := x; exact trivial
    · cases h
  · intro vs st st' r _ hr h
    unfold lift ofM at h ⊢; split at h
    · rename_i hl
      simp only [Option.some.injEq] at h; subst h
      refine ⟨toRes (body vs st'), by rw [if_pos hl], ?_⟩
      have := hs vs st st' hr
      revert this
      cases body vs st with
      | ok x =>
        obtain ⟨s, ws⟩ := x
        cases body vs st' with
        | ok x' => obtain ⟨s', ws'⟩ := x'; rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
        | error x' => obtain ⟨s', h'⟩ := x'; intro h; exact h.elim
      | error x =>
        obtain ⟨s, hh⟩ := x
        cases body vs st' with
        | ok x' => obtain ⟨s', ws'⟩ := x'; intro h; exact h.elim
        | error x' => obtain ⟨s', h'⟩ := x'; intro h; exact h
    · cases h

theorem goodR_of (n : Nat) (body : List Word → RtM W (List Word)) (hp : ∀ vs, Pres (body vs))
    (hb : ∀ vs, Bl (body vs)) : GoodR K (lift (ofM n body)) :=
  goodR_ofM K n body hp fun vs => SimM.of (hp vs) (hb vs)

theorem goodR_and {c : Prop} {R : RB W} (h : c → GoodR K R) : GoodR K (fun vs st r => c ∧ R vs st r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro vs st r hv ⟨hc, h'⟩ hi; exact (h hc).mono vs st r hv h' hi
  · rintro vs st r hv ⟨hc, h'⟩; exact (h hc).bnd vs st r hv h'
  · rintro vs st st' r hv hr ⟨hc, h'⟩
    obtain ⟨r', a, b⟩ := (h hc).sim vs st st' r hv hr h'
    exact ⟨r', ⟨hc, a⟩, b⟩

variable (P : Panics)

/-- `datacopy(t, f, s)`: `codecopy` (lower.rs, an argument that is not a
nested creation object), or `create::prepare` of a child whose creation
code (generated `children::code`, zero-padded u128 chunks) is canonical. -/
def datacopyR : RB W := fun vs st r =>
  lift (copyR P Frame.code) vs st r ∨ ∃ c : Nat × Bytes, c.2.Canon ∧ lift (ofM 3 (prepareB P c.1 c.2)) vs st r

/-- `datasize(x)`: `rt::ctx::datasize()` (0), or the u32 length of a child's
creation code. -/
def datasizeR : RB W := fun vs st r => ∃ l : Nat, l < 2 ^ 32 ∧ lift (ofM 1 fun _ => (pure [l] : RtM W (List Word))) vs st r

def pureEntry (x : Name × Nat × (List Word → List Word)) : Name × RB W :=
  (x.1, lift (ofM x.2.1 fun vs => pure (x.2.2 vs)))

def constEntry (x : Name × Nat × Nat) : Name × RB W :=
  (x.1, lift (ofM x.2.1 fun _ => pure [x.2.2]))

def envEntry (S : Sn W) (x : Name × Nat × String) : Name × RB W :=
  (x.1, lift (ofM x.2.1 (stepB S x.2.2)))

/-- The builtins with their own transcription. -/
def custom (S : Sn W) (on : Bool) : List (Name × RB W) :=
  [("caller", lift (ofM 0 (callerB S))), ("loadimmutable", lift (ofM 1 (loadimmB S))),
   ("setimmutable", lift (ofM 3 (setimmB S))), ("sstore", lift (ofM 2 (storeB S "rt::env::sstore"))),
   ("tstore", lift (ofM 2 (storeB S "rt::env::tstore"))), ("log0", lift (ofM 2 (logB S P))),
   ("log1", lift (ofM 3 (logB S P))), ("log2", lift (ofM 4 (logB S P))), ("log3", lift (ofM 5 (logB S P))),
   ("log4", lift (ofM 6 (logB S P))), ("selfdestruct", lift (ofM 1 (selfdestructB S))),
   ("call", lift (ofM 7 (callB S P))), ("staticcall", lift (ofM 6 (staticcallB S P))),
   ("delegatecall", lift (ofM 6 (delegatecallB S P))), ("create", lift (ofM 3 (deployB S P K none))),
   ("create2", lift (ofM 4 fun vs => deployB S P K (some (wd vs 3)) vs)),
   ("hd.slot_hash", lift (ofM 2 (slotHashB S P on))), ("datacopy", datacopyR P), ("datasize", datasizeR)]

/-- Every builtin the lowering accepts (lower.rs `call`), by Yul name: the
frame builtins of OutlineRt.lean, the word builtins, the constants, the
one-step environment queries and the rest. -/
def full (S : Sn W) (on : Bool) : List (Name × RB W) :=
  (OutlineRtProof.table K P).map (fun x => (x.1, lift x.2)) ++ pureFns.map pureEntry ++
    constFns.map constEntry ++ envFns.map (envEntry S) ++ custom K P S on

/-- **Every builtin keeps the frame invariants, returns 256-bit words and
behaves the same from frames that differ only in sound keccak caches**,
for every Starknet `S`. -/
theorem full_good (S : Sn W) (on : Bool) (hHk : Function.Injective K.Hk)
    (hg : ∀ s o l, K.grow s o l = expandSize s o l) : ∀ x ∈ full K P S on, GoodR K x.2 := by
  intro x hx
  simp only [full, List.mem_append, List.mem_map] at hx
  rcases hx with (((⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩) | hx
  · exact goodR_lift K hHk (table_good K P hg y.1 y.2 hy)
  · exact goodR_of K _ _ (fun _ => Pres.pure _) (fun _ => Bl.pure _)
  · exact goodR_of K _ _ (fun _ => Pres.pure _) (fun _ => Bl.pure _)
  · exact goodR_of K _ _ (fun _ => Pres.stepB _ _ _) (fun _ => Bl.stepB _ _ _)
  simp only [custom, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact goodR_of K _ _ (Pres.callerB S) (Bl.callerB S)
  · exact goodR_of K _ _ (Pres.loadimmB S) (Bl.loadimmB S)
  · exact goodR_of K _ _ (Pres.setimmB S) (Bl.setimmB S)
  · exact goodR_of K _ _ (Pres.storeB S _) (Bl.storeB S _)
  · exact goodR_of K _ _ (Pres.storeB S _) (Bl.storeB S _)
  · exact goodR_of K _ _ (Pres.logB S P) (Bl.logB S P)
  · exact goodR_of K _ _ (Pres.logB S P) (Bl.logB S P)
  · exact goodR_of K _ _ (Pres.logB S P) (Bl.logB S P)
  · exact goodR_of K _ _ (Pres.logB S P) (Bl.logB S P)
  · exact goodR_of K _ _ (Pres.logB S P) (Bl.logB S P)
  · exact goodR_of K _ _ (Pres.selfdestructB S) (Bl.selfdestructB S)
  · exact goodR_of K _ _ (Pres.callB S P) (Bl.callB S P)
  · exact goodR_of K _ _ (Pres.staticcallB S P) (Bl.staticcallB S P)
  · exact goodR_of K _ _ (Pres.delegatecallB S P) (Bl.delegatecallB S P)
  · exact goodR_of K _ _ (Pres.deployB S P K hg none) (Bl.deployB_none S P K)
  · exact goodR_ofM K _ _ (fun vs => Pres.deployB S P K hg _ vs) (fun vs => SimM.deployB S P K hHk hg _ vs)
  · exact goodR_of K _ _ (Pres.slotHashB S P on) (Bl.slotHashB S P on)
  · exact goodR_or K (goodR_lift K hHk (good_copy K P "codecopy" _ (fun fr h => h.2.2.1)))
      (goodR_ex K fun c => goodR_and K fun hc => goodR_of K _ _ (Pres.prepareB P c.1 c.2 hc) (Bl.prepareB P c.1 c.2))
  · exact goodR_ex K fun l => goodR_and K fun _ => goodR_of K _ _ (fun _ => Pres.pure _) (fun _ => Bl.pure _)

end table

/-! ## Outlining, with A-OUTLINE-RT proved -/

section main
variable {E W α : Type} (K : Kec α) (M : Model E W) (P : Panics) (S : Sn W) (on : Bool)

/-- The hypotheses of `outline_correct` with A-OUTLINE-RT discharged:
every builtin the lowering accepts is its transcription (`hT`, on 256-bit
arguments, for some Starknet `S` and slot trace flag `on`; differentially
checked against the Cairo runtime), and the lowering accepts no other
builtin (`hNone`: lower.rs `call` bails on every other name). -/
structure HypsEnv (e : E) : Prop where
  hHk : Function.Injective K.Hk
  /-- keccak256's memory read grows msize as `expand` does. -/
  hGrow : ∀ s o l, K.grow s o l = expandSize s o l
  hT : ∀ f R, (f, R) ∈ full K P S on → ∀ vs st r, M.B e f vs st r ↔ (WsB vs ∧ R vs st r)
  hNone : ∀ f vs st r, f ∉ (full K P S on).map Prod.fst → ¬ M.B e f vs st r
  hfs : ∀ f fd, M.fs f = some fd → FunOK fd
  hid : ∀ c f k id, M.stub c f = some (k, id) → ∃ fd, M.fs f = some fd ∧ M.ids k id = some fd
  hout : ∀ c f k id, M.stub c f = some (k, id) → M.outIdx (M.hashOf k) = some k

variable {K M P S on}

/-- `HypsEnv` gives `Hyps`. -/
theorem hyps_env {e : E} (H : HypsEnv K M P S on e) : Hyps K M e := by
  have good := full_good K P S on H.hHk H.hGrow
  have look : ∀ f vs st r, M.B e f vs st r → ∃ R, (f, R) ∈ full K P S on ∧ WsB vs ∧ R vs st r := by
    intro f vs st r hb
    by_cases hf : f ∈ (full K P S on).map Prod.fst
    · obtain ⟨⟨f', R⟩, hm, rfl⟩ := List.mem_map.mp hf
      exact ⟨R, hm, (H.hT _ R hm vs st r).mp hb⟩
    · exact absurd hb (H.hNone f vs st r hf)
  refine ⟨H.hHk, ?_, ?_, ?_, H.hfs, H.hid, H.hout⟩
  · intro f vs st r hi hb
    obtain ⟨R, hm, hw, h⟩ := look f vs st r hb
    exact (good _ hm).mono vs st r hw h hi
  · intro f vs st r hw hb
    obtain ⟨R, hm, _, h⟩ := look f vs st r hb
    exact (good _ hm).bnd vs st r hw h
  · intro f vs st st' r hr hb
    obtain ⟨R, hm, hw, h⟩ := look f vs st r hb
    obtain ⟨r', h1, h2⟩ := (good _ hm).sim vs st st' r hw hr h
    exact ⟨r', (H.hT f R hm vs st' r').mpr ⟨hw, h1⟩, h2⟩

/-- **Outlining preserves behaviour, with A-OUTLINE-RT proved**:
`OutlineProof.outline_correct` with the runtime invariants proved for every
builtin the lowering accepts, from its transcription. -/
theorem outline_correct_env {e : E} (H : HypsEnv K M P S on e) (n c : Nat) {y : Name → Word} {st : Ctx W}
    {s : Stmt} (hs : sOK s) (hy : EnvB y) (hst : CtxInv st) (hk : KeccakProof.Sound K.Hk K.Kk st.kc) :
    (∀ o, ExecY (ProgY (M.B e) M.fs n) y st s o →
      ∃ o', ExecY (ProgO M n e c) y st s o' ∧ OR (Rk K) (HRk K M) o o') ∧
    (∀ o', ExecY (ProgO M n e c) y st s o' →
      ∃ o, ExecY (ProgY (M.B e) M.fs n) y st s o ∧ OR (Rk K) (HRk K M) o o') :=
  outline_correct (hyps_env H) n c hs hy hst hk

end main

end Hyperdrive.OutlineEnvProof
