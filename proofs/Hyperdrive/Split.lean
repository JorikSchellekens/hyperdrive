import Hyperdrive.Functions
import Hyperdrive.LibCall
import Hyperdrive.SplitSel

/-
Class splitting (crates/hd-lower/src/split.rs, contract.rs `router` and
`split_classes`, runtime/rt/entry.cairo `dispatch_value`, `run_part`,
`run_ctor_part`; compaction: crates/hyperdrive/src/cmd/build.rs `Merge`).

A contract too large for one class is split by function selector. Each
class gets solc's runtime object with the dispatcher cases it does not
serve replaced by `invalid()` (`pruneS`); the main class computes the
dispatcher value from the calldata (`dispatch`) and sends a call whose
selector belongs to part k to that class by library call (LibCall.lean),
with the calldata, value, static flag and code owner serialized; the part
runs the same frame and returns its result, or panics with its data.

Proved here:
  - `prune_iff`: if every dispatcher switch evaluates to s0 and the case s0
    selects is kept (and the default is kept, or the switch has a case for
    s0), pruning changes no execution, in either direction (`prune_iffR`:
    only the switches the execution reaches need to);
  - `sel_correct` (SplitSel.lean): every switch expression split.rs `Defs`
    recognises, through variables, constants and one-line functions, that the
    top-level code's execution reaches evaluates to shr(224, calldataload(0))
    = `dispatch_value(calldata)` (`dispatch_eq`); `sel_value` / `dispatch_sel`:
    the same for the written-out forms, in any environment;
  - `routes_eq_route`: the router's first match is split.rs's selector map,
    so a call reaches the class whose case was kept;
  - `Plan.classNames_*`: `part_index`, `ctor_index` and `outline_index` name
    the right class, and no two indices name the same one;
  - `merge_wf`: every merge compaction proposes keeps the plan well formed;
  - `split_correct`: the split contract's `__hd_exec` and the unsplit one
    have the same outcomes on any input; `ctor_correct`: the same for the
    constructor moved to its own class or to a part.
What stays assumed (named in ASSUMPTIONS.md):
  - A-SPLIT-HASH: the class hashes embedded in the main class name the
    classes hyperdrive compiled for the plan (`hdecl`): class hashing and
    declaration are outside the model;
  - the Starknet OS's library call (LibCall.lean: LC-CONTEXT, LC-RESULT,
    LC-PANIC).
-/

namespace Hyperdrive.SplitProof

open Hyperdrive

variable {St H : Type}

/-! ## Pruning (split.rs `prune`) -/

/-- `invalid()`, the body of a pruned case. -/
def invalidB : List Stmt := [.expr (.call "invalid" [])]

mutual
/-- `prune(runtime, keep)`: in every switch on the dispatcher value
(`isSel`, split.rs `Defs::is_selector`), the bodies of the cases `keep`
rejects become `invalid()` (`none` is the default). Every block is visited;
function bodies are not (in this model they are not statements). -/
def pruneS (isSel : Expr → Bool) (keep : Option Word → Bool) : Stmt → Stmt
  | .block ss => .block (pruneL isSel keep ss)
  | .letv xs e => .letv xs e
  | .assign xs e => .assign xs e
  | .expr e => .expr e
  | .if_ c b => .if_ c (pruneL isSel keep b)
  | .switch e cs d => .switch e (pruneC isSel keep (isSel e) cs) (pruneO isSel keep (isSel e) d)
  | .for_ i c p b => .for_ (pruneL isSel keep i) c (pruneL isSel keep p) (pruneL isSel keep b)
  | .loop_ c p b => .loop_ c (pruneL isSel keep p) (pruneL isSel keep b)
  | .brk => .brk
  | .cont => .cont
  | .leave => .leave
def pruneL (isSel : Expr → Bool) (keep : Option Word → Bool) : List Stmt → List Stmt
  | [] => []
  | s :: ss => pruneS isSel keep s :: pruneL isSel keep ss
def pruneC (isSel : Expr → Bool) (keep : Option Word → Bool) (sel : Bool) :
    List (Word × List Stmt) → List (Word × List Stmt)
  | [] => []
  | (u, b) :: cs => (u, if sel && !keep (some u) then invalidB else pruneL isSel keep b) :: pruneC isSel keep sel cs
def pruneO (isSel : Expr → Bool) (keep : Option Word → Bool) (sel : Bool) : Option (List Stmt) → Option (List Stmt)
  | none => none
  | some b => some (if sel && !keep none then invalidB else pruneL isSel keep b)
end

mutual
/-- Every dispatcher switch has a case for selector `s0`. -/
def hasS (isSel : Expr → Bool) (s0 : Word) : Stmt → Bool
  | .block ss => hasL isSel s0 ss
  | .if_ _ b => hasL isSel s0 b
  | .switch e cs d => (!isSel e || cs.any (fun c => c.1 == s0)) && hasC isSel s0 cs && hasO isSel s0 d
  | .for_ i _ p b => hasL isSel s0 i && hasL isSel s0 p && hasL isSel s0 b
  | .loop_ _ p b => hasL isSel s0 p && hasL isSel s0 b
  | .letv .. | .assign .. | .expr .. | .brk | .cont | .leave => true
def hasL (isSel : Expr → Bool) (s0 : Word) : List Stmt → Bool
  | [] => true
  | s :: ss => hasS isSel s0 s && hasL isSel s0 ss
def hasC (isSel : Expr → Bool) (s0 : Word) : List (Word × List Stmt) → Bool
  | [] => true
  | (_, b) :: cs => hasL isSel s0 b && hasC isSel s0 cs
def hasO (isSel : Expr → Bool) (s0 : Word) : Option (List Stmt) → Bool
  | none => true
  | some b => hasL isSel s0 b
end

theorem select_prune (isSel : Expr → Bool) (keep : Option Word → Bool) (sel : Bool) (v : Word) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)),
      (sel = true → keep (some v) = true ∧ (keep none = true ∨ cs.any (fun c => c.1 == v) = true)) →
      select v (pruneC isSel keep sel cs) (pruneO isSel keep sel d) = (select v cs d).map (pruneL isSel keep)
  | [], d, hc => by
    cases d with
    | none => rfl
    | some b =>
      simp only [pruneC, pruneO, select, Option.map_some]
      cases sel
      · rfl
      · have := (hc rfl).2; simp at this; simp [this]
  | (u, b) :: cs, d, hc => by
    simp only [pruneC, select]
    by_cases e : u = v
    · subst e
      simp only [↓reduceIte, Option.map_some, Option.some.injEq]
      cases sel
      · rfl
      · simp [(hc rfl).1]
    · simp only [e, ↓reduceIte]
      apply select_prune isSel keep sel v cs d
      intro hs
      obtain ⟨h1, h2⟩ := hc hs
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; simpa [e] using h2

theorem select_has (isSel : Expr → Bool) (s0 v : Word) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)) (b : List Stmt),
      hasC isSel s0 cs = true → hasO isSel s0 d = true → select v cs d = some b → hasL isSel s0 b = true
  | [], d, b, _, hd, hs => by
    cases d with
    | none => simp [select] at hs
    | some d => simp only [select, Option.some.injEq] at hs; subst hs; simpa [hasO] using hd
  | (u, b') :: cs, d, b, hc, hd, hs => by
    simp only [hasC, Bool.and_eq_true] at hc
    simp only [select] at hs
    split at hs
    · cases hs; exact hc.1
    · exact select_has isSel s0 v cs d b hc.2 hd hs

theorem select_none_prune (isSel : Expr → Bool) (keep : Option Word → Bool) (sel : Bool) (v : Word) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)),
      select v cs d = none ↔ select v (pruneC isSel keep sel cs) (pruneO isSel keep sel d) = none
  | [], d => by cases d <;> simp [select, pruneC, pruneO]
  | (u, b) :: cs, d => by
    simp only [pruneC, select]
    split
    · simp
    · exact select_none_prune isSel keep sel v cs d

/-! ### Inversion of pruning -/

section inv
variable {isSel : Expr → Bool} {keep : Option Word → Bool}

theorem inv_block {s : Stmt} {ss' : List Stmt} (h : pruneS isSel keep s = .block ss') :
    ∃ ss, s = .block ss ∧ ss' = pruneL isSel keep ss := by
  cases s <;> simp [pruneS] at h ⊢; exact h.symm

theorem inv_nil {l : List Stmt} (h : pruneL isSel keep l = []) : l = [] := by
  cases l <;> simp [pruneL] at h ⊢

theorem inv_cons {l : List Stmt} {s' : Stmt} {ss' : List Stmt} (h : pruneL isSel keep l = s' :: ss') :
    ∃ s ss, l = s :: ss ∧ s' = pruneS isSel keep s ∧ ss' = pruneL isSel keep ss := by
  cases l with
  | nil => simp [pruneL] at h
  | cons s ss => simp only [pruneL, List.cons.injEq] at h; exact ⟨s, ss, rfl, h.1.symm, h.2.symm⟩

theorem inv_letv {s : Stmt} {xs : List Name} {e : Option Expr} (h : pruneS isSel keep s = .letv xs e) :
    s = .letv xs e := by
  cases s <;> simp [pruneS] at h ⊢; exact h

theorem inv_assign {s : Stmt} {xs : List Name} {e : Expr} (h : pruneS isSel keep s = .assign xs e) :
    s = .assign xs e := by
  cases s <;> simp [pruneS] at h ⊢; exact h

theorem inv_expr {s : Stmt} {e : Expr} (h : pruneS isSel keep s = .expr e) : s = .expr e := by
  cases s <;> simp [pruneS] at h ⊢; exact h

theorem inv_if {s : Stmt} {c : Expr} {b' : List Stmt} (h : pruneS isSel keep s = .if_ c b') :
    ∃ b, s = .if_ c b ∧ b' = pruneL isSel keep b := by
  cases s with
  | if_ c0 b0 => simp only [pruneS, Stmt.if_.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨b0, rfl, rfl⟩
  | _ => simp [pruneS] at h

theorem inv_switch {s : Stmt} {e : Expr} {cs' : List (Word × List Stmt)} {d' : Option (List Stmt)}
    (h : pruneS isSel keep s = .switch e cs' d') :
    ∃ cs d, s = .switch e cs d ∧ cs' = pruneC isSel keep (isSel e) cs ∧ d' = pruneO isSel keep (isSel e) d := by
  cases s with
  | switch e0 cs0 d0 =>
    simp only [pruneS, Stmt.switch.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨cs0, d0, rfl, rfl, rfl⟩
  | _ => simp [pruneS] at h

theorem inv_for {s : Stmt} {i' : List Stmt} {c : Expr} {p' b' : List Stmt}
    (h : pruneS isSel keep s = .for_ i' c p' b') :
    ∃ i p b, s = .for_ i c p b ∧ i' = pruneL isSel keep i ∧ p' = pruneL isSel keep p ∧ b' = pruneL isSel keep b := by
  cases s with
  | for_ i0 c0 p0 b0 =>
    simp only [pruneS, Stmt.for_.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨i0, p0, b0, rfl, rfl, rfl, rfl⟩
  | _ => simp [pruneS] at h

theorem inv_loop {s : Stmt} {c : Expr} {p' b' : List Stmt} (h : pruneS isSel keep s = .loop_ c p' b') :
    ∃ p b, s = .loop_ c p b ∧ p' = pruneL isSel keep p ∧ b' = pruneL isSel keep b := by
  cases s with
  | loop_ c0 p0 b0 =>
    simp only [pruneS, Stmt.loop_.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨p0, b0, rfl, rfl, rfl⟩
  | _ => simp [pruneS] at h

theorem inv_brk {s : Stmt} (h : pruneS isSel keep s = .brk) : s = .brk := by cases s <;> simp [pruneS] at h ⊢
theorem inv_cont {s : Stmt} (h : pruneS isSel keep s = .cont) : s = .cont := by cases s <;> simp [pruneS] at h ⊢
theorem inv_leave {s : Stmt} (h : pruneS isSel keep s = .leave) : s = .leave := by cases s <;> simp [pruneS] at h ⊢

end inv

/-! ### Pruning keeps every execution -/

/-- A statement whose pruned bodies the run for selector s0 cannot reach:
the default is kept, or every dispatcher switch has a case for s0. -/
def G (isSel : Expr → Bool) (keep : Option Word → Bool) (s0 : Word) (s : Stmt) : Prop :=
  keep none = true ∨ hasS isSel s0 s = true

section prune
variable {O : Oracle St H} {isSel : Expr → Bool} {keep : Option Word → Bool} {s0 : Word}

theorem or_and2 {k a b : Prop} (h : k ∨ (a ∧ b)) : (k ∨ a) ∧ (k ∨ b) := by
  rcases h with h | ⟨h1, h2⟩
  · exact ⟨Or.inl h, Or.inl h⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩

theorem g_block_cons {s : Stmt} {ss : List Stmt} (h : G isSel keep s0 (.block (s :: ss))) :
    G isSel keep s0 s ∧ G isSel keep s0 (.block ss) := by
  unfold G at *; simp only [hasS, hasL, Bool.and_eq_true] at h ⊢; exact or_and2 h

theorem g_if {c : Expr} {b : List Stmt} (h : G isSel keep s0 (.if_ c b)) : G isSel keep s0 (.block b) := by
  unfold G at *; simpa [hasS] using h

theorem g_for {i : List Stmt} {c : Expr} {p b : List Stmt} (h : G isSel keep s0 (.for_ i c p b)) :
    G isSel keep s0 (.block i) ∧ G isSel keep s0 (.loop_ c p b) := by
  unfold G at *; simp only [hasS, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨Or.inl h, Or.inl h⟩
  · exact ⟨Or.inr h1, Or.inr ⟨h2, h3⟩⟩

theorem g_loop {c : Expr} {p b : List Stmt} (h : G isSel keep s0 (.loop_ c p b)) :
    G isSel keep s0 (.block p) ∧ G isSel keep s0 (.block b) := by
  unfold G at *; simp only [hasS, Bool.and_eq_true] at h ⊢; exact or_and2 h

/-- The case a dispatcher switch selects is kept. -/
theorem g_switch {e : Expr} {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {v : Word}
    (hk : keep (some s0) = true) (h : G isSel keep s0 (.switch e cs d)) (hv : isSel e = true → v = s0) :
    (isSel e = true → keep (some v) = true ∧ (keep none = true ∨ cs.any (fun c => c.1 == v) = true)) ∧
      ∀ b, select v cs d = some b → G isSel keep s0 (.block b) := by
  unfold G at *
  simp only [hasS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hs => ?_, fun b hb => ?_⟩
  · have e := hv hs; subst e
    refine ⟨hk, ?_⟩
    rcases h with h | ⟨⟨h1, _⟩, _⟩
    · exact Or.inl h
    · rcases h1 with h1 | h1
      · rw [hs] at h1; cases h1
      · exact Or.inr h1
  · rcases h with h | ⟨⟨_, h2⟩, h3⟩
    · exact Or.inl h
    · right; simp only [hasS]; exact select_has isSel s0 v cs d b h2 h3 hb

variable {R : (Name → Word) → Stmt → Prop} (hR : Closed O R)
  (hselR : ∀ y e cs d st st' vs, R y (.switch e cs d) → isSel e = true → Ev O y st (.one e) (.val st' vs) → vs = [s0])
  (hk : keep (some s0) = true)
include hR hselR hk

/-- `prune_fwd` on the configurations `R` an execution reaches: only the
dispatcher switches it reaches need to evaluate to s0. -/
theorem prune_fwdR {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    G isSel keep s0 s → R y s → ExecY O y st (pruneS isSel keep s) o := by
  induction h with
  | blockNil => intros; exact .blockNil
  | blockCons h1 _ ih1 ih2 =>
    intro g r; obtain ⟨g1, g2⟩ := g_block_cons g
    have e2 := ih2 g2 (hR.tail r h1); simp only [pruneS] at e2 ⊢
    exact .blockCons (ih1 g1 (hR.head r)) e2
  | blockAbrupt _ ha ih =>
    intro g r; obtain ⟨g1, _⟩ := g_block_cons g
    simp only [pruneS, pruneL]; exact .blockAbrupt (ih g1 (hR.head r)) ha
  | letSome he hl => intros; exact .letSome he hl
  | letNone => intros; exact .letNone
  | letHalt he => intros; exact .letHalt he
  | assign he hl => intros; exact .assign he hl
  | assignHalt he => intros; exact .assignHalt he
  | expr he => intros; exact .expr he
  | exprHalt he => intros; exact .exprHalt he
  | ifFalse he => intros; exact .ifFalse he
  | ifTrue he hv _ ih =>
    intro g r; have e := ih (g_if g) (hR.ifb r); simp only [pruneS] at e ⊢; exact .ifTrue he hv e
  | ifHalt he => intros; exact .ifHalt he
  | @switchHit y st st1 e cs d v b o he hs _ ih =>
    intro g r
    obtain ⟨c1, c2⟩ := g_switch (v := v) hk g (fun hs => by have := hselR _ _ _ _ _ _ _ r hs he; simpa using this)
    have eb := ih (c2 b hs) (hR.sw r hs)
    simp only [pruneS] at eb ⊢
    refine .switchHit he ?_ eb
    rw [select_prune isSel keep (isSel e) v cs d c1, hs]; rfl
  | switchMiss he hs =>
    intros; simp only [pruneS]
    exact .switchMiss he ((select_none_prune _ _ _ _ _ _).1 hs)
  | switchHalt he => intros; exact .switchHalt he
  | brk => intros; exact .brk
  | cont => intros; exact .cont
  | leave => intros; exact .leave
  | for_ h1 _ ih1 ih2 =>
    intro g r; obtain ⟨g1, g2⟩ := g_for g
    have e1 := ih1 g1 (hR.init r); have e2 := ih2 g2 (hR.loop r h1)
    simp only [pruneS] at e1 e2 ⊢; exact .for_ e1 e2
  | forExit _ hx ih =>
    intro g r; have e1 := ih (g_for g).1 (hR.init r); simp only [pruneS] at e1 ⊢; exact .forExit e1 hx
  | loopDone he => intros; exact .loopDone he
  | loopHalt he => intros; exact .loopHalt he
  | loopNext he hv hb hn hp _ ihb ihp ihl =>
    intro g r; obtain ⟨gp, gb⟩ := g_loop g
    have eb := ihb gb (hR.body r); have ep := ihp gp (hR.post r hb hn); have el := ihl g (hR.again r hb hn hp)
    simp only [pruneS] at eb ep el ⊢; exact .loopNext he hv eb hn ep el
  | loopBreak he hv _ ihb =>
    intro g r; have eb := ihb (g_loop g).2 (hR.body r); simp only [pruneS] at eb ⊢; exact .loopBreak he hv eb
  | loopBodyExit he hv _ hx ihb =>
    intro g r; have eb := ihb (g_loop g).2 (hR.body r); simp only [pruneS] at eb ⊢; exact .loopBodyExit he hv eb hx
  | loopPostExit he hv hb hn _ hx ihb ihp =>
    intro g r; obtain ⟨gp, gb⟩ := g_loop g
    have eb := ihb gb (hR.body r); have ep := ihp gp (hR.post r hb hn)
    simp only [pruneS] at eb ep ⊢; exact .loopPostExit he hv eb hn ep hx

theorem prune_bwdR {y : Name → Word} {st : St} {s' : Stmt} {o : OutY St H} (h : ExecY O y st s' o) :
    ∀ s, s' = pruneS isSel keep s → G isSel keep s0 s → R y s → ExecY O y st s o := by
  induction h with
  | blockNil =>
    intro s hs _ _; obtain ⟨l, rfl, hl⟩ := inv_block hs.symm; rw [inv_nil hl.symm]; exact .blockNil
  | blockCons _ _ ih1 ih2 =>
    intro s hs g r
    obtain ⟨l, rfl, hl⟩ := inv_block hs.symm
    obtain ⟨a, l', rfl, h1, h2⟩ := inv_cons hl.symm
    obtain ⟨g1, g2⟩ := g_block_cons g
    have ea := ih1 a h1 g1 (hR.head r)
    exact .blockCons ea (ih2 (.block l') (by simp [pruneS, h2]) g2 (hR.tail r ea))
  | blockAbrupt _ ha ih =>
    intro s hs g r
    obtain ⟨l, rfl, hl⟩ := inv_block hs.symm
    obtain ⟨a, l', rfl, h1, _⟩ := inv_cons hl.symm
    exact .blockAbrupt (ih a h1 (g_block_cons g).1 (hR.head r)) ha
  | letSome he hl => intro s hs _ _; rw [inv_letv hs.symm]; exact .letSome he hl
  | letNone => intro s hs _ _; rw [inv_letv hs.symm]; exact .letNone
  | letHalt he => intro s hs _ _; rw [inv_letv hs.symm]; exact .letHalt he
  | assign he hl => intro s hs _ _; rw [inv_assign hs.symm]; exact .assign he hl
  | assignHalt he => intro s hs _ _; rw [inv_assign hs.symm]; exact .assignHalt he
  | expr he => intro s hs _ _; rw [inv_expr hs.symm]; exact .expr he
  | exprHalt he => intro s hs _ _; rw [inv_expr hs.symm]; exact .exprHalt he
  | ifFalse he => intro s hs _ _; obtain ⟨b, rfl, _⟩ := inv_if hs.symm; exact .ifFalse he
  | ifTrue he hv _ ih =>
    intro s hs g r; obtain ⟨b, rfl, hb⟩ := inv_if hs.symm
    exact .ifTrue he hv (ih (.block b) (by simp [pruneS, hb]) (g_if g) (hR.ifb r))
  | ifHalt he => intro s hs _ _; obtain ⟨b, rfl, _⟩ := inv_if hs.symm; exact .ifHalt he
  | @switchHit y st st1 e cs' d' v b' o he hs' _ ih =>
    intro s hs g r
    obtain ⟨cs, d, rfl, rfl, rfl⟩ := inv_switch hs.symm
    obtain ⟨c1, c2⟩ := g_switch (v := v) hk g (fun hs => by have := hselR _ _ _ _ _ _ _ r hs he; simpa using this)
    rw [select_prune isSel keep (isSel e) v cs d c1] at hs'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs'
    exact .switchHit he hb (ih (.block b) (by simp [pruneS]) (c2 b hb) (hR.sw r hb))
  | switchMiss he hs' =>
    intro s hs _ _
    obtain ⟨cs, d, rfl, rfl, rfl⟩ := inv_switch hs.symm
    exact .switchMiss he ((select_none_prune _ _ _ _ _ _).2 hs')
  | switchHalt he =>
    intro s hs _ _; obtain ⟨cs, d, rfl, _, _⟩ := inv_switch hs.symm; exact .switchHalt he
  | brk => intro s hs _ _; rw [inv_brk hs.symm]; exact .brk
  | cont => intro s hs _ _; rw [inv_cont hs.symm]; exact .cont
  | leave => intro s hs _ _; rw [inv_leave hs.symm]; exact .leave
  | for_ _ _ ih1 ih2 =>
    intro s hs g r
    obtain ⟨i, p, b, rfl, rfl, rfl, rfl⟩ := inv_for hs.symm
    obtain ⟨g1, g2⟩ := g_for g
    have ei := ih1 (.block i) (by simp [pruneS]) g1 (hR.init r)
    exact .for_ ei (ih2 (.loop_ _ p b) (by simp [pruneS]) g2 (hR.loop r ei))
  | forExit _ hx ih =>
    intro s hs g r
    obtain ⟨i, p, b, rfl, rfl, rfl, rfl⟩ := inv_for hs.symm
    exact .forExit (ih (.block i) (by simp [pruneS]) (g_for g).1 (hR.init r)) hx
  | loopDone he => intro s hs _ _; obtain ⟨p, b, rfl, _, _⟩ := inv_loop hs.symm; exact .loopDone he
  | loopHalt he => intro s hs _ _; obtain ⟨p, b, rfl, _, _⟩ := inv_loop hs.symm; exact .loopHalt he
  | loopNext he hv _ hn _ _ ihb ihp ihl =>
    intro s hs g r
    obtain ⟨p, b, rfl, rfl, rfl⟩ := inv_loop hs.symm
    obtain ⟨gp, gb⟩ := g_loop g
    have eb := ihb (.block b) (by simp [pruneS]) gb (hR.body r)
    have ep := ihp (.block p) (by simp [pruneS]) gp (hR.post r eb hn)
    exact .loopNext he hv eb hn ep (ihl (.loop_ _ p b) (by simp [pruneS]) g (hR.again r eb hn ep))
  | loopBreak he hv _ ihb =>
    intro s hs g r
    obtain ⟨p, b, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopBreak he hv (ihb (.block b) (by simp [pruneS]) (g_loop g).2 (hR.body r))
  | loopBodyExit he hv _ hx ihb =>
    intro s hs g r
    obtain ⟨p, b, rfl, rfl, rfl⟩ := inv_loop hs.symm
    exact .loopBodyExit he hv (ihb (.block b) (by simp [pruneS]) (g_loop g).2 (hR.body r)) hx
  | loopPostExit he hv _ hn _ hx ihb ihp =>
    intro s hs g r
    obtain ⟨p, b, rfl, rfl, rfl⟩ := inv_loop hs.symm
    obtain ⟨gp, gb⟩ := g_loop g
    have eb := ihb (.block b) (by simp [pruneS]) gb (hR.body r)
    exact .loopPostExit he hv eb hn (ihp (.block p) (by simp [pruneS]) gp (hR.post r eb hn)) hx

/-- `prune_iff` on the configurations `R` an execution reaches: only the
dispatcher switches it reaches need to evaluate to s0. -/
theorem prune_iffR {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (g : G isSel keep s0 s) (r : R y s) :
    ExecY O y st (pruneS isSel keep s) o ↔ ExecY O y st s o :=
  ⟨fun h => prune_bwdR hR hselR hk h s rfl g r, fun h => prune_fwdR hR hselR hk h g r⟩

end prune

/-- Every configuration (for dispatcher switches that evaluate to s0 in
every environment). -/
theorem closed_true (O : Oracle St H) : Closed O (fun _ _ => True) :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ => trivial,
    fun _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

section prune
variable {O : Oracle St H} {isSel : Expr → Bool} {keep : Option Word → Bool} {s0 : Word}
  (hsel : ∀ e env st st' vs, isSel e = true → Ev O env st (.one e) (.val st' vs) → vs = [s0])
  (hk : keep (some s0) = true)
include hsel hk

theorem prune_fwd {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    G isSel keep s0 s → ExecY O y st (pruneS isSel keep s) o := fun g =>
  prune_fwdR (closed_true O) (fun y e _ _ st st' vs _ hs he => hsel e y st st' vs hs he) hk h g trivial

theorem prune_bwd {y : Name → Word} {st : St} {s' : Stmt} {o : OutY St H} (h : ExecY O y st s' o) :
    ∀ s, s' = pruneS isSel keep s → G isSel keep s0 s → ExecY O y st s o := fun s hs g =>
  prune_bwdR (closed_true O) (fun y e _ _ st st' vs _ hs he => hsel e y st st' vs hs he) hk h s hs g trivial

/-- **Pruning is invisible.** If every dispatcher switch evaluates to s0,
the case s0 selects is kept, and the default is kept or every dispatcher
switch has a case for s0, the pruned code has exactly the executions of the
original. (`prune_iffR`: only the switches an execution reaches need to.) -/
theorem prune_iff {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (g : G isSel keep s0 s) :
    ExecY O y st (pruneS isSel keep s) o ↔ ExecY O y st s o :=
  ⟨fun h => prune_bwd hsel hk h s rfl g, fun h => prune_fwd hsel hk h g⟩

end prune

/-! ## The plan (split.rs `Plan`) -/

/-- split.rs `Plan` (selectors as numbers; `hashes` are given separately). -/
structure Plan where
  ctor : Bool
  ctorPart : Nat
  parts : List (List Nat)
  outline : List (List String)

/-- A class of a split contract: `<C>_Ctor`, `<C>_P<k>`, `<C>_O<k>`. -/
inductive ClassName where
  | ctor
  | part (k : Nat)
  | outl (k : Nat)
  deriving DecidableEq

namespace Plan

def ctorClass (p : Plan) : Bool := p.ctor && p.ctorPart == 0

def ctorOff (p : Plan) : Nat := if p.ctorClass then 1 else 0

/-- `class_names`, in `hashes` order. -/
def classNames (p : Plan) : List ClassName :=
  (if p.ctorClass then [ClassName.ctor] else []) ++ (List.range p.parts.length).map (fun i => .part (i + 1)) ++
    (List.range p.outline.length).map (fun i => .outl (i + 1))

/-- `part_index(k)`. -/
def partIndex (p : Plan) (k : Nat) : Nat := p.ctorOff + k - 1

/-- `ctor_index()`. -/
def ctorIndex (p : Plan) : Nat := if p.ctorPart = 0 then 0 else p.partIndex p.ctorPart

/-- `outline_index(k)`. -/
def outlineIndex (p : Plan) (k : Nat) : Nat := p.ctorOff + p.parts.length + k - 1

theorem length_ctor (p : Plan) : (if p.ctorClass then [ClassName.ctor] else []).length = p.ctorOff := by
  unfold ctorOff; split <;> rfl

/-- `part_index(k)` names part k. -/
theorem classNames_part (p : Plan) (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ p.parts.length) :
    p.classNames[p.partIndex k]? = some (.part k) := by
  unfold classNames partIndex
  rw [List.append_assoc, List.getElem?_append_right (by rw [length_ctor]; omega), length_ctor,
    List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]
  simp; omega

/-- `outline_index(k)` names outline class k. -/
theorem classNames_outline (p : Plan) (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ p.outline.length) :
    p.classNames[p.outlineIndex k]? = some (.outl k) := by
  unfold classNames outlineIndex
  rw [List.getElem?_append_right (by simp [length_ctor]; omega)]
  simp only [List.length_append, length_ctor, List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp; omega

/-- `ctor_index()` names the class holding the constructor: its own, or part `ctor_part`. -/
theorem classNames_ctor (p : Plan) (hc : p.ctor = true) (h : p.ctorPart ≤ p.parts.length) :
    p.classNames[p.ctorIndex]? = some (if p.ctorPart = 0 then .ctor else .part p.ctorPart) := by
  by_cases z : p.ctorPart = 0
  · have cc : p.ctorClass = true := by simp [ctorClass, hc, z]
    simp [ctorIndex, z, classNames, cc]
  · simp only [ctorIndex, z, ↓reduceIte]
    exact classNames_part p _ (by omega) h

/-- No two indices name the same class. -/
theorem classNames_nodup (p : Plan) : p.classNames.Nodup := by
  unfold classNames
  have m1 : ((List.range p.parts.length).map (fun i => ClassName.part (i + 1))).Nodup :=
    List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range
  have m2 : ((List.range p.outline.length).map (fun i => ClassName.outl (i + 1))).Nodup :=
    List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨by split <;> simp, m1, ?_⟩, m2, ?_⟩
  · intro a ha b hb; split at ha <;> simp at ha hb; obtain ⟨_, _, rfl⟩ := hb; subst ha; simp
  · intro a ha b hb
    simp at hb; obtain ⟨_, _, rfl⟩ := hb
    rcases List.mem_append.1 ha with ha | ha
    · split at ha <;> simp at ha; subst ha; simp
    · simp at ha; obtain ⟨_, _, rfl⟩ := ha; simp

end Plan

/-! ## Routing -/

/-- The main class's `route` (contract.rs `router`): the first part whose
selectors contain the dispatcher value; its number (1-based), or none for
the main class. -/
def routeFrom : List (List Nat) → Nat → Nat → Option Nat
  | [], _, _ => none
  | p :: ps, k, s => if s ∈ p then some k else routeFrom ps (k + 1) s

def route (p : Plan) (s : Nat) : Option Nat := routeFrom p.parts 1 s

/-- split.rs `routes`: every part's selectors inserted in order into a map
(a later insert of the same selector overwrites). -/
def insertAll (m : Nat → Option Nat) (sel : List Nat) (k : Nat) : Nat → Option Nat :=
  sel.foldl (fun m s => fun t => if t = s then some k else m t) m

def routesFrom : List (List Nat) → Nat → (Nat → Option Nat) → (Nat → Option Nat)
  | [], _, m => m
  | p :: ps, k, m => routesFrom ps (k + 1) (insertAll m p k)

def routes (p : Plan) : Nat → Option Nat := routesFrom p.parts 1 (fun _ => none)

theorem insertAll_eq (sel : List Nat) (k : Nat) :
    ∀ (m : Nat → Option Nat) (t : Nat), insertAll m sel k t = if t ∈ sel then some k else m t := by
  induction sel with
  | nil => intro m t; simp [insertAll]
  | cons s ss ih =>
    intro m t
    simp only [insertAll, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases e : t = s <;> simp [e]

theorem routeFrom_none (ps : List (List Nat)) : ∀ k t, t ∉ ps.flatten → routeFrom ps k t = none := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro k t h
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    simp [routeFrom, h.1, ih (k + 1) t h.2]

theorem routesFrom_eq (ps : List (List Nat)) (hd : ps.flatten.Nodup) :
    ∀ k m t, routesFrom ps k m t = (match routeFrom ps k t with | some i => some i | none => m t) := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro k m t
    simp only [List.flatten_cons] at hd
    obtain ⟨_, h2, h3⟩ := List.nodup_append.1 hd
    simp only [routesFrom, routeFrom]
    rw [ih h2, insertAll_eq]
    by_cases e : t ∈ p
    · have : t ∉ ps.flatten := fun ht => h3 t e t ht rfl
      simp [e, routeFrom_none ps (k + 1) t this]
    · simp only [e, ↓reduceIte]

/-- With every selector in at most one part (contract.rs checks it), the
router's first match is split.rs's map: the class a call is sent to is the
class whose dispatcher case was kept. -/
theorem routes_eq_route (p : Plan) (hd : p.parts.flatten.Nodup) (s : Nat) : routes p s = route p s := by
  unfold routes route
  rw [routesFrom_eq _ hd]
  split <;> simp_all

theorem routeFrom_mem (ps : List (List Nat)) :
    ∀ k s i, routeFrom ps k s = some i → k ≤ i ∧ i < k + ps.length ∧ s ∈ ps.flatten := by
  induction ps with
  | nil => intro k s i h; cases h
  | cons p ps ih =>
    intro k s i h
    simp only [routeFrom] at h
    split at h
    · cases h; simp_all
    · obtain ⟨a, b, c⟩ := ih _ _ _ h
      simp only [List.length_cons, List.flatten_cons, List.mem_append]
      exact ⟨by omega, by omega, Or.inr c⟩

theorem route_mem (p : Plan) (s k : Nat) (h : route p s = some k) :
    1 ≤ k ∧ k ≤ p.parts.length ∧ s ∈ p.parts.flatten := by
  obtain ⟨a, b, c⟩ := routeFrom_mem _ _ _ _ h; exact ⟨a, by omega, c⟩

/-- What the main class keeps (contract.rs): the default and every case not routed to a part. -/
def keepMain (p : Plan) : Option Word → Bool
  | none => true
  | some s => (routes p s).isNone

/-- What part k keeps: the cases routed to it. -/
def keepPart (p : Plan) (k : Nat) : Option Word → Bool
  | none => false
  | some s => routes p s == some k

/-! ## Compaction (build.rs `Merge::apply`) -/

/-- A plan the lowering accepts: no selector in two parts (contract.rs
checks it), and the constructor's part exists (contract.rs checks it). -/
def Plan.WF (p : Plan) : Prop := p.parts.flatten.Nodup ∧ p.ctorPart ≤ p.parts.length

inductive Merge where
  | ctorToMain
  | ctorToPart (k : Nat)
  | parts (i j : Nat)
  | partToMain (k : Nat)

/-- `Vec::sort` on selectors. -/
def sortSel (l : List Nat) : List Nat := l.mergeSort (fun a b => decide (a ≤ b))

/-- `remove`: part k (1-based) goes; the constructor's host is renumbered. -/
def removePart (q : Plan) (k into : Nat) : Plan :=
  let parts := q.parts.eraseIdx (k - 1)
  if q.ctorPart = k then { q with parts := parts, ctorPart := into, ctor := if into = 0 then false else q.ctor }
  else if q.ctorPart > k then { q with parts := parts, ctorPart := q.ctorPart - 1 }
  else { q with parts := parts }

def Merge.apply : Merge → Plan → Plan
  | .ctorToMain, q => { q with ctor := false }
  | .ctorToPart k, q => { q with ctorPart := k }
  | .parts i j, q =>
    removePart { q with parts := q.parts.set (i - 1) (sortSel (q.parts.getD (i - 1) [] ++ q.parts.getD (j - 1) [])) } j i
  | .partToMain k, q => removePart q k 0

/-- The merges `compact` proposes. -/
def Merge.Valid (p : Plan) : Merge → Prop
  | .ctorToMain => p.ctorClass = true
  | .ctorToPart k => p.ctorClass = true ∧ 1 ≤ k ∧ k ≤ p.parts.length
  | .parts i j => 1 ≤ i ∧ i < j ∧ j ≤ p.parts.length
  | .partToMain k => 1 ≤ k ∧ k ≤ p.parts.length

theorem erase_perm {α : Type} (l : List (List α)) (k : Nat) (hk : k < l.length) :
    l.flatten.Perm ((l.eraseIdx k).flatten ++ l[k]) := by
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem set_perm {α : Type} (l : List (List α)) (k : Nat) (hk : k < l.length) (x : List α) :
    ((l.set k x).flatten ++ l[k]).Perm (l.flatten ++ x) := by
  rw [List.set_eq_take_append_cons_drop]; simp only [hk, ↓reduceIte]
  conv => rhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  apply List.Perm.append_left
  have h1 : (x ++ ((List.drop (k + 1) l).flatten ++ l[k])).Perm (l[k] ++ (x ++ (List.drop (k + 1) l).flatten)) := by
    rw [← List.append_assoc]; exact List.perm_append_comm
  exact h1.trans (List.Perm.append_left _ List.perm_append_comm)

theorem length_erase {α : Type} (l : List α) (k : Nat) (hk : k < l.length) : (l.eraseIdx k).length = l.length - 1 := by
  simp [List.length_eraseIdx, hk]

/-- Merging part b into part a permutes the selectors. -/
theorem merge_perm {α : Type} (l : List (List α)) (a b : Nat) (hab : a < b) (hb : b < l.length) (x : List α)
    (hx : x.Perm (l[a] ++ l[b])) : ((l.set a x).eraseIdx b).flatten.Perm l.flatten := by
  have hb1 : b < (l.set a x).length := by rw [List.length_set]; exact hb
  have e1 : (l.set a x)[b] = l[b] := List.getElem_set_ne (by omega) _
  have p1 := erase_perm (l.set a x) b hb1
  rw [e1] at p1
  have p2 := set_perm l a (by omega) x
  rw [← List.perm_append_right_iff (l[b] ++ l[a])]
  have q1 : ((((l.set a x).eraseIdx b).flatten ++ l[b]) ++ l[a]).Perm ((l.set a x).flatten ++ l[a]) :=
    List.Perm.append_right _ p1.symm
  have q2 : (l.flatten ++ x).Perm (l.flatten ++ (l[b] ++ l[a])) :=
    List.Perm.append_left _ (hx.trans List.perm_append_comm)
  rw [← List.append_assoc]
  exact (q1.trans p2).trans q2

/-- **Compaction gives plans.** Every merge `compact` proposes turns a plan
the lowering accepts into one it accepts, and routes no selector the plan
did not route: the routing theorems hold for every compacted plan. -/
theorem merge_wf (p : Plan) (m : Merge) (hp : p.WF) (hv : m.Valid p) :
    (m.apply p).WF ∧ ∀ s, s ∈ (m.apply p).parts.flatten → s ∈ p.parts.flatten := by
  obtain ⟨hd, hc⟩ := hp
  cases m with
  | ctorToMain => exact ⟨⟨hd, hc⟩, fun s h => h⟩
  | ctorToPart k => exact ⟨⟨hd, by simp only [Merge.apply]; exact hv.2.2⟩, fun s h => h⟩
  | parts i j =>
    obtain ⟨hi, hij, hj⟩ := hv
    have ha : i - 1 < p.parts.length := by omega
    have hb : j - 1 < p.parts.length := by omega
    have hx : (sortSel (p.parts.getD (i - 1) [] ++ p.parts.getD (j - 1) [])).Perm
        (p.parts[i - 1] ++ p.parts[j - 1]) := by
      simp only [sortSel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
        Option.getD_some]
      exact List.mergeSort_perm _ _
    have key := merge_perm p.parts (i - 1) (j - 1) (by omega) hb _ hx
    have len : ((p.parts.set (i - 1) (sortSel (p.parts.getD (i - 1) [] ++ p.parts.getD (j - 1) []))).eraseIdx (j - 1)).length
        = p.parts.length - 1 := by
      rw [length_erase _ _ (by rw [List.length_set]; exact hb), List.length_set]
    have hd' := key.nodup_iff.2 hd
    have sub : ∀ s, s ∈ _ → s ∈ p.parts.flatten := fun s h => key.mem_iff.1 h
    simp only [Merge.apply, removePart]
    split
    · exact ⟨⟨hd', by simp only; rw [len]; omega⟩, sub⟩
    · split
      · exact ⟨⟨hd', by simp only; rw [len]; omega⟩, sub⟩
      · exact ⟨⟨hd', by simp only; rw [len]; omega⟩, sub⟩
  | partToMain k =>
    obtain ⟨hk1, hk2⟩ := hv
    have hk : k - 1 < p.parts.length := by omega
    have pe := erase_perm p.parts (k - 1) hk
    have hd' : (p.parts.eraseIdx (k - 1)).flatten.Nodup := (List.nodup_append.1 (pe.nodup_iff.1 hd)).1
    have sub : ∀ s, s ∈ (p.parts.eraseIdx (k - 1)).flatten → s ∈ p.parts.flatten :=
      fun s h => pe.mem_iff.2 (List.mem_append_left _ h)
    have len := length_erase p.parts (k - 1) hk
    simp only [Merge.apply, removePart]
    split
    · exact ⟨⟨hd', by simp only; omega⟩, sub⟩
    · split
      · exact ⟨⟨hd', by simp only; omega⟩, sub⟩
      · exact ⟨⟨hd', by simp only; omega⟩, sub⟩

/-! ## The dispatcher value -/

open Hyperdrive.LibCallProof

/-- `bytes::chunk(b, k)`: chunk k, 0 past the end. -/
def chunk (b : Bytes) (k : Nat) : Nat := b.chunks.getD k 0

/-- `calldataload(0)`: `bytes::load_word(b, 0)` = u256 { high: chunk 0, low: chunk 1 }. -/
def word0 (b : Bytes) : Nat := chunk b 0 * 2 ^ 128 + chunk b 1

/-- `rt::entry::dispatch_value`: the high half of word 0, shifted right by 96. -/
def dispatch (b : Bytes) : Nat := chunk b 0 / 2 ^ 96

theorem chunk_lt (b : Bytes) (hb : ∀ c, c ∈ b.chunks → c < 2 ^ 128) (k : Nat) : chunk b k < 2 ^ 128 := by
  unfold chunk
  rw [List.getD_eq_getElem?_getD]
  cases h : b.chunks[k]? with
  | none => simp
  | some c => exact hb c (List.mem_of_getElem? h)

/-- The router's value is the value solc's dispatcher switches on:
dispatch_value(calldata) = shr(224, calldataload(0)). -/
theorem dispatch_eq (b : Bytes) (hb : ∀ c, c ∈ b.chunks → c < 2 ^ 128) : dispatch b = word0 b / 2 ^ 224 := by
  unfold dispatch word0
  have h1 := chunk_lt b hb 1
  rw [show (2 : Nat) ^ 224 = 2 ^ 128 * 2 ^ 96 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
    Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h1, Nat.add_zero]

theorem word0_lt (b : Bytes) (hb : ∀ c, c ∈ b.chunks → c < 2 ^ 128) : word0 b < 2 ^ 256 := by
  unfold word0
  have h0 := chunk_lt b hb 0
  have h1 := chunk_lt b hb 1
  have : chunk b 0 * 2 ^ 128 + chunk b 1 < (chunk b 0 + 1) * 2 ^ 128 := by rw [Nat.succ_mul]; omega
  calc _ < (chunk b 0 + 1) * 2 ^ 128 := this
    _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_right _ h0
    _ = 2 ^ 256 := by rw [← Nat.pow_add]

/-! ### The dispatcher expressions -/

/-- The dispatcher expressions split.rs recognises, written out: the shift,
the division by 2^224, and either under a mask keeping the low 32 bits.
(`Defs` also looks through variables declared once outside functions and
never assigned, constants and one-line functions; that this resolution
preserves values at every switch the execution reaches is `sel_correct`,
SplitSel.lean.) -/
inductive SelForm : Expr → Prop
  | shr : SelForm (.call "shr" [.lit 224, .call "calldataload" [.lit 0]])
  | div : SelForm (.call "div" [.call "calldataload" [.lit 0], .lit (2 ^ 224)])
  | andR {e : Expr} {m : Word} : SelForm e → m % 2 ^ 32 = 2 ^ 32 - 1 → SelForm (.call "and" [e, .lit m])
  | andL {e : Expr} {m : Word} : SelForm e → m % 2 ^ 32 = 2 ^ 32 - 1 → SelForm (.call "and" [.lit m, e])

theorem land_low (x m : Nat) (hx : x < 2 ^ 32) (hm : m % 2 ^ 32 = 2 ^ 32 - 1) : x &&& m = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 32
  · have : m.testBit i = true := by
      have e := Nat.testBit_mod_two_pow m 32 i
      rw [hm, Nat.testBit_two_pow_sub_one] at e
      simp [hi] at e; exact e
    simp [this]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

section sel
variable {O : Oracle St H} {env : Name → Word}

theorem ev_lit {st : St} {v : Word} {r : Res St H} (h : Ev O env st (.one (.lit v)) r) : r = .val st [v] := by
  cases h; rfl

theorem ev_call {st st' : St} {f : Name} {args : List Expr} {vs : List Word}
    (h : Ev O env st (.one (.call f args)) (.val st' vs)) :
    ∃ st1 vs1, Ev O env st (.args args) (.val st1 vs1) ∧ O f vs1 st1 (.val st' vs) := by
  cases h with
  | call ha ho => exact ⟨_, _, ha, ho⟩

theorem ev_args1 {st st' : St} {a : Expr} {vs : List Word} (h : Ev O env st (.args [a]) (.val st' vs)) :
    ∃ va, Ev O env st (.one a) (.val st' [va]) ∧ vs = [va] := by
  cases h with
  | cons ht hh => cases ht; exact ⟨_, hh, rfl⟩

theorem ev_args2 {st st' : St} {a b : Expr} {vs : List Word} (h : Ev O env st (.args [a, b]) (.val st' vs)) :
    ∃ st1 va vb, Ev O env st (.one b) (.val st1 [vb]) ∧ Ev O env st1 (.one a) (.val st' [va]) ∧ vs = [va, vb] := by
  cases h with
  | cons ht hh =>
    obtain ⟨vb, hb, rfl⟩ := ev_args1 ht
    exact ⟨_, _, _, hb, hh, rfl⟩

theorem ev_cdl {st st' : St} {vs : List Word} {w0 : Word}
    (hcd : ∀ st r, O "calldataload" [0] st r → r = .val st [w0])
    (h : Ev O env st (.one (.call "calldataload" [.lit 0])) (.val st' vs)) : vs = [w0] := by
  obtain ⟨st1, vs1, ha, ho⟩ := ev_call h
  obtain ⟨va, hl, rfl⟩ := ev_args1 ha
  cases ev_lit hl
  cases hcd _ _ ho; rfl

/-- **Every recognised dispatcher expression evaluates to the router's
value**, given the EVM's calldataload (word 0 of this frame's calldata), shr,
div and and. -/
theorem sel_value {w0 : Word} (hw : w0 < 2 ^ 256)
    (hcd : ∀ st r, O "calldataload" [0] st r → r = .val st [w0])
    (hshr : ∀ a st r, O "shr" [224, a] st r → r = .val st [a / 2 ^ 224])
    (hdiv : ∀ a st r, O "div" [a, 2 ^ 224] st r → r = .val st [a / 2 ^ 224])
    (hand : ∀ a b st r, O "and" [a, b] st r → r = .val st [a &&& b])
    {e : Expr} (he : SelForm e) : ∀ {st st' : St} {vs : List Word},
      Ev O env st (.one e) (.val st' vs) → vs = [w0 / 2 ^ 224] := by
  have small : w0 / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hw)
  induction he with
  | shr =>
    intro st st' vs h
    obtain ⟨st1, vs1, ha, ho⟩ := ev_call h
    obtain ⟨st2, va, vb, hb, hl, rfl⟩ := ev_args2 ha
    cases ev_lit hl
    cases ev_cdl hcd hb
    cases hshr _ _ _ ho; rfl
  | div =>
    intro st st' vs h
    obtain ⟨st1, vs1, ha, ho⟩ := ev_call h
    obtain ⟨st2, va, vb, hb, hl, rfl⟩ := ev_args2 ha
    cases ev_lit hb
    cases ev_cdl hcd hl
    cases hdiv _ _ _ ho; rfl
  | andR _ hm ih =>
    intro st st' vs h
    obtain ⟨st1, vs1, ha, ho⟩ := ev_call h
    obtain ⟨st2, va, vb, hb, hl, rfl⟩ := ev_args2 ha
    cases ev_lit hb
    cases ih hl
    cases hand _ _ _ _ ho
    rw [land_low _ _ small hm]
  | andL _ hm ih =>
    intro st st' vs h
    obtain ⟨st1, vs1, ha, ho⟩ := ev_call h
    obtain ⟨st2, va, vb, hb, hl, rfl⟩ := ev_args2 ha
    cases ih hb
    cases ev_lit hl
    cases hand _ _ _ _ ho
    rw [Nat.and_comm, land_low _ _ small hm]

end sel

/-- In a program, a builtin call is the builtin's (user functions never
take a builtin's name: Yul forbids it). -/
theorem progY_builtin {B : Oracle St H} {fs : Name → Option FunDef} {f : Name} (hf : fs f = none) :
    ∀ n vs st r, ProgY B fs n f vs st r → B f vs st r
  | 0, _, _, _, h => h.2
  | _ + 1, _, _, _, h => by
    rcases h with h | ⟨fd, hfd, _⟩
    · exact h.2
    · rw [hf] at hfd; cases hfd

/-! ## The split contract -/

/-- `__hd_part`'s arguments: `calldata` (Span), `value` (u256), `is_static`,
`code_owner`, serialized by `rt::entry::run_part`. -/
def serPart (cd : Felts) (value : Nat) (isStatic : Bool) (owner : Nat) : Felts :=
  serSpan cd ++ serU256 value ++ serBool isStatic ++ [owner]

/-- The entry point's deserialization (it panics unless all input is used). -/
def dePart (a : Felts) : Option (Felts × Nat × Bool × Nat) :=
  match deSpan a with
  | none => none
  | some (cd, r) =>
    match deU256 r with
    | none => none
    | some (v, r) =>
      match deBool r with
      | none => none
      | some (s, r) =>
        match deFelt r with
        | some (o, []) => some (cd, v, s, o)
        | _ => none

theorem dePart_ser (cd : Felts) (value : Nat) (hv : value < 2 ^ 256) (isStatic : Bool) (owner : Nat) :
    dePart (serPart cd value isStatic owner) = some (cd, value, isStatic, owner) := by
  unfold dePart serPart
  rw [List.append_assoc, List.append_assoc, deSpan_ser]
  simp only
  rw [deU256_ser _ hv]
  simp only
  rw [deBool_ser]
  rfl

/-- `__hd_ctor`'s arguments: `args` (Span) and `value` (u256), serialized by
`rt::entry::run_ctor_part`. -/
def serCtor (args : Felts) (value : Nat) : Felts := serSpan args ++ serU256 value

def deCtor (a : Felts) : Option (Felts × Nat) :=
  match deSpan a with
  | none => none
  | some (args, r) =>
    match deU256 r with
    | some (v, []) => some (args, v)
    | _ => none

theorem deCtor_ser (args : Felts) (value : Nat) (hv : value < 2 ^ 256) : deCtor (serCtor args value) = some (args, value) := by
  unfold deCtor serCtor
  rw [deSpan_ser]
  simp only
  rw [show serU256 value = serU256 value ++ [] from (List.append_nil _).symm, deU256_ser _ hv]

/-- The frame `__hd_exec` builds: `ctx::new(calldata, empty, is_static)`, then
value and code owner when they are not 0. -/
def mainFrame (b : Bytes) (value : Nat) (isStatic : Bool) (owner : Nat) : Frame :=
  let f := ctxNew b Bytes.empty isStatic
  let f := if value ≠ 0 then { f with value := value } else f
  if owner ≠ 0 then { f with codeOwner := owner } else f

/-- The frame `__hd_part` builds: `ctx::new`, `set_value`, `set_code_owner`. -/
def partFrame (b : Bytes) (value : Nat) (isStatic : Bool) (owner : Nat) : Frame :=
  { { ctxNew b Bytes.empty isStatic with value := value } with codeOwner := owner }

theorem mainFrame_cd (b : Bytes) (value : Nat) (isStatic : Bool) (owner : Nat) :
    (mainFrame b value isStatic owner).calldata = b := by
  unfold mainFrame; split <;> split <;> rfl

theorem mainFrame_eq (b : Bytes) (value : Nat) (isStatic : Bool) (owner : Nat) :
    mainFrame b value isStatic owner = partFrame b value isStatic owner := by
  unfold mainFrame partFrame ctxNew
  by_cases hv : value = 0 <;> by_cases ho : owner = 0 <;> simp [hv, ho]

/-- The frame `__hd_ctor` and the unsplit constructor build: `ctx::new(empty,
args, false)`, `set_value`. -/
def ctorFrame (a : Bytes) (value : Nat) : Frame := { ctxNew Bytes.empty a false with value := value }

/-- The Ok result as an entry point returning Span<felt252> sends it, and as
`run_part` takes it back. -/
def spanOut {W : Type} : Out W → Out W
  | .ok r w => .ok (serSpan r) w
  | .panic p => .panic p

def unspanOut {W : Type} : Out W → Out W
  | .ok r w => .ok (unspan r) w
  | .panic p => .panic p

/-- A class's own entry points as compiled by `split_classes` (contract.rs):
which classes have `__hd_ctor`. -/
def hostsCtor (p : Plan) : ClassName → Prop
  | .ctor => True
  | .part k => p.ctor = true ∧ p.ctorPart = k
  | .outl _ => False

section contract
variable {E W St H : Type}
  -- builtins of a frame, by execution context and the frame's calldata
  (B : E → Bytes → Oracle St H) (fs : Name → Option FunDef) (n : Nat)
  -- `ctx::new` plus the world, and `finish_call`
  (init : Frame → W → St) (fin : OutY St H → Out W)
  -- `bytes::from_felts` and its panic data
  (fromFelts : Felts → Option Bytes) (err : Felts → Felts)
  (isSel : Expr → Bool) (code : List Stmt)

/-- A frame running top-level Yul code `code` (`runtime::main`, or a part's)
with call depth `n` for user functions. -/
def Exec (code : List Stmt) (e : E) (fr : Frame) (w : W) (o : Out W) : Prop :=
  ∃ oy, ExecY (ProgY (B e fr.calldata) fs n) (fun _ => 0) (init fr w) (.block code) oy ∧ fin oy = o

/-- The unsplit contract's `__hd_exec(calldata, value, is_static, code_owner)`. -/
def Unsplit (e : E) (cd : Felts) (value : Nat) (isStatic : Bool) (owner : Nat) (w : W) (o : Out W) : Prop :=
  match fromFelts cd with
  | none => o = .panic (err cd)
  | some b => Exec B fs n init fin code e (mainFrame b value isStatic owner) w o

/-- Part k's `__hd_part` entry point. -/
def PartEntry (p : Plan) (k : Nat) (e : E) (args : Felts) (w : W) (o : Out W) : Prop :=
  ∃ cd value isStatic owner, dePart args = some (cd, value, isStatic, owner) ∧ ∃ o1,
    (match fromFelts cd with
      | none => o1 = .panic (err cd)
      | some b => Exec B fs n init fin (pruneL isSel (keepPart p k) code) e (partFrame b value isStatic owner) w o1) ∧
    o = spanOut o1

/-- The split main class's `__hd_exec`: `route` (which decodes the calldata),
then a library call to the part's class, or the main class's pruned runtime. -/
def SplitRun (p : Plan) (hashes : List Nat) (cls : Classes E W) (selPart : Nat)
    (e : E) (cd : Felts) (value : Nat) (isStatic : Bool) (owner : Nat) (w : W) (o : Out W) : Prop :=
  match fromFelts cd with
  | none => o = .panic (err cd)
  | some b =>
    match route p (dispatch b) with
    | some k =>
      if hashes.getD (p.partIndex k) 0 ≠ 0 then
        ∃ o1, LibCall cls e (hashes.getD (p.partIndex k) 0) selPart (serPart cd value isStatic owner) w o1 ∧
          o = unspanOut o1
      else Exec B fs n init fin (pruneL isSel (keepMain p) code) e (mainFrame b value isStatic owner) w o
    | none => Exec B fs n init fin (pruneL isSel (keepMain p) code) e (mainFrame b value isStatic owner) w o

/-- Pruning a frame's code for `keep` changes none of its outcomes. -/
theorem exec_prune (keep : Option Word → Bool) (e : E) (fr : Frame) (w : W) (o : Out W) (b : Bytes)
    (hb : fr.calldata = b)
    (hsel : ∀ x env st st' vs, isSel x = true →
      Ev (ProgY (B e b) fs n) env st (.one x) (.val st' vs) → vs = [dispatch b])
    (hk : keep (some (dispatch b)) = true) (hg : G isSel keep (dispatch b) (.block code)) :
    Exec B fs n init fin (pruneL isSel keep code) e fr w o ↔ Exec B fs n init fin code e fr w o := by
  subst hb
  unfold Exec
  constructor
  · rintro ⟨oy, h, rfl⟩
    exact ⟨oy, (prune_iff (s := .block code) hsel hk hg).1 (by simpa [pruneS] using h), rfl⟩
  · rintro ⟨oy, h, rfl⟩
    exact ⟨oy, by simpa [pruneS] using (prune_iff (s := .block code) hsel hk hg).2 h, rfl⟩

/-- `exec_prune` for an invariant `R` of the frame's execution (closed under
execution, true at the start): only the dispatcher switches the frame
reaches need to evaluate to the router's value. -/
theorem exec_pruneR (keep : Option Word → Bool) (e : E) (fr : Frame) (w : W) (o : Out W) (b : Bytes)
    (hb : fr.calldata = b) (R : (Name → Word) → Stmt → Prop) (hR : Closed (ProgY (B e b) fs n) R)
    (h0 : R (fun _ => 0) (.block code))
    (hselR : ∀ y x cs d st st' vs, R y (.switch x cs d) → isSel x = true →
      Ev (ProgY (B e b) fs n) y st (.one x) (.val st' vs) → vs = [dispatch b])
    (hk : keep (some (dispatch b)) = true) (hg : G isSel keep (dispatch b) (.block code)) :
    Exec B fs n init fin (pruneL isSel keep code) e fr w o ↔ Exec B fs n init fin code e fr w o := by
  subst hb
  unfold Exec
  constructor
  · rintro ⟨oy, h, rfl⟩
    exact ⟨oy, (prune_iffR (s := .block code) hR hselR hk hg h0).1 (by simpa [pruneS] using h), rfl⟩
  · rintro ⟨oy, h, rfl⟩
    exact ⟨oy, by simpa [pruneS] using (prune_iffR (s := .block code) hR hselR hk hg h0).2 h, rfl⟩

/-- **Split routing.** For a plan the lowering accepts (`WF`, which compaction
keeps: `merge_wf`) whose routed selectors are cases of the dispatcher, if
the embedded class hashes name the classes compiled for the plan
(A-SPLIT-HASH), then the split contract's `__hd_exec` and the unsplit one
have the same outcomes, on any calldata, value, static flag and code owner:
the same return data and world, or panics with the same data (up to felts
the OS appends, which receivers ignore). The dispatcher switches are the
ones split.rs `Defs::is_selector` recognises in the top-level code
(`hisSel`); that each one the execution reaches evaluates to the router's
value is proved (`sel_correct`), from facts about the EVM builtins and
solc's output: the code is well scoped (`hscope`), the builtins `fold::eval`
folds are pure (`hpure`, their Yellow Paper definitions by `eval_spec`),
`calldataload(0)` is the first calldata word (`hcd`), no user function has
a builtin's name (`hnames`, `hcdName`), and `fdefs`, the functions the code
defines, are the program's (`hfdefs`). -/
theorem split_correct (p : Plan) (hashes : List Nat) (cls : Classes E W) (selPart : Nat)
    (compiled : ClassName → Class E W)
    (hwf : p.WF)
    (hknown : ∀ s, s ∈ p.parts.flatten → hasL isSel s code = true)
    (hfrom : ∀ cd b, fromFelts cd = some b → ∀ c, c ∈ b.chunks → c < 2 ^ 128)
    (fdefs : List (Name × FunDef))
    (hisSel : ∀ x, isSel x = (Defs.of code fdefs).isSelector x)
    (hfdefs : ∀ nm fd, (nm, fd) ∈ fdefs → fs nm = some fd)
    (hscope : PipelineProof.ScL [] code)
    (hpure : ∀ e b, PipelineProof.FoldPure (B e b))
    (hnames : ∀ f vs v, PipelineProof.evalB f vs = some v → fs f = none)
    (hcdName : fs "calldataload" = none)
    (hcd : ∀ e b st r, B e b "calldataload" [0] st r → r = .val st [word0 b])
    (hdecl : ∀ i nm, p.classNames[i]? = some nm → hashes.getD i 0 ≠ 0 ∧ cls (hashes.getD i 0) = some (compiled nm))
    (hpart : ∀ k e args w o, compiled (.part k) e selPart args w o ↔ PartEntry B fs n init fin fromFelts err isSel code p k e args w o)
    (e : E) (cd : Felts) (value : Nat) (hv : value < 2 ^ 256) (isStatic : Bool) (owner : Nat) (w : W) :
    (∀ o, SplitRun B fs n init fin fromFelts err isSel code p hashes cls selPart e cd value isStatic owner w o →
      ∃ o', Unsplit B fs n init fin fromFelts err code e cd value isStatic owner w o' ∧ Ext o' o) ∧
    (∀ o', Unsplit B fs n init fin fromFelts err code e cd value isStatic owner w o' →
      ∃ o, SplitRun B fs n init fin fromFelts err isSel code p hashes cls selPart e cd value isStatic owner w o ∧ Ext o' o) := by
  unfold SplitRun Unsplit
  cases hf : fromFelts cd with
  | none =>
    simp only
    exact ⟨fun o h => ⟨o, h, ext_refl o⟩, fun o h => ⟨o, h, ext_refl o⟩⟩
  | some b =>
    simp only
    -- every dispatcher switch the frame reaches evaluates to the router's value
    have hbnd := hfrom cd b hf
    have hy := hyps_of (code := code) (fdefs := fdefs) (word0_lt b hbnd) (hpure e b) hnames hcdName (hcd e b) hfdefs
    obtain ⟨hR, h0, hs⟩ := sel_correct hy hscope n
    have hselR : ∀ y x cs d st st' vs, Reach (Defs.of code fdefs) (word0 b) y (.switch x cs d) → isSel x = true →
        Ev (ProgY (B e b) fs n) y st (.one x) (.val st' vs) → vs = [dispatch b] := by
      intro y x cs d st st' vs hr hx hev
      rw [dispatch_eq b hbnd]
      exact hs y x cs d st st' vs hr (by rw [← hisSel]; exact hx) hev
    -- the main class: nothing routed away from it is reached
    have pm : route p (dispatch b) = none → ∀ o,
        (Exec B fs n init fin (pruneL isSel (keepMain p) code) e (mainFrame b value isStatic owner) w o ↔
          Exec B fs n init fin code e (mainFrame b value isStatic owner) w o) := by
      intro hr o
      apply exec_pruneR B fs n init fin isSel code (keepMain p) e _ w o b (mainFrame_cd _ _ _ _) _ hR h0 hselR
      · simp [keepMain, routes_eq_route p hwf.1, hr]
      · exact Or.inl rfl
    cases hr : route p (dispatch b) with
    | none =>
      simp only
      exact ⟨fun o h => ⟨o, (pm hr o).1 h, ext_refl o⟩, fun o h => ⟨o, (pm hr o).2 h, ext_refl o⟩⟩
    | some k =>
      simp only
      obtain ⟨k1, k2, kin⟩ := route_mem p _ k hr
      obtain ⟨hnz, hcls⟩ := hdecl _ _ (p.classNames_part k k1 k2)
      simp only [ne_eq, hnz, not_false_eq_true, ↓reduceIte]
      have fr_cd : (partFrame b value isStatic owner).calldata = b := rfl
      have pp : ∀ o, Exec B fs n init fin (pruneL isSel (keepPart p k) code) e (partFrame b value isStatic owner) w o ↔
          Exec B fs n init fin code e (mainFrame b value isStatic owner) w o := by
        intro o
        rw [mainFrame_eq]
        apply exec_pruneR B fs n init fin isSel code (keepPart p k) e _ w o b rfl _ hR h0 hselR
        · simp [keepPart, routes_eq_route p hwf.1, hr]
        · exact Or.inr (by simpa [hasS] using hknown _ kin)
      constructor
      · rintro o ⟨o1, hl, rfl⟩
        cases hl with
        | ok hc he =>
          rw [hcls] at hc; cases hc
          obtain ⟨cd', v', s', o', hde, o2, hrun, hout⟩ := (hpart _ _ _ _ _).1 he
          rw [dePart_ser _ _ hv] at hde; cases hde
          rw [hf] at hrun; simp only at hrun
          cases o2 with
          | ok r2 w2 =>
            simp only [spanOut, Out.ok.injEq] at hout; obtain ⟨rfl, rfl⟩ := hout
            exact ⟨_, (pp _).1 hrun, by simp [unspanOut, unspan_ser, Ext]⟩
          | panic q => simp [spanOut] at hout
        | panic extra hc he =>
          rw [hcls] at hc; cases hc
          obtain ⟨cd', v', s', o', hde, o2, hrun, hout⟩ := (hpart _ _ _ _ _).1 he
          rw [dePart_ser _ _ hv] at hde; cases hde
          rw [hf] at hrun; simp only at hrun
          cases o2 with
          | ok r2 w2 => simp [spanOut] at hout
          | panic q =>
            simp only [spanOut, Out.panic.injEq] at hout; subst hout
            exact ⟨_, (pp _).1 hrun, extra, rfl⟩
      · intro o' ho'
        have hrun := (pp o').2 ho'
        have he : compiled (.part k) e selPart (serPart cd value isStatic owner) w (spanOut o') :=
          (hpart _ _ _ _ _).2 ⟨cd, value, isStatic, owner, dePart_ser _ _ hv _ _, o', by rw [hf]; exact hrun, rfl⟩
        cases o' with
        | ok r w' =>
          exact ⟨_, ⟨_, .ok hcls he, rfl⟩, by simp [unspanOut, unspan_ser, Ext]⟩
        | panic q =>
          exact ⟨_, ⟨_, .panic [] hcls he, rfl⟩, by simp [unspanOut, Ext]⟩

/-- The hypothesis `hsel` of `split_correct`, from the dispatcher forms and
the EVM's definitions of the builtins they use. -/
theorem dispatch_sel (hforms : ∀ x, isSel x = true → SelForm x)
    (hfs : fs "calldataload" = none ∧ fs "shr" = none ∧ fs "div" = none ∧ fs "and" = none)
    (hcd : ∀ e b st r, B e b "calldataload" [0] st r → r = .val st [word0 b])
    (hshr : ∀ e b a st r, B e b "shr" [224, a] st r → r = .val st [a / 2 ^ 224])
    (hdiv : ∀ e b a st r, B e b "div" [a, 2 ^ 224] st r → r = .val st [a / 2 ^ 224])
    (hand : ∀ e b a c st r, B e b "and" [a, c] st r → r = .val st [a &&& c]) :
    ∀ e b x env st st' vs, (∀ c, c ∈ b.chunks → c < 2 ^ 128) → isSel x = true →
      Ev (ProgY (B e b) fs n) env st (.one x) (.val st' vs) → vs = [dispatch b] := by
  intro e b x env st st' vs hb hx h
  obtain ⟨f1, f2, f3, f4⟩ := hfs
  rw [dispatch_eq b hb]
  exact sel_value (word0_lt b hb)
    (fun st r h => hcd e b st r (progY_builtin f1 n _ _ _ h))
    (fun a st r h => hshr e b a st r (progY_builtin f2 n _ _ _ h))
    (fun a st r h => hdiv e b a st r (progY_builtin f3 n _ _ _ h))
    (fun a c st r h => hand e b a c st r (progY_builtin f4 n _ _ _ h))
    (hforms x hx) h

end contract

/-! ## The constructor in its own class or a part (`ctor`, `ctor_part`) -/

/-- What the main class's constructor makes of `run_ctor_part`'s library
call: `Ok(_) => {}`, `Err(p) => panic(p)`. -/
def ctorOut {W : Type} : Out W → Out W
  | .ok _ w => .ok [] w
  | .panic p => .panic p

section ctor
variable {E W St H : Type}
  (B : E → Bytes → Oracle St H) (fs : Name → Option FunDef) (n : Nat)
  (init : Frame → W → St) (fin : OutY St H → Out W)
  (fromFelts : Felts → Option Bytes) (err : Felts → Felts) (creation : List Stmt)

/-- The unsplit constructor (`start_constructor`): `ctx::new(empty,
from_felts(args), false)`, `set_value(value)`, `finish_constructor(creation::main)`.
`__hd_ctor` runs exactly this. -/
def CtorRun (e : E) (args : Felts) (value : Nat) (w : W) (o : Out W) : Prop :=
  match fromFelts args with
  | none => o = .panic (err args)
  | some a => Exec B fs n init fin creation e (ctorFrame a value) w o

/-- The `__hd_ctor` entry point. -/
def CtorEntry (e : E) (a : Felts) (w : W) (o : Out W) : Prop :=
  ∃ args value, deCtor a = some (args, value) ∧ CtorRun B fs n init fin fromFelts err creation e args value w o

/-- The split main class's constructor: `run_ctor_part(part_class(ctor_index()), args, value)`. -/
def CtorSplit (p : Plan) (hashes : List Nat) (cls : Classes E W) (selCtor : Nat)
    (e : E) (args : Felts) (value : Nat) (w : W) (o : Out W) : Prop :=
  ∃ o1, LibCall cls e (hashes.getD p.ctorIndex 0) selCtor (serCtor args value) w o1 ∧ o = ctorOut o1

/-- **The constructor moved to another class** (its own, or part
`ctor_part` after compaction) has the unsplit constructor's outcomes: the
same world, or a panic with the same data (up to appended felts). -/
theorem ctor_correct (p : Plan) (hashes : List Nat) (cls : Classes E W) (selCtor : Nat)
    (compiled : ClassName → Class E W) (hc : p.ctor = true) (hwf : p.WF)
    (hdecl : ∀ i nm, p.classNames[i]? = some nm → hashes.getD i 0 ≠ 0 ∧ cls (hashes.getD i 0) = some (compiled nm))
    (hctor : ∀ nm, hostsCtor p nm → ∀ e a w o,
      compiled nm e selCtor a w o ↔ CtorEntry B fs n init fin fromFelts err creation e a w o)
    (hfin : ∀ oy r w, fin oy = .ok r w → r = [])
    (e : E) (args : Felts) (value : Nat) (hv : value < 2 ^ 256) (w : W) :
    (∀ o, CtorSplit p hashes cls selCtor e args value w o →
      ∃ o', CtorRun B fs n init fin fromFelts err creation e args value w o' ∧ Ext o' o) ∧
    (∀ o', CtorRun B fs n init fin fromFelts err creation e args value w o' →
      ∃ o, CtorSplit p hashes cls selCtor e args value w o ∧ Ext o' o) := by
  have hnm := p.classNames_ctor hc hwf.2
  obtain ⟨_, hcls⟩ := hdecl _ _ hnm
  have host : hostsCtor p (if p.ctorPart = 0 then .ctor else .part p.ctorPart) := by
    split
    · trivial
    · exact ⟨hc, rfl⟩
  have hent := hctor _ host
  -- outcomes of the constructor: Ok carries no data
  have okNil : ∀ r w', CtorRun B fs n init fin fromFelts err creation e args value w (.ok r w') → r = [] := by
    intro r w' h
    unfold CtorRun at h
    split at h
    · cases h
    · obtain ⟨oy, _, ho⟩ := h; exact hfin _ _ _ ho
  constructor
  · rintro o ⟨o1, hl, rfl⟩
    cases hl with
    | ok hc' he =>
      rw [hcls] at hc'; cases hc'
      obtain ⟨args', v', hde, hrun⟩ := (hent _ _ _ _).1 he
      rw [deCtor_ser _ _ hv] at hde; cases hde
      cases okNil _ _ hrun
      exact ⟨_, hrun, by simp [ctorOut, Ext]⟩
    | panic extra hc' he =>
      rw [hcls] at hc'; cases hc'
      obtain ⟨args', v', hde, hrun⟩ := (hent _ _ _ _).1 he
      rw [deCtor_ser _ _ hv] at hde; cases hde
      exact ⟨_, hrun, extra, rfl⟩
  · intro o' ho'
    have he := (hent e (serCtor args value) w o').2 ⟨args, value, deCtor_ser _ _ hv, ho'⟩
    cases o' with
    | ok r w' =>
      cases okNil _ _ ho'
      exact ⟨_, ⟨_, .ok hcls he, rfl⟩, by simp [ctorOut, Ext]⟩
    | panic q => exact ⟨_, ⟨_, .panic [] hcls he, rfl⟩, by simp [ctorOut, Ext]⟩

end ctor

end Hyperdrive.SplitProof
