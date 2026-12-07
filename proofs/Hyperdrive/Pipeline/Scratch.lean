import Hyperdrive.Pipeline.Sim
import Hyperdrive.Memory

/-!
# Dead scratch stores (`crates/hd-lower/src/scratch.rs`), proved

A Lean transcription of the pass and a proof that it preserves the
program's behaviour up to the contents of the 64 scratch bytes.

Transcription. A `u64` liveness mask is a `Live := Nat → Bool` (bit i is
byte i; only i < 64 is ever consulted); `|`, `&`, `& !` are pointwise.
`readsL` / `killsL` / `removableL` are S1 / S2 with each argument
reduced to its literal value, if any (`litOf`). `exprA`, `stmtA`, `blockA`
are `An::expr`, `An::stmt`, `An::block` with the summaries `Tab` (gen,
thru, exit per function) and the context `Ctx` (cur_exit and the
break/continue stack, innermost first). A loop head is `iter F 2`, where
`F` is the round of `An::loop_head`: Rust's loop returns the first head
`h` with `F h ⊆ h` (`rustLoop`); `loopHead_post` shows that `iter F 2` is
such a head and `rustLoop_eq` that Rust's loop returns exactly it. `rwL` is
`rewrite_block`. The summaries are least fixed points computed by rounds
(`tabsOf`); the pass runs (`scratchProg`) when the code starts with
`mstore(64, ..)` (`sfp`, S-setup) and the summaries are post-fixed points
(`conv`, a decidable check: what Rust's loops end with).

Proof. States are `MSt R`: memory bytes plus everything else. `Agree L`
relates states that agree on everything except scratch bytes not in `L`.
The simulation (`sim_stmt`) runs the original program and the rewritten
one side by side, the rewritten one under liveness `λ` (what the pass
computed) and the proof under a smaller liveness `ℓ ≤ λ` (what the call
site actually needs; `mono_stmt`): a dropped `mstore` writes only bytes
that are dead. Function calls use the summaries (`body_exact`: the body's
liveness at entry is at most gen | (L & thru), per byte from
`local_block`), and depth induction lifts it to programs.
-/

namespace Hyperdrive.ScratchProof

open Hyperdrive

/-! ## Liveness masks -/

/-- A `u64` liveness mask: byte `i` (i < 64) is live when `L i`. -/
abbrev Live := Nat → Bool

def L0 : Live := fun _ => false
def LAll : Live := fun _ => true
def lor (a b : Live) : Live := fun i => a i || b i
def land (a b : Live) : Live := fun i => a i && b i
/-- `a & !k` -/
def lminus (a k : Live) : Live := fun i => a i && !k i

/-- `a ⊆ b` on the 64 scratch bytes. -/
def Le (a b : Live) : Prop := ∀ i, i < 64 → a i = true → b i = true

def leB (a b : Live) : Bool := (List.range 64).all fun i => !a i || b i

theorem leB_iff (a b : Live) : leB a b = true ↔ Le a b := by
  unfold leB Le
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi ha
    rcases h i hi with h1 | h1
    · rw [ha] at h1; cases h1
    · exact h1
  · intro h i hi
    cases ha : a i
    · exact Or.inl rfl
    · exact Or.inr (h i hi ha)

/-- `span(p, end)`: the scratch bytes in [p, end). -/
def span (p e : Nat) : Live := fun i => decide (p ≤ i ∧ i < e ∧ i < 64)

/-- `words_at(p, n)`: the scratch bytes of [p, p + n); all when unknown or
when p + n overflows a word. -/
def wordsAt : Option Nat → Option Nat → Live
  | some p, some n => if n = 0 then L0 else if 2 ^ 256 ≤ p + n then LAll else span p (p + n)
  | _, _ => LAll

def slotHash : Name := "hd.slot_hash"
def slotHashWords : Name := "hd.slot_hash_words"
def slotHashWord : Name := "hd.slot_hash_word"

/-- Builtins that read no memory (`no_mem_read`). -/
def noMemRead (f : Name) : Bool :=
  f ∈ ["add", "sub", "mul", "div", "sdiv", "mod", "smod", "exp", "not", "lt", "gt", "slt", "sgt", "eq",
    "iszero", "and", "or", "xor", "byte", "shl", "shr", "sar", "addmod", "mulmod", "signextend",
    "clz", "pop", "msize", "sload", "sstore", "tload", "tstore", "mstore", "mstore8",
    "calldataload", "calldatasize", "calldatacopy", "codecopy", "datacopy", "returndatacopy",
    "returndatasize", "codesize", "callvalue", "caller", "address", "origin", "timestamp", "number",
    "chainid", "coinbase", "gas", "gaslimit", "basefee", "gasprice", "blobbasefee", "blobhash", "blockhash",
    "selfbalance", "balance", "extcodesize", "stop", "invalid", "selfdestruct", "memoryguard",
    "datasize", "dataoffset", "loadimmutable", "setimmutable", "linkersymbol", slotHashWords, slotHashWord]

/-- `w(p, n)` in `reads`. -/
def wAt (a : List (Option Nat)) (p n : Nat) : Live :=
  if p < a.length ∧ n < a.length then wordsAt (a.getD p none) (a.getD n none) else LAll

/-- S1: the scratch bytes a builtin may read, from its arguments' literal
values (`none`: not a literal). -/
def readsL (f : Name) (a : List (Option Nat)) : Live :=
  if f = "mload" ∧ a.length = 1 then wordsAt (a.getD 0 none) (some 32)
  else if f ∈ ["keccak256", "return", "revert", "log0", "log1", "log2", "log3", "log4", slotHash] then wAt a 0 1
  else if f ∈ ["create", "create2"] then wAt a 1 2
  else if f = "call" then wAt a 3 4
  else if f ∈ ["staticcall", "delegatecall"] then wAt a 2 3
  else if f = "mcopy" then wAt a 1 2
  else if noMemRead f then L0
  else LAll

/-- S2: the scratch bytes an `mstore` / `mstore8` at a literal offset writes. -/
def killsAt (n : Nat) : List (Option Nat) → Live
  | [some p, _] => if 2 ^ 256 ≤ p + n then L0 else span p (p + n)
  | _ => L0

def killsN (f : Name) : Nat := if f = "mstore" then 32 else if f = "mstore8" then 1 else 0

def killsL (f : Name) (a : List (Option Nat)) : Live :=
  if killsN f = 0 then L0 else killsAt (killsN f) a

/-- S3: builtins that end the frame. -/
def haltsB (f : Name) : Bool := f ∈ ["return", "revert", "stop", "invalid", "selfdestruct"]

def litOf : Expr → Option Nat
  | .lit v => some v
  | _ => none

/-! ## The analysis -/

/-- Function summaries (S4): which names are functions, and per function the
bytes live at entry with nothing (`gen`) or everything (`thru`) live at its
exits, and the bytes live after any of its call sites (`exit`). -/
structure Tab where
  isFn : Name → Bool
  gen : Name → Live
  thru : Name → Live
  exit : Name → Live

/-- The analysis context: the function's exit set (`cur_exit`) and the
(break, continue) targets of the enclosing loops, innermost first. -/
structure Ctx where
  cur : Live
  brk : List (Live × Live)

def Ctx.push (c : Ctx) (b k : Live) : Ctx := ⟨c.cur, (b, k) :: c.brk⟩

def brkT : List (Live × Live) → Live
  | (b, _) :: _ => b
  | [] => LAll

def contT : List (Live × Live) → Live
  | (_, k) :: _ => k
  | [] => LAll

/-- Live before a call, given live after it and the arguments' literals. -/
def callA (T : Tab) (f : Name) (a : List (Option Nat)) (l : Live) : Live :=
  if T.isFn f then lor (T.gen f) (land l (T.thru f))
  else lor (lminus (if haltsB f then L0 else l) (killsL f a)) (readsL f a)

mutual
/-- `An::expr`: live before `e`, given live after. -/
def exprA (T : Tab) : Expr → Live → Live
  | .lit _, l => l
  | .var _, l => l
  | .call f args, l => argsA T args (callA T f (args.map litOf) l)
/-- Arguments are evaluated right to left: walk them left to right. -/
def argsA (T : Tab) : List Expr → Live → Live
  | [], l => l
  | a :: as, l => argsA T as (exprA T a l)
end

/-- `n` rounds of `head |= F(head)` from 0. -/
def iter (F : Live → Live) : Nat → Live
  | 0 => L0
  | k + 1 => lor (iter F k) (F (iter F k))

mutual
/-- `An::stmt`. -/
def stmtA (T : Tab) (c : Ctx) : Stmt → Live → Live
  | .block ss, l => blockA T c ss l
  | .letv _ (some e), l => exprA T e l
  | .letv _ none, l => l
  | .assign _ e, l => exprA T e l
  | .expr e, l => exprA T e l
  | .if_ cnd b, l => exprA T cnd (lor l (blockA T c b l))
  | .switch e cs d, l => exprA T e (lor (lor (if d.isSome then L0 else l) (casesA T c cs l)) (optA T c d l))
  | .for_ init cnd post body, l =>
      blockA T c init (iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2)
  | .loop_ cnd post body, l =>
      iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body (blockA T c post h)))) 2
  | .brk, _ => brkT c.brk
  | .cont, _ => contT c.brk
  | .leave, _ => c.cur
def blockA (T : Tab) (c : Ctx) : List Stmt → Live → Live
  | [], l => l
  | s :: ss, l => stmtA T c s (blockA T c ss l)
def casesA (T : Tab) (c : Ctx) : List (Word × List Stmt) → Live → Live
  | [], _ => L0
  | (_, b) :: cs, l => lor (blockA T c b l) (casesA T c cs l)
def optA (T : Tab) (c : Ctx) : Option (List Stmt) → Live → Live
  | none, _ => L0
  | some b, l => blockA T c b l
end

/-- One round of `An::loop_head` (S5). -/
def loopF (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) (h : Live) : Live :=
  exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body (blockA T c post h)))

/-- The loop head `loop_head` returns. -/
def loopHead (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) : Live :=
  iter (loopF T c cnd post body l) 2

theorem stmtA_loop (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    stmtA T c (.loop_ cnd post body) l = loopHead T c cnd post body l := by
  simp only [stmtA, loopHead]; rfl

theorem stmtA_for (T : Tab) (c : Ctx) (init : List Stmt) (cnd : Expr) (post body : List Stmt) (l : Live) :
    stmtA T c (.for_ init cnd post body) l = blockA T c init (loopHead T c cnd post body l) := by
  simp only [stmtA, loopHead]; rfl

/-! ## Call sites (the `exit` summary, S4) -/

mutual
/-- Every user call in `e` is followed by bytes within its callee's exit set. -/
def sitesE (T : Tab) : Expr → Live → Bool
  | .lit _, _ => true
  | .var _, _ => true
  | .call f args, l => (!T.isFn f || leB l (T.exit f)) && sitesArgs T args (callA T f (args.map litOf) l)
def sitesArgs (T : Tab) : List Expr → Live → Bool
  | [], _ => true
  | a :: as, l => sitesE T a l && sitesArgs T as (exprA T a l)
end

mutual
def sitesS (T : Tab) (c : Ctx) : Stmt → Live → Bool
  | .block ss, l => sitesL T c ss l
  | .letv _ (some e), l => sitesE T e l
  | .letv _ none, _ => true
  | .assign _ e, l => sitesE T e l
  | .expr e, l => sitesE T e l
  | .if_ cnd b, l => sitesE T cnd (lor l (blockA T c b l)) && sitesL T c b l
  | .switch e cs d, l =>
      sitesE T e (lor (lor (if d.isSome then L0 else l) (casesA T c cs l)) (optA T c d l)) &&
        sitesCases T c cs l && sitesOpt T c d l
  | .for_ init cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      sitesL T c init h && sitesE T cnd (lor l (blockA T (c.push l p) body p)) && sitesL T c post h &&
        sitesL T (c.push l p) body p
  | .loop_ cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      sitesE T cnd (lor l (blockA T (c.push l p) body p)) && sitesL T c post h && sitesL T (c.push l p) body p
  | .brk, _ => true
  | .cont, _ => true
  | .leave, _ => true
def sitesL (T : Tab) (c : Ctx) : List Stmt → Live → Bool
  | [], _ => true
  | s :: ss, l => sitesS T c s (blockA T c ss l) && sitesL T c ss l
def sitesCases (T : Tab) (c : Ctx) : List (Word × List Stmt) → Live → Bool
  | [], _ => true
  | (_, b) :: cs, l => sitesL T c b l && sitesCases T c cs l
def sitesOpt (T : Tab) (c : Ctx) : Option (List Stmt) → Live → Bool
  | none, _ => true
  | some b, l => sitesL T c b l
end

/-! ## The rewrite -/

/-- `removable`: the bytes of `mstore(p, v)` at a literal p <= 32. -/
def removableL (a : List (Option Nat)) : Live :=
  match a with
  | some p :: _ => if p ≤ 32 then killsL "mstore" a else L0
  | _ => L0

/-- `k != 0 && live & k == 0` on the 64 scratch bytes. -/
def deadStore (l k : Live) : Bool :=
  (List.range 64).any (fun i => k i) && (List.range 64).all (fun i => !(l i && k i))

/-- The rewrite of `mstore(a0, a1)` given the bytes live after it. -/
def rwStore (a0 a1 : Expr) (l : Live) : List Stmt :=
  if deadStore l (removableL [litOf a0, litOf a1]) then
    match a1 with
    | .lit _ => []
    | .var _ => []
    | v => [.expr (.call "pop" [v])]
  else [.expr (.call "mstore" [a0, a1])]

mutual
/-- `rewrite_stmt`: the statement rewritten, given the bytes live after it
(`[]`: removed). -/
def rwS (T : Tab) (c : Ctx) : Stmt → Live → List Stmt
  | .expr (.call f [a0, a1]), l => if f = "mstore" then rwStore a0 a1 l else [.expr (.call f [a0, a1])]
  | .block ss, l => [.block (rwL T c ss l)]
  | .if_ cnd b, l => [.if_ cnd (rwL T c b l)]
  | .switch e cs d, l => [.switch e (rwCases T c cs l) (rwOpt T c d l)]
  | .for_ init cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      [.for_ (rwL T c init h) cnd (rwL T c post h) (rwL T (c.push l p) body p)]
  | .loop_ cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      [.loop_ cnd (rwL T c post h) (rwL T (c.push l p) body p)]
  | s, _ => [s]
/-- `rewrite_block`. -/
def rwL (T : Tab) (c : Ctx) : List Stmt → Live → List Stmt
  | [], _ => []
  | s :: ss, l => rwS T c s (blockA T c ss l) ++ rwL T c ss l
def rwCases (T : Tab) (c : Ctx) : List (Word × List Stmt) → Live → List (Word × List Stmt)
  | [], _ => []
  | (v, b) :: cs, l => (v, rwL T c b l) :: rwCases T c cs l
def rwOpt (T : Tab) (c : Ctx) : Option (List Stmt) → Live → Option (List Stmt)
  | none, _ => none
  | some b, l => some (rwL T c b l)
end

/-! ## Monotonicity, byte by byte -/

/-- Byte `i` of `a` implies byte `i` of `b`. -/
def LeAt (i : Nat) (a b : Live) : Prop := a i = true → b i = true

def BrkLeAt (i : Nat) : List (Live × Live) → List (Live × Live) → Prop
  | [], [] => True
  | (b, k) :: xs, (b', k') :: ys => LeAt i b b' ∧ LeAt i k k' ∧ BrkLeAt i xs ys
  | _, _ => False

def CtxLeAt (i : Nat) (c c' : Ctx) : Prop := LeAt i c.cur c'.cur ∧ BrkLeAt i c.brk c'.brk

theorem lor_at {i : Nat} {a b a' b' : Live} (h1 : LeAt i a a') (h2 : LeAt i b b') : LeAt i (lor a b) (lor a' b') := by
  unfold LeAt lor at *
  intro h
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 h)

theorem land_at {i : Nat} {a b a' : Live} (h1 : LeAt i a a') : LeAt i (land a b) (land a' b) := by
  unfold LeAt land at *
  intro h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h1 h.1, h.2⟩

theorem lminus_at {i : Nat} {a k a' : Live} (h1 : LeAt i a a') : LeAt i (lminus a k) (lminus a' k) := by
  unfold LeAt lminus at *
  intro h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h1 h.1, h.2⟩

theorem refl_at (i : Nat) (a : Live) : LeAt i a a := id

theorem callA_at (T : Tab) (f : Name) (a : List (Option Nat)) {i : Nat} {l l' : Live} (h : LeAt i l l') :
    LeAt i (callA T f a l) (callA T f a l') := by
  unfold callA
  split
  · exact lor_at (refl_at _ _) (land_at h)
  · split
    · exact refl_at _ _
    · exact lor_at (lminus_at h) (refl_at _ _)

theorem iter_at {i : Nat} {F F' : Live → Live} (hF : ∀ h h', LeAt i h h' → LeAt i (F h) (F' h')) :
    ∀ k, LeAt i (iter F k) (iter F' k)
  | 0 => refl_at _ _
  | k + 1 => lor_at (iter_at hF k) (hF _ _ (iter_at hF k))

theorem push_at {i : Nat} {c c' : Ctx} {b b' k k' : Live} (hc : CtxLeAt i c c') (hb : LeAt i b b')
    (hk : LeAt i k k') : CtxLeAt i (c.push b k) (c'.push b' k') :=
  ⟨hc.1, hb, hk, hc.2⟩

theorem brkT_at {i : Nat} : ∀ {x y : List (Live × Live)}, BrkLeAt i x y → LeAt i (brkT x) (brkT y)
  | [], [], _ => refl_at _ _
  | (_, _) :: _, (_, _) :: _, h => h.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem contT_at {i : Nat} : ∀ {x y : List (Live × Live)}, BrkLeAt i x y → LeAt i (contT x) (contT y)
  | [], [], _ => refl_at _ _
  | (_, _) :: _, (_, _) :: _, h => h.2.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

mutual
theorem mono_expr (T : Tab) (i : Nat) : ∀ (e : Expr) (l l' : Live), LeAt i l l' → LeAt i (exprA T e l) (exprA T e l')
  | .lit _, _, _, h => h
  | .var _, _, _, h => h
  | .call f args, l, l', h => by
    simp only [exprA]
    exact mono_args T i args _ _ (callA_at T f _ h)
theorem mono_args (T : Tab) (i : Nat) : ∀ (es : List Expr) (l l' : Live), LeAt i l l' → LeAt i (argsA T es l) (argsA T es l')
  | [], _, _, h => h
  | a :: as, l, l', h => by
    simp only [argsA]
    exact mono_args T i as _ _ (mono_expr T i a l l' h)
end

mutual
theorem mono_stmt (T : Tab) (i : Nat) : ∀ (s : Stmt) (c c' : Ctx) (l l' : Live), CtxLeAt i c c' → LeAt i l l' →
    LeAt i (stmtA T c s l) (stmtA T c' s l')
  | .block ss, c, c', l, l', hc, hl => by simp only [stmtA]; exact mono_block T i ss c c' l l' hc hl
  | .letv _ (some e), _, _, l, l', _, hl => by simp only [stmtA]; exact mono_expr T i e l l' hl
  | .letv _ none, _, _, _, _, _, hl => by simp only [stmtA]; exact hl
  | .assign _ e, _, _, l, l', _, hl => by simp only [stmtA]; exact mono_expr T i e l l' hl
  | .expr e, _, _, l, l', _, hl => by simp only [stmtA]; exact mono_expr T i e l l' hl
  | .if_ cnd b, c, c', l, l', hc, hl => by
    simp only [stmtA]
    exact mono_expr T i cnd _ _ (lor_at hl (mono_block T i b c c' l l' hc hl))
  | .switch e cs d, c, c', l, l', hc, hl => by
    simp only [stmtA]
    apply mono_expr T i e
    refine lor_at (lor_at ?_ (mono_cases T i cs c c' l l' hc hl)) (mono_opt T i d c c' l l' hc hl)
    cases d
    · exact hl
    · exact refl_at _ _
  | .for_ init cnd post body, c, c', l, l', hc, hl => by
    simp only [stmtA]
    apply mono_block T i init c c' _ _ hc
    apply iter_at
    intro h h' hh
    have hp := mono_block T i post c c' h h' hc hh
    exact mono_expr T i cnd _ _ (lor_at hl (mono_block T i body _ _ _ _ (push_at hc hl hp) hp))
  | .loop_ cnd post body, c, c', l, l', hc, hl => by
    simp only [stmtA]
    apply iter_at
    intro h h' hh
    have hp := mono_block T i post c c' h h' hc hh
    exact mono_expr T i cnd _ _ (lor_at hl (mono_block T i body _ _ _ _ (push_at hc hl hp) hp))
  | .brk, _, _, _, _, hc, _ => by simp only [stmtA]; exact brkT_at hc.2
  | .cont, _, _, _, _, hc, _ => by simp only [stmtA]; exact contT_at hc.2
  | .leave, _, _, _, _, hc, _ => by simp only [stmtA]; exact hc.1
theorem mono_block (T : Tab) (i : Nat) : ∀ (ss : List Stmt) (c c' : Ctx) (l l' : Live), CtxLeAt i c c' → LeAt i l l' →
    LeAt i (blockA T c ss l) (blockA T c' ss l')
  | [], _, _, _, _, _, hl => hl
  | s :: ss, c, c', l, l', hc, hl => by
    simp only [blockA]
    exact mono_stmt T i s c c' _ _ hc (mono_block T i ss c c' l l' hc hl)
theorem mono_cases (T : Tab) (i : Nat) : ∀ (cs : List (Word × List Stmt)) (c c' : Ctx) (l l' : Live), CtxLeAt i c c' →
    LeAt i l l' → LeAt i (casesA T c cs l) (casesA T c' cs l')
  | [], _, _, _, _, _, _ => refl_at _ _
  | (_, b) :: cs, c, c', l, l', hc, hl => by
    simp only [casesA]
    exact lor_at (mono_block T i b c c' l l' hc hl) (mono_cases T i cs c c' l l' hc hl)
theorem mono_opt (T : Tab) (i : Nat) : ∀ (d : Option (List Stmt)) (c c' : Ctx) (l l' : Live), CtxLeAt i c c' →
    LeAt i l l' → LeAt i (optA T c d l) (optA T c' d l')
  | none, _, _, _, _, _, _ => refl_at _ _
  | some b, c, c', l, l', hc, hl => by
    simp only [optA]
    exact mono_block T i b c c' l l' hc hl
end

/-! ## Consequences: monotonicity, loop heads, exact summaries -/

/-- `c ≤ c'` on the 64 scratch bytes. -/
def CtxLe (c c' : Ctx) : Prop := ∀ i, i < 64 → CtxLeAt i c c'

theorem brk_refl (i : Nat) : ∀ x : List (Live × Live), BrkLeAt i x x
  | [] => trivial
  | (_, _) :: xs => ⟨refl_at _ _, refl_at _ _, brk_refl i xs⟩

theorem ctx_refl (c : Ctx) : CtxLe c c := fun i _ => ⟨refl_at _ _, brk_refl i _⟩

theorem ctxLe_push {c c' : Ctx} {b b' k k' : Live} (hc : CtxLe c c') (hb : Le b b') (hk : Le k k') :
    CtxLe (c.push b k) (c'.push b' k') := fun i hi => push_at (hc i hi) (hb i hi) (hk i hi)

theorem le_refl' (a : Live) : Le a a := fun _ _ h => h

theorem le_trans' {a b c : Live} (h1 : Le a b) (h2 : Le b c) : Le a c := fun i hi h => h2 i hi (h1 i hi h)

theorem le_lor_left (a b : Live) : Le a (lor a b) := fun i _ h => by simp [lor, h]

theorem le_lor_right (a b : Live) : Le b (lor a b) := fun i _ h => by simp [lor, h]

theorem le_L0 (a : Live) : Le L0 a := fun _ _ h => by simp [L0] at h

theorem lor_le {a b c : Live} (h1 : Le a c) (h2 : Le b c) : Le (lor a b) c := fun i hi h => by
  simp only [lor, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h1 i hi h
  · exact h2 i hi h

theorem lor_mono {a b a' b' : Live} (h1 : Le a a') (h2 : Le b b') : Le (lor a b) (lor a' b') :=
  fun i hi => lor_at (h1 i hi) (h2 i hi)

theorem exprA_le (T : Tab) (e : Expr) {l l' : Live} (h : Le l l') : Le (exprA T e l) (exprA T e l') :=
  fun i hi => mono_expr T i e l l' (h i hi)

theorem argsA_le (T : Tab) (es : List Expr) {l l' : Live} (h : Le l l') : Le (argsA T es l) (argsA T es l') :=
  fun i hi => mono_args T i es l l' (h i hi)

theorem callA_le (T : Tab) (f : Name) (a : List (Option Nat)) {l l' : Live} (h : Le l l') :
    Le (callA T f a l) (callA T f a l') := fun i hi => callA_at T f a (h i hi)

theorem stmtA_le (T : Tab) (s : Stmt) {c c' : Ctx} {l l' : Live} (hc : CtxLe c c') (h : Le l l') :
    Le (stmtA T c s l) (stmtA T c' s l') := fun i hi => mono_stmt T i s c c' l l' (hc i hi) (h i hi)

theorem blockA_le (T : Tab) (ss : List Stmt) {c c' : Ctx} {l l' : Live} (hc : CtxLe c c') (h : Le l l') :
    Le (blockA T c ss l) (blockA T c' ss l') := fun i hi => mono_block T i ss c c' l l' (hc i hi) (h i hi)

theorem loopHead_le (T : Tab) {c c' : Ctx} (cnd : Expr) (post body : List Stmt) {l l' : Live}
    (hc : CtxLe c c') (h : Le l l') : Le (loopHead T c cnd post body l) (loopHead T c' cnd post body l') := by
  have := stmtA_le T (.loop_ cnd post body) hc h
  rwa [stmtA_loop, stmtA_loop] at this

/-- Two rounds reach the loop head: `F` of it adds nothing (S5). Byte by
byte, a round is a monotone function of that byte alone, so a byte not in
the head after two rounds was not added by the first and is never added. -/
theorem iter_post {F : Live → Live} (hF : ∀ i h h', LeAt i h h' → LeAt i (F h) (F h')) :
    ∀ i, F (iter F 2) i = true → iter F 2 i = true := by
  intro i hi
  cases h2 : iter F 2 i
  · exfalso
    have h2' := h2
    simp only [iter, lor, Bool.or_eq_false_iff] at h2'
    obtain ⟨⟨_, h0⟩, _⟩ := h2'
    have hle : LeAt i (iter F 2) L0 := fun h => by rw [h2] at h; cases h
    have := hF i _ _ hle hi
    have h0' : F L0 i = false := h0
    rw [h0'] at this
    cases this
  · rfl

theorem loopF_at (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    ∀ i h h', LeAt i h h' → LeAt i (loopF T c cnd post body l h) (loopF T c cnd post body l h') := by
  intro i h h' hh
  have hc : CtxLeAt i c c := ⟨refl_at _ _, brk_refl i _⟩
  have hp := mono_block T i post c c h h' hc hh
  exact mono_expr T i cnd _ _ (lor_at (refl_at _ _) (mono_block T i body _ _ _ _ (push_at hc (refl_at _ _) hp) hp))

theorem loopHead_post (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    Le (loopF T c cnd post body l (loopHead T c cnd post body l)) (loopHead T c cnd post body l) :=
  fun i _ h => iter_post (loopF_at T c cnd post body l) i h

/-- **Exact summaries (S4).** With the function's exits and its result both
`L`, the bytes live at its entry are at most gen | (L & thru), where gen
and thru are post-fixed points of the body with nothing / everything live
at its exits: byte by byte, the analysis of a byte depends on that byte of
`L` alone. -/
theorem body_exact (T : Tab) (body : List Stmt) (g t L : Live)
    (hg : Le (blockA T ⟨L0, []⟩ body L0) g) (ht : Le (blockA T ⟨LAll, []⟩ body LAll) t) :
    Le (blockA T ⟨L, []⟩ body L) (lor g (land L t)) := by
  intro i hi h
  cases hL : L i
  · have hle : LeAt i L L0 := fun h' => by rw [hL] at h'; cases h'
    have := mono_block T i body ⟨L, []⟩ ⟨L0, []⟩ L L0 ⟨hle, trivial⟩ hle h
    simp [lor, hg i hi this]
  · have hle : LeAt i L LAll := fun _ => rfl
    have := mono_block T i body ⟨L, []⟩ ⟨LAll, []⟩ L LAll ⟨hle, trivial⟩ hle h
    simp [lor, land, hL, ht i hi this]

/-! ## Literal arguments -/

/-- The arguments' literal knowledge `a` is consistent with their values. -/
def Compat : List (Option Nat) → List Nat → Prop
  | [], [] => True
  | o :: os, v :: vs => (o = none ∨ o = some v) ∧ Compat os vs
  | _, _ => False

theorem compat_length : ∀ {a : List (Option Nat)} {vs : List Nat}, Compat a vs → a.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [compat_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem compat_getD : ∀ {a : List (Option Nat)} {vs : List Nat}, Compat a vs → ∀ k,
    a.getD k none = none ∨ a.getD k none = (vs.map some).getD k none
  | [], [], _, _ => Or.inl rfl
  | o :: os, v :: vs, h, 0 => by
    rcases h.1 with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h1])
  | _ :: _, _ :: _, h, k + 1 => by simpa using compat_getD h.2 k
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem wordsAt_none_left (o : Option Nat) : wordsAt none o = LAll := by cases o <;> rfl

theorem wordsAt_none_right (o : Option Nat) : wordsAt o none = LAll := by
  cases o <;> rfl

theorem wordsAt_compat {o1 o2 k1 k2 : Option Nat} (h1 : o1 = none ∨ o1 = k1) (h2 : o2 = none ∨ o2 = k2) :
    Le (wordsAt k1 k2) (wordsAt o1 o2) := by
  rcases h1 with rfl | rfl
  · rw [wordsAt_none_left]; exact fun _ _ _ => rfl
  · rcases h2 with rfl | rfl
    · rw [wordsAt_none_right]; exact fun _ _ _ => rfl
    · exact le_refl' _

theorem wAt_compat {a : List (Option Nat)} {vs : List Nat} (hc : Compat a vs) (p n : Nat) :
    Le (wAt (vs.map some) p n) (wAt a p n) := by
  have hl := compat_length hc
  unfold wAt
  simp only [List.length_map, hl]
  split
  · exact wordsAt_compat (compat_getD hc p) (compat_getD hc n)
  · exact le_refl' _

theorem reads_compat {a : List (Option Nat)} {vs : List Nat} (hc : Compat a vs) (f : Name) :
    Le (readsL f (vs.map some)) (readsL f a) := by
  have hl := compat_length hc
  unfold readsL
  simp only [List.length_map, hl]
  split
  · exact wordsAt_compat (compat_getD hc 0) (Or.inr rfl)
  · split
    · exact wAt_compat hc 0 1
    · split
      · exact wAt_compat hc 1 2
      · split
        · exact wAt_compat hc 3 4
        · split
          · exact wAt_compat hc 2 3
          · split
            · exact wAt_compat hc 1 2
            · exact le_refl' _

theorem kills_compat {a : List (Option Nat)} {vs : List Nat} (hc : Compat a vs) (f : Name) :
    Le (killsL f a) (killsL f (vs.map some)) := by
  unfold killsL
  split
  · exact le_refl' _
  · generalize killsN f = n
    match a, vs, hc with
    | [some p, o1], [p', v1], hc =>
      obtain ⟨h0, h1, _⟩ := hc
      rcases h0 with h0 | h0
      · cases h0
      · cases h0
        exact le_refl' _
    | [none, _], _, _ => exact le_L0 _
    | [], _, _ => exact le_L0 _
    | [_], _, _ => exact fun i _ h => by simp [killsAt, L0] at h
    | _ :: _ :: _ :: _, _, _ => exact fun i _ h => by simp [killsAt, L0] at h

theorem lminus_anti {a k k' : Live} (h : Le k k') : Le (lminus a k') (lminus a k) := by
  intro i hi hx
  simp only [lminus, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
  refine ⟨hx.1, ?_⟩
  cases hk : k i
  · rfl
  · rw [h i hi hk] at hx; exact hx.2

theorem callA_compat (T : Tab) (f : Name) {a : List (Option Nat)} {vs : List Nat} (hc : Compat a vs) (l : Live) :
    Le (callA T f (vs.map some) l) (callA T f a l) := by
  unfold callA
  split
  · exact le_refl' _
  · exact lor_mono (lminus_anti (kills_compat hc f)) (reads_compat hc f)

/-! ## States, agreement, hypotheses -/

/-- A world state: memory bytes, and everything else (storage, msize,
return data, logs, ...). -/
structure MSt (R : Type) where
  mem : Nat → Nat
  rest : R

variable {R H : Type}

/-- Equal, except possibly on scratch bytes (below 64) not in `L`. -/
def Agree (L : Live) (s s' : MSt R) : Prop :=
  s.rest = s'.rest ∧ ∀ a, (64 ≤ a ∨ L a = true) → s.mem a = s'.mem a

/-- Equal except possibly on the 64 scratch bytes: what the pass preserves
once the code has ended (EVM memory does not outlive the frame). -/
def ScratchEq (s s' : MSt R) : Prop := Agree L0 s s'

theorem agree_refl (L : Live) (s : MSt R) : Agree L s s := ⟨rfl, fun _ _ => rfl⟩

theorem agree_anti {L L' : Live} {s s' : MSt R} (h : Agree L s s') (hl : Le L' L) : Agree L' s s' := by
  refine ⟨h.1, fun a ha => h.2 a ?_⟩
  rcases ha with ha | ha
  · exact Or.inl ha
  · by_cases h64 : 64 ≤ a
    · exact Or.inl h64
    · exact Or.inr (hl a (by omega) ha)

/-- Results agree: the same values and `L`-agreeing states, or the same
halt (after which nothing is live). -/
def ResAgree (L : Live) : Res (MSt R) H → Res (MSt R) H → Prop
  | .val s vs, .val s' vs' => vs' = vs ∧ Agree L s s'
  | .halt s h, .halt s' h' => h' = h ∧ Agree L0 s s'
  | _, _ => False

/-- `big`: memory covers at least 96 bytes (a property of the non-memory
state, msize). It holds from solc's `mstore(64, ..)` on. -/
def BigRes (big : R → Prop) : Res (MSt R) H → Prop
  | .val s _ => big s.rest
  | .halt _ _ => True

/-- What the pass assumes of the builtins `B` (the runtime library, the
memory part grounded in `MemoryProof.Spec`):

- `ni` (S1, S2, S3): a builtin's result depends only on the memory bytes in
  its read set and on the rest of the state, it leaves the bytes it does not
  write as they were, and it writes every byte of its kill set (the same
  bytes in both runs). So from states agreeing on (L minus kills) plus
  reads, results agree on `L`; a halting builtin returns no value (it is
  analysed with nothing live after it).
- `big`: no builtin shrinks memory.
- `fp`: after `mstore(64, v)` memory covers 96 bytes.
- `store`: once memory covers 96 bytes, `mstore(p, v)` with p <= 32 is the
  EVM's byte update `Spec.mstore` and changes nothing else (no expansion).
- `pop`: `pop(v)` does nothing. -/
structure ScratchHyp (B : Oracle (MSt R) H) (big : R → Prop) : Prop where
  ni : ∀ f vs s s' r L, B f vs s r →
    Agree (lor (lminus (if haltsB f then L0 else L) (killsL f (vs.map some))) (readsL f (vs.map some))) s s' →
    ∃ r', B f vs s' r' ∧ ResAgree L r r'
  grow : ∀ f vs s s1 vs1, B f vs s (.val s1 vs1) → big s.rest → big s1.rest
  fp : ∀ vs s s1 vs1, B "mstore" (64 :: vs) s (.val s1 vs1) → big s1.rest
  store : ∀ p v s r, big s.rest → p ≤ 32 → B "mstore" [p, v] s r →
    r = .val ⟨MemoryProof.Spec.mstore s.mem p v, s.rest⟩ []
  pop : ∀ v s, B "pop" [v] s (.val s [])

/-- The oracle-level simulation the statement proof needs from calls:
original calls `O` are matched by rewritten ones `O'`. -/
def OCall (T : Tab) (big : R → Prop) (O O' : Oracle (MSt R) H) : Prop :=
  ∀ f vs s s' r L, O f vs s r → big s.rest → Agree (callA T f (vs.map some) L) s s' →
    (T.isFn f = true → Le L (T.exit f)) → ∃ r', O' f vs s' r' ∧ ResAgree L r r' ∧ BigRes big r

theorem lit_inv {O : Oracle (MSt R) H} {y : Name → Word} {s : MSt R} {v : Word} {r : Res (MSt R) H}
    (h : Ev O y s (.one (.lit v)) r) : r = .val s [v] := by
  cases h; rfl

theorem args_compat {O : Oracle (MSt R) H} {y : Name → Word} :
    ∀ {es : List Expr} {s s1 : MSt R} {vs : List Word}, Ev O y s (.args es) (.val s1 vs) → Compat (es.map litOf) vs
  | [], _, _, _, h => by cases h; trivial
  | e :: es, _, _, _, h => by
    cases h with
    | cons ha he =>
      refine ⟨?_, args_compat ha⟩
      cases e with
      | lit c => cases he; exact Or.inr rfl
      | var _ => exact Or.inl rfl
      | call _ _ => exact Or.inl rfl

/-! ## Expressions -/

/-- The goal of the expression simulation, by kind of code. -/
def EvGoal (T : Tab) (big : R → Prop) (O' : Oracle (MSt R) H) (y : Name → Word) (s : MSt R)
    (r : Res (MSt R) H) : Code → Prop
  | .one e => ∀ (s' : MSt R) (ℓ lr : Live), Le ℓ lr → sitesE T e lr = true → Agree (exprA T e ℓ) s s' →
      ∃ r', Ev O' y s' (.one e) r' ∧ ResAgree ℓ r r' ∧ BigRes big r
  | .args es => ∀ (s' : MSt R) (ℓ lr : Live), Le ℓ lr → sitesArgs T es lr = true → Agree (argsA T es ℓ) s s' →
      ∃ r', Ev O' y s' (.args es) r' ∧ ResAgree ℓ r r' ∧ BigRes big r

theorem ev_sim {T : Tab} {big : R → Prop} {O O' : Oracle (MSt R) H} (hO : OCall T big O O')
    {y : Name → Word} {s : MSt R} {k : Code} {r : Res (MSt R) H} (h : Ev O y s k r) :
    big s.rest → EvGoal T big O' y s r k := by
  induction h with
  | lit =>
    intro hb s' ℓ lr _ _ ha
    exact ⟨_, .lit, ⟨rfl, ha⟩, hb⟩
  | var =>
    intro hb s' ℓ lr _ _ ha
    exact ⟨_, .var, ⟨rfl, ha⟩, hb⟩
  | @call st st1 f args vs r ha ho iha =>
    intro hb s' ℓ lr hle hs hag
    simp only [sitesE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    simp only [exprA] at hag
    obtain ⟨r1, e1, hr1, hb1⟩ := iha hb s' _ _ (callA_le T f _ hle) hs.2 hag
    cases r1 with
    | halt => simp [ResAgree] at hr1
    | val s1' vs' =>
      obtain ⟨rfl, hag1⟩ := hr1
      have hag2 := agree_anti hag1 (callA_compat T f (args_compat ha) ℓ)
      have hfn : T.isFn f = true → Le ℓ (T.exit f) := by
        intro hf
        rcases hs.1 with h1 | h1
        · rw [hf] at h1; cases h1
        · exact le_trans' hle ((leB_iff _ _).1 h1)
      obtain ⟨r', e', hr', hb'⟩ := hO f _ st1 s1' r ℓ ho hb1 hag2 hfn
      exact ⟨r', .call e1 e', hr', hb'⟩
  | @callHalt st st1 f args hh ha iha =>
    intro hb s' ℓ lr hle hs hag
    simp only [sitesE, Bool.and_eq_true] at hs
    simp only [exprA] at hag
    obtain ⟨r1, e1, hr1, _⟩ := iha hb s' _ _ (callA_le T f _ hle) hs.2 hag
    cases r1 with
    | val => simp [ResAgree] at hr1
    | halt s1' h' =>
      obtain ⟨rfl, hag1⟩ := hr1
      exact ⟨_, .callHalt e1, ⟨rfl, hag1⟩, trivial⟩
  | nil =>
    intro hb s' ℓ lr _ _ ha
    exact ⟨_, .nil, ⟨rfl, ha⟩, hb⟩
  | @cons st st1 st2 e es vs v hes he ihes ihe =>
    intro hb s' ℓ lr hle hs hag
    simp only [sitesArgs, Bool.and_eq_true] at hs
    simp only [argsA] at hag
    obtain ⟨r1, e1, hr1, hb1⟩ := ihes hb s' _ _ (exprA_le T e hle) hs.2 hag
    cases r1 with
    | halt => simp [ResAgree] at hr1
    | val s1' vs' =>
      obtain ⟨rfl, hag1⟩ := hr1
      obtain ⟨r2, e2, hr2, hb2⟩ := ihe hb1 s1' ℓ lr hle hs.1 hag1
      cases r2 with
      | halt => simp [ResAgree] at hr2
      | val s2' vs2 =>
        obtain ⟨rfl, hag2⟩ := hr2
        exact ⟨_, .cons e1 e2, ⟨rfl, hag2⟩, hb2⟩
  | @haltTail st st1 e es hh hes ihes =>
    intro hb s' ℓ lr hle hs hag
    simp only [sitesArgs, Bool.and_eq_true] at hs
    simp only [argsA] at hag
    obtain ⟨r1, e1, hr1, _⟩ := ihes hb s' _ _ (exprA_le T e hle) hs.2 hag
    cases r1 with
    | val => simp [ResAgree] at hr1
    | halt s1' h' =>
      obtain ⟨rfl, hag1⟩ := hr1
      exact ⟨_, .haltTail e1, ⟨rfl, hag1⟩, trivial⟩
  | @haltHead st st1 st2 e es vs hh hes he ihes ihe =>
    intro hb s' ℓ lr hle hs hag
    simp only [sitesArgs, Bool.and_eq_true] at hs
    simp only [argsA] at hag
    obtain ⟨r1, e1, hr1, hb1⟩ := ihes hb s' _ _ (exprA_le T e hle) hs.2 hag
    cases r1 with
    | halt => simp [ResAgree] at hr1
    | val s1' vs' =>
      obtain ⟨rfl, hag1⟩ := hr1
      obtain ⟨r2, e2, hr2, _⟩ := ihe hb1 s1' ℓ lr hle hs.1 hag1
      cases r2 with
      | val => simp [ResAgree] at hr2
      | halt s2' h' =>
        obtain ⟨rfl, hag2⟩ := hr2
        exact ⟨_, .haltHead e1 e2, ⟨rfl, hag2⟩, trivial⟩

theorem ev_one {T : Tab} {big : R → Prop} {O O' : Oracle (MSt R) H} (hO : OCall T big O O')
    {y : Name → Word} {s s' : MSt R} {e : Expr} {r : Res (MSt R) H} (h : Ev O y s (.one e) r)
    (hb : big s.rest) {ℓ lr : Live} (hle : Le ℓ lr) (hs : sitesE T e lr = true) (hag : Agree (exprA T e ℓ) s s') :
    ∃ r', Ev O' y s' (.one e) r' ∧ ResAgree ℓ r r' ∧ BigRes big r :=
  ev_sim hO h hb s' ℓ lr hle hs hag

/-! ## Statements: helpers -/

theorem blkY_app {O : Oracle (MSt R) H} {y : Name → Word} {st : MSt R} {l1 l2 : List Stmt} {y1 st1}
    {o : OutY (MSt R) H} (h1 : ExecY O y st (.block l1) (.normal y1 st1)) (h2 : ExecY O y1 st1 (.block l2) o) :
    ExecY O y st (.block (l1 ++ l2)) o := by
  induction l1 generalizing y st with
  | nil => cases h1; exact h2
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt _ hab => simp [OutY.abrupt] at hab

theorem blkY_app_abrupt {O : Oracle (MSt R) H} {y : Name → Word} {st : MSt R} {l1 l2 : List Stmt}
    {o : OutY (MSt R) H} (h1 : ExecY O y st (.block l1) o) (ho : o.abrupt) : ExecY O y st (.block (l1 ++ l2)) o := by
  induction l1 generalizing y st with
  | nil => cases h1; simp [OutY.abrupt] at ho
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt hs hab => exact .blockAbrupt hs hab

theorem wrap1 {O : Oracle (MSt R) H} {y : Name → Word} {st : MSt R} {s : Stmt} {o : OutY (MSt R) H}
    (h : ExecY O y st s o) : ExecY O y st (.block [s]) o := by
  cases o with
  | normal y1 st1 => exact .blockCons h .blockNil
  | _ => exact .blockAbrupt h (by simp [OutY.abrupt])

theorem unwrap1 {O : Oracle (MSt R) H} {y : Name → Word} {st : MSt R} {s : Stmt} {o : OutY (MSt R) H}
    (h : ExecY O y st (.block [s]) o) : ExecY O y st s o := by
  cases h with
  | blockCons hs hn => cases hn; exact hs
  | blockAbrupt hs _ => exact hs

/-- Outcomes agree: same kind and environment; states agree on what is live
at the outcome's target (after the statement, the loop's exit or post
block, the function's exits; nothing after a halt). -/
def OutAgree (c : Ctx) (ℓ : Live) : OutY (MSt R) H → OutY (MSt R) H → Prop
  | .normal y s, .normal y' s' => y' = y ∧ Agree ℓ s s'
  | .brk y s, .brk y' s' => y' = y ∧ Agree (brkT c.brk) s s'
  | .cont y s, .cont y' s' => y' = y ∧ Agree (contT c.brk) s s'
  | .leave y s, .leave y' s' => y' = y ∧ Agree c.cur s s'
  | .halt s h, .halt s' h' => h' = h ∧ Agree L0 s s'
  | _, _ => False

def BigOut (big : R → Prop) : OutY (MSt R) H → Prop
  | .normal _ s => big s.rest
  | .brk _ s => big s.rest
  | .cont _ s => big s.rest
  | .leave _ s => big s.rest
  | .halt _ _ => True

theorem outAgree_normal {c : Ctx} {ℓ : Live} {y : Name → Word} {st : MSt R} {o' : OutY (MSt R) H}
    (h : OutAgree c ℓ (.normal y st) o') : ∃ st', o' = .normal y st' ∧ Agree ℓ st st' := by
  cases o' with
  | normal y' st' => obtain ⟨rfl, h⟩ := h; exact ⟨st', rfl, h⟩
  | _ => exact h.elim

theorem outAgree_abrupt {c : Ctx} {ℓ ℓ' : Live} {o o' : OutY (MSt R) H} (ho : o.abrupt)
    (h : OutAgree c ℓ o o') : OutAgree c ℓ' o o' ∧ o'.abrupt := by
  cases o <;> cases o' <;> simp [OutAgree, OutY.abrupt] at h ho ⊢ <;> exact h

/-- For `leave` and halts only the function's exits matter. -/
theorem outAgree_exit {c c' : Ctx} {ℓ ℓ' : Live} {o o' : OutY (MSt R) H} (ho : o.exit) (hc : c.cur = c'.cur)
    (h : OutAgree c ℓ o o') : OutAgree c' ℓ' o o' ∧ o'.exit := by
  cases o <;> cases o' <;> simp [OutAgree, OutY.exit] at h ho ⊢ <;> (try rw [← hc]) <;> exact h

/-- A body outcome after which the loop's post block runs. -/
theorem outAgree_next {c : Ctx} {ℓ : Live} {ob ob' : OutY (MSt R) H} {y2 : Name → Word} {st2 : MSt R}
    {big : R → Prop} (h : OutAgree c ℓ ob ob') (hn : ob.next y2 st2) (hk : contT c.brk = ℓ) (hb : BigOut big ob) :
    ∃ st2', ob'.next y2 st2' ∧ Agree ℓ st2 st2' ∧ big st2.rest := by
  cases ob with
  | normal y st =>
    obtain ⟨rfl, rfl⟩ := hn
    cases ob' with
    | normal y' st' => obtain ⟨rfl, ha⟩ := h; exact ⟨st', ⟨rfl, rfl⟩, ha, hb⟩
    | _ => exact h.elim
  | cont y st =>
    obtain ⟨rfl, rfl⟩ := hn
    cases ob' with
    | cont y' st' => obtain ⟨rfl, ha⟩ := h; rw [hk] at ha; exact ⟨st', ⟨rfl, rfl⟩, ha, hb⟩
    | _ => exact h.elim
  | brk => exact hn.elim
  | leave => exact hn.elim
  | halt => exact hn.elim

/-! ## The rewrite, unfolded -/

theorem rwS_expr (T : Tab) (c : Ctx) (e : Expr) (l : Live) :
    rwS T c (.expr e) l = [.expr e] ∨ ∃ a0 a1, e = .call "mstore" [a0, a1] ∧
      deadStore l (removableL [litOf a0, litOf a1]) = true ∧
      rwS T c (.expr e) l = (match a1 with
        | .lit _ => []
        | .var _ => []
        | v => [.expr (.call "pop" [v])]) := by
  cases e with
  | lit => exact Or.inl rfl
  | var => exact Or.inl rfl
  | call f args =>
    match args with
    | [] => exact Or.inl rfl
    | [_] => exact Or.inl rfl
    | _ :: _ :: _ :: _ => exact Or.inl rfl
    | [a0, a1] =>
      by_cases hf : f = "mstore"
      · subst hf
        by_cases hd : deadStore l (removableL [litOf a0, litOf a1]) = true
        · refine Or.inr ⟨a0, a1, rfl, hd, ?_⟩
          simp only [rwS, ite_true, rwStore, hd]
        · refine Or.inl ?_
          simp only [rwS, ite_true, rwStore, hd]
          simp
      · refine Or.inl ?_
        simp only [rwS, hf, ite_false]

theorem rwS_loop (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    rwS T c (.loop_ cnd post body) l =
      [.loop_ cnd (rwL T c post (loopHead T c cnd post body l))
        (rwL T (c.push l (blockA T c post (loopHead T c cnd post body l))) body
          (blockA T c post (loopHead T c cnd post body l)))] := rfl

theorem rwS_for (T : Tab) (c : Ctx) (init : List Stmt) (cnd : Expr) (post body : List Stmt) (l : Live) :
    rwS T c (.for_ init cnd post body) l =
      [.for_ (rwL T c init (loopHead T c cnd post body l)) cnd (rwL T c post (loopHead T c cnd post body l))
        (rwL T (c.push l (blockA T c post (loopHead T c cnd post body l))) body
          (blockA T c post (loopHead T c cnd post body l)))] := rfl

theorem sitesS_loop (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    sitesS T c (.loop_ cnd post body) l =
      (sitesE T cnd (lor l (blockA T (c.push l (blockA T c post (loopHead T c cnd post body l))) body
          (blockA T c post (loopHead T c cnd post body l)))) &&
        sitesL T c post (loopHead T c cnd post body l) &&
        sitesL T (c.push l (blockA T c post (loopHead T c cnd post body l))) body
          (blockA T c post (loopHead T c cnd post body l))) := rfl

theorem sitesS_for (T : Tab) (c : Ctx) (init : List Stmt) (cnd : Expr) (post body : List Stmt) (l : Live) :
    sitesS T c (.for_ init cnd post body) l =
      (sitesL T c init (loopHead T c cnd post body l) && sitesS T c (.loop_ cnd post body) l) := by
  rw [sitesS_loop]
  simp only [sitesS, Bool.and_assoc]
  rfl

theorem select_le (T : Tab) (c : Ctx) (v : Word) (l : Live) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)) (b : List Stmt), select v cs d = some b →
      Le (blockA T c b l) (lor (casesA T c cs l) (optA T c d l))
  | [], d, b, h => by
    simp only [select] at h
    subst h
    exact le_lor_right _ _
  | (u, b') :: cs, d, b, h => by
    simp only [select] at h
    simp only [casesA]
    split at h
    · cases h
      exact le_trans' (le_lor_left _ _) (le_lor_left _ _)
    · have := select_le T c v l cs d b h
      intro i hi hx
      have := this i hi hx
      simp only [lor, Bool.or_eq_true] at this ⊢
      rcases this with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1

theorem select_rw (T : Tab) (c : Ctx) (v : Word) (l : Live) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)),
      select v (rwCases T c cs l) (rwOpt T c d l) = (select v cs d).map (fun b => rwL T c b l)
  | [], none => rfl
  | [], some _ => rfl
  | (u, b) :: cs, d => by
    simp only [rwCases, select]
    split
    · rfl
    · exact select_rw T c v l cs d

theorem select_sites (T : Tab) (c : Ctx) (v : Word) (l : Live) :
    ∀ (cs : List (Word × List Stmt)) (d : Option (List Stmt)) (b : List Stmt), select v cs d = some b →
      sitesCases T c cs l = true → sitesOpt T c d l = true → sitesL T c b l = true
  | [], d, b, h, _, hd => by
    simp only [select] at h
    subst h
    exact hd
  | (u, b') :: cs, d, b, h, hc, hd => by
    simp only [select] at h
    simp only [sitesCases, Bool.and_eq_true] at hc
    split at h
    · cases h; exact hc.1
    · exact select_sites T c v l cs d b h hc.2 hd

theorem select_none : ∀ {v : Word} {cs : List (Word × List Stmt)} {d : Option (List Stmt)},
    select v cs d = none → d = none
  | _, [], _, h => h
  | v, (u, _) :: cs, d, h => by
    simp only [select] at h
    split at h
    · cases h
    · exact select_none h

theorem casesA_le (T : Tab) (cs : List (Word × List Stmt)) {c c' : Ctx} {l l' : Live} (hc : CtxLe c c')
    (h : Le l l') : Le (casesA T c cs l) (casesA T c' cs l') := fun i hi => mono_cases T i cs c c' l l' (hc i hi) (h i hi)

theorem optA_le (T : Tab) (d : Option (List Stmt)) {c c' : Ctx} {l l' : Live} (hc : CtxLe c c')
    (h : Le l l') : Le (optA T c d l) (optA T c' d l') := fun i hi => mono_opt T i d c c' l l' (hc i hi) (h i hi)

/-! ## A dead store -/

/-- `mstore(p, v)` with p <= 32 in the original oracle, once memory covers 96 bytes. -/
def StoreHyp (O : Oracle (MSt R) H) (big : R → Prop) : Prop :=
  ∀ p v s r, big s.rest → p ≤ 32 → O "mstore" [p, v] s r → r = .val ⟨MemoryProof.Spec.mstore s.mem p v, s.rest⟩ []

def PopHyp (O : Oracle (MSt R) H) : Prop := ∀ v s, O "pop" [v] s (.val s [])

theorem dead_inv {l : Live} {o0 o1 : Option Nat} (hd : deadStore l (removableL [o0, o1]) = true) :
    ∃ p, o0 = some p ∧ p ≤ 32 ∧ removableL [o0, o1] = span p (p + 32) := by
  match o0, hd with
  | none, hd => simp [deadStore, removableL, L0] at hd
  | some p, hd =>
    by_cases hp : p ≤ 32
    · refine ⟨p, rfl, hp, ?_⟩
      have h64 : ¬ 2 ^ 256 ≤ p + 32 := Nat.not_le.2 (Nat.lt_of_le_of_lt (by omega : p + 32 ≤ 64) (by decide))
      simp [removableL, hp, killsL, killsN, killsAt, h64]
    · simp [deadStore, removableL, hp, L0] at hd

theorem dead_disj {l k : Live} (hd : deadStore l k = true) : ∀ i, i < 64 → l i = true → k i = false := by
  intro i hi hl
  simp only [deadStore, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
  have := hd.2 i hi
  rw [hl] at this
  simpa using this

theorem callA_mstore {T : Tab} (hm : T.isFn "mstore" = false) {p : Nat} (hp : p ≤ 32) (o1 : Option Nat) (l : Live) :
    ∀ a, l a = true → span p (p + 32) a = false → callA T "mstore" [some p, o1] l a = true := by
  intro a hl hk
  have h64 : ¬ 2 ^ 256 ≤ p + 32 := Nat.not_le.2 (Nat.lt_of_le_of_lt (by omega : p + 32 ≤ 64) (by decide))
  have hkl : killsL "mstore" [some p, o1] = span p (p + 32) := by
    simp [killsL, killsN, killsAt, h64]
  simp only [callA, hm, hkl]
  simp [lor, lminus, hl, hk, haltsB]

theorem ev_lit_inv {O : Oracle (MSt R) H} {y : Name → Word} {s : MSt R} {e : Expr} {r : Res (MSt R) H}
    (h : Ev O y s (.one e) r) (he : (∃ c, e = .lit c) ∨ (∃ x, e = .var x)) : ∃ v, r = .val s [v] := by
  rcases he with ⟨c, rfl⟩ | ⟨x, rfl⟩ <;> cases h <;> exact ⟨_, rfl⟩

/-- The rewritten form of a dead store. -/
def dropped (a1 : Expr) : List Stmt :=
  match a1 with
  | .lit _ => []
  | .var _ => []
  | v => [.expr (.call "pop" [v])]

theorem drop_sim {T : Tab} {big : R → Prop} {O O' : Oracle (MSt R) H} (hO : OCall T big O O')
    (hst : StoreHyp O big) (hpop : PopHyp O') (hm : T.isFn "mstore" = false)
    {y : Name → Word} {s s' : MSt R} {a0 a1 : Expr} {o : OutY (MSt R) H} {c : Ctx} {ℓ lr : Live}
    (h : ExecY O y s (.expr (.call "mstore" [a0, a1])) o) (hd : deadStore lr (removableL [litOf a0, litOf a1]) = true)
    (hb : big s.rest) (hle : Le ℓ lr) (hs : sitesE T (.call "mstore" [a0, a1]) lr = true)
    (hag : Agree (exprA T (.call "mstore" [a0, a1]) ℓ) s s') :
    ∃ o', ExecY O' y s' (.block (dropped a1)) o' ∧ OutAgree c ℓ o o' ∧ BigOut big o := by
  obtain ⟨p, hp0, hp, hK⟩ := dead_inv hd
  have ha0 : a0 = .lit p := by
    cases a0 with
    | lit v => simp only [litOf, Option.some.injEq] at hp0; rw [hp0]
    | var => simp [litOf] at hp0
    | call => simp [litOf] at hp0
  subst ha0
  have hdis := dead_disj hd
  rw [hK] at hdis
  simp only [exprA, argsA, List.map, litOf] at hag
  simp only [sitesE, sitesArgs, List.map, litOf, Bool.and_eq_true] at hs
  have hsa1 := hs.2.2.1
  have hleX := callA_le T "mstore" [some p, litOf a1] hle
  -- the stored word, under the original and the rewritten program
  have key : ∀ (sa sa' : MSt R) (v : Nat), Agree (callA T "mstore" [some p, litOf a1] ℓ) sa sa' →
      Agree ℓ ⟨MemoryProof.Spec.mstore sa.mem p v, sa.rest⟩ sa' := by
    intro sa sa' v ha
    refine ⟨ha.1, fun a hla => ?_⟩
    show MemoryProof.Spec.mstore sa.mem p v a = sa'.mem a
    unfold MemoryProof.Spec.mstore
    split
    · rename_i hin
      rcases hla with hla | hla
      · omega
      · have := hdis a (by omega) (hle a (by omega) hla)
        simp [span] at this
        omega
    · rename_i hin
      apply ha.2 a
      by_cases h64 : 64 ≤ a
      · exact Or.inl h64
      · rcases hla with hla | hla
        · exact absurd hla h64
        · refine Or.inr (callA_mstore hm hp _ ℓ a hla ?_)
          simp only [span, decide_eq_false_iff_not]
          omega
  cases h with
  | expr hev =>
    cases hev with
    | call ha ho =>
      cases ha with
      | cons ha1 hl =>
        cases hl
        cases ha1 with
        | cons hnil he1 =>
          cases hnil
          obtain ⟨r1, e1, hr1, hb1⟩ := ev_one hO he1 hb hleX hsa1 hag
          cases r1 with
          | halt => simp [ResAgree] at hr1
          | val sa' vs' =>
            obtain ⟨rfl, hagA⟩ := hr1
            have hbig : big _ := hb1
            have := hst _ _ _ _ hbig hp ho
            cases this
            refine ⟨.normal y sa', ?_, ⟨rfl, key _ _ _ hagA⟩, hbig⟩
            cases a1 with
            | lit c =>
              obtain ⟨_, he⟩ := ev_lit_inv e1 (Or.inl ⟨c, rfl⟩)
              cases he
              exact .blockNil
            | var x =>
              obtain ⟨_, he⟩ := ev_lit_inv e1 (Or.inr ⟨x, rfl⟩)
              cases he
              exact .blockNil
            | call g args =>
              exact wrap1 (.expr (.call (.cons .nil e1) (hpop _ _)))
  | exprHalt hev =>
    cases hev with
    | call ha ho =>
      cases ha with
      | cons ha1 hl =>
        cases hl
        cases ha1 with
        | cons hnil he1 =>
          cases hnil
          obtain ⟨r1, _, hr1, hb1⟩ := ev_one hO he1 hb hleX hsa1 hag
          cases r1 with
          | halt => simp [ResAgree] at hr1
          | val sa' vs' =>
            obtain ⟨rfl, _⟩ := hr1
            have := hst _ _ _ _ hb1 hp ho
            cases this
    | callHalt ha =>
      cases ha with
      | haltTail ha1 =>
        cases ha1 with
        | haltTail hnil => cases hnil
        | haltHead hnil he1 =>
          cases hnil
          obtain ⟨r1, e1, hr1, _⟩ := ev_one hO he1 hb hleX hsa1 hag
          cases r1 with
          | val => simp [ResAgree] at hr1
          | halt s3' h' =>
            obtain ⟨rfl, hagA⟩ := hr1
            refine ⟨.halt s3' h', ?_, ⟨rfl, hagA⟩, trivial⟩
            cases a1 with
            | lit c => cases e1
            | var x => cases e1
            | call g args => exact wrap1 (.exprHalt (.callHalt (.haltHead .nil e1)))
      | haltHead ha1 hl => cases hl

/-! ## Statements -/

/-- What the statement simulation shows for an original run of `stmt`. -/
def StGoal (T : Tab) (big : R → Prop) (O' : Oracle (MSt R) H) (y : Name → Word) (s : MSt R) (stmt : Stmt)
    (o : OutY (MSt R) H) : Prop :=
  ∀ (cl cr : Ctx) (ℓ lr : Live) (s' : MSt R), CtxLe cl cr → Le ℓ lr → sitesS T cr stmt lr = true →
    big s.rest → Agree (stmtA T cl stmt ℓ) s s' →
    ∃ o', ExecY O' y s' (.block (rwS T cr stmt lr)) o' ∧ OutAgree cl ℓ o o' ∧ BigOut big o

/-- **The statement simulation.** Run the original statement; the
statement the pass rewrote (with liveness `lr`, context `cr`) has a run
from any state agreeing on the bytes live before it under any smaller
liveness `ℓ` (context `cl`), ending in an agreeing outcome. -/
theorem sim_stmt {T : Tab} {big : R → Prop} {O O' : Oracle (MSt R) H} (hO : OCall T big O O')
    (hst : StoreHyp O big) (hpop : PopHyp O') (hm : T.isFn "mstore" = false)
    {y : Name → Word} {s : MSt R} {stmt : Stmt} {o : OutY (MSt R) H} (h : ExecY O y s stmt o) :
    StGoal T big O' y s stmt o := by
  induction h with
  | blockNil =>
    intro cl cr ℓ lr s' _ _ _ hb hag
    exact ⟨_, wrap1 .blockNil, ⟨rfl, hag⟩, hb⟩
  | @blockCons y st y1 st1 s1 ss o h1 h2 ih1 ih2 =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, sitesL, Bool.and_eq_true] at hs
    have hle1 := blockA_le T ss hc hle
    obtain ⟨o1, e1, r1, b1⟩ := ih1 cl cr _ _ s' hc hle1 hs.1 hb hag
    obtain ⟨st1', rfl, ha1⟩ := outAgree_normal r1
    obtain ⟨o2, e2, r2, b2⟩ := ih2 cl cr ℓ lr st1' hc hle hs.2 b1 ha1
    refine ⟨o2, ?_, r2, b2⟩
    simp only [rwS, rwL] at e2 ⊢
    exact wrap1 (blkY_app e1 (unwrap1 e2))
  | @blockAbrupt y st s1 ss o h1 hab ih1 =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, sitesL, Bool.and_eq_true] at hs
    have hle1 := blockA_le T ss hc hle
    obtain ⟨o1, e1, r1, b1⟩ := ih1 cl cr _ _ s' hc hle1 hs.1 hb hag
    obtain ⟨r1', hab'⟩ := outAgree_abrupt (ℓ' := ℓ) hab r1
    refine ⟨o1, ?_, r1', b1⟩
    simp only [rwS, rwL]
    exact wrap1 (blkY_app_abrupt e1 hab')
  | letSome he hl =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hle hs hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.letSome e' hl), ⟨rfl, ha⟩, hb'⟩
  | letNone =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    exact ⟨_, wrap1 .letNone, ⟨rfl, hag⟩, hb⟩
  | letHalt he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hle hs hag
    cases r' with
    | val => simp [ResAgree] at hr'
    | halt s1' h' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.letHalt e'), ⟨rfl, ha⟩, trivial⟩
  | assign he hl =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hle hs hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.assign e' hl), ⟨rfl, ha⟩, hb'⟩
  | assignHalt he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hle hs hag
    cases r' with
    | val => simp [ResAgree] at hr'
    | halt s1' h' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.assignHalt e'), ⟨rfl, ha⟩, trivial⟩
  | @expr y st st1 e he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rcases rwS_expr T cr e lr with hrw | ⟨a0, a1, rfl, hd, hrw⟩
    · rw [hrw]
      obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hle hs hag
      cases r' with
      | halt => simp [ResAgree] at hr'
      | val s1' vs' =>
        obtain ⟨rfl, ha⟩ := hr'
        exact ⟨_, wrap1 (.expr e'), ⟨rfl, ha⟩, hb'⟩
    · rw [hrw]
      exact drop_sim hO hst hpop hm (.expr he) hd hb hle hs hag
  | @exprHalt y st st1 e hh he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rcases rwS_expr T cr e lr with hrw | ⟨a0, a1, rfl, hd, hrw⟩
    · rw [hrw]
      obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hle hs hag
      cases r' with
      | val => simp [ResAgree] at hr'
      | halt s1' h' =>
        obtain ⟨rfl, ha⟩ := hr'
        exact ⟨_, wrap1 (.exprHalt e'), ⟨rfl, ha⟩, trivial⟩
    · rw [hrw]
      exact drop_sim hO hst hpop hm (.exprHalt he) hd hb hle hs hag
  | @ifFalse y st st1 cnd b he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hlec := lor_mono hle (blockA_le T b hc hle)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1 hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.ifFalse e'), ⟨rfl, agree_anti ha (le_lor_left _ _)⟩, hb'⟩
  | @ifTrue y st st1 cnd b v o he hv hbody ih =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hlec := lor_mono hle (blockA_le T b hc hle)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1 hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      obtain ⟨o', eb, rb, bb⟩ := ih cl cr ℓ lr s1' hc hle hs.2 hb' (agree_anti ha (le_lor_right _ _))
      exact ⟨o', wrap1 (.ifTrue e' hv (unwrap1 eb)), rb, bb⟩
  | @ifHalt y st st1 cnd b hh he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hlec := lor_mono hle (blockA_le T b hc hle)
    obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hlec hs.1 hag
    cases r' with
    | val => simp [ResAgree] at hr'
    | halt s1' h' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.ifHalt e'), ⟨rfl, ha⟩, trivial⟩
  | @switchHit y st st1 e cs d v b o he hsel hbody ih =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hlew : Le (lor (lor (if d.isSome then L0 else ℓ) (casesA T cl cs ℓ)) (optA T cl d ℓ))
        (lor (lor (if d.isSome then L0 else lr) (casesA T cr cs lr)) (optA T cr d lr)) := by
      refine lor_mono (lor_mono ?_ (casesA_le T cs hc hle)) (optA_le T d hc hle)
      cases d
      · exact hle
      · exact le_refl' _
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlew hs.1.1 hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      have hsub : Le (blockA T cl b ℓ) (lor (lor (if d.isSome then L0 else ℓ) (casesA T cl cs ℓ)) (optA T cl d ℓ)) := by
        intro i hi hx
        have := select_le T cl v ℓ cs d b hsel i hi hx
        simp only [lor, Bool.or_eq_true] at this ⊢
        rcases this with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      have hsb := select_sites T cr v lr cs d b hsel hs.1.2 hs.2
      obtain ⟨o', eb, rb, bb⟩ := ih cl cr ℓ lr s1' hc hle hsb hb' (agree_anti ha hsub)
      refine ⟨o', wrap1 (.switchHit e' ?_ (unwrap1 eb)), rb, bb⟩
      rw [select_rw, hsel]
      rfl
  | @switchMiss y st st1 e cs d v he hsel =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hd := select_none hsel
    subst hd
    have hlew : Le (lor (lor ℓ (casesA T cl cs ℓ)) (optA T cl none ℓ))
        (lor (lor lr (casesA T cr cs lr)) (optA T cr none lr)) :=
      lor_mono (lor_mono hle (casesA_le T cs hc hle)) (optA_le T none hc hle)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlew hs.1.1 hag
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      refine ⟨_, wrap1 (.switchMiss e' ?_), ⟨rfl, agree_anti ha
        (le_trans' (le_lor_left _ _) (le_lor_left _ _))⟩, hb'⟩
      rw [select_rw, hsel]
      rfl
  | @switchHalt y st st1 e cs d hh he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    simp only [sitesS, Bool.and_eq_true] at hs
    simp only [stmtA] at hag
    have hlew : Le (lor (lor (if d.isSome then L0 else ℓ) (casesA T cl cs ℓ)) (optA T cl d ℓ))
        (lor (lor (if d.isSome then L0 else lr) (casesA T cr cs lr)) (optA T cr d lr)) := by
      refine lor_mono (lor_mono ?_ (casesA_le T cs hc hle)) (optA_le T d hc hle)
      cases d
      · exact hle
      · exact le_refl' _
    obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hlew hs.1.1 hag
    cases r' with
    | val => simp [ResAgree] at hr'
    | halt s1' h' =>
      obtain ⟨rfl, ha⟩ := hr'
      exact ⟨_, wrap1 (.switchHalt e'), ⟨rfl, ha⟩, trivial⟩
  | brk =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    exact ⟨_, wrap1 .brk, ⟨rfl, hag⟩, hb⟩
  | cont =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    exact ⟨_, wrap1 .cont, ⟨rfl, hag⟩, hb⟩
  | leave =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    exact ⟨_, wrap1 .leave, ⟨rfl, hag⟩, hb⟩
  | @for_ y st y1 st1 init cnd post body o hi hl ihi ihl =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_for, Bool.and_eq_true] at hs
    rw [stmtA_for] at hag
    have hh := loopHead_le T cnd post body hc hle
    obtain ⟨o1, e1, r1, b1⟩ := ihi cl cr _ _ s' hc hh hs.1 hb hag
    obtain ⟨st1', rfl, ha1⟩ := outAgree_normal r1
    obtain ⟨o2, e2, r2, b2⟩ := ihl cl cr ℓ lr st1' hc hle hs.2 b1 (by rw [stmtA_loop]; exact ha1)
    refine ⟨o2, ?_, r2, b2⟩
    rw [rwS_loop] at e2
    rw [rwS_for]
    exact wrap1 (.for_ (unwrap1 e1) (unwrap1 e2))
  | @forExit y st init cnd post body o hi hx ihi =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_for, Bool.and_eq_true] at hs
    rw [stmtA_for] at hag
    have hh := loopHead_le T cnd post body hc hle
    obtain ⟨o1, e1, r1, b1⟩ := ihi cl cr _ _ s' hc hh hs.1 hb hag
    obtain ⟨r1', hx'⟩ := outAgree_exit (c' := cl) (ℓ' := ℓ) hx rfl r1
    refine ⟨o1, ?_, r1', b1⟩
    rw [rwS_for]
    exact wrap1 (.forExit (unwrap1 e1) hx')
  | @loopDone y st st1 cnd post body he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hlec := lor_mono hle (blockA_le T body (ctxLe_push hc hle hp) hp)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      refine ⟨.normal _ s1', ?_, ⟨rfl, agree_anti ha (le_lor_left _ _)⟩, hb'⟩
      rw [rwS_loop]
      exact wrap1 (.loopDone e')
  | @loopHalt y st st1 cnd post body hh0 he =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hlec := lor_mono hle (blockA_le T body (ctxLe_push hc hle hp) hp)
    obtain ⟨r', e', hr', _⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | val => simp [ResAgree] at hr'
    | halt s1' h' =>
      obtain ⟨rfl, ha⟩ := hr'
      refine ⟨.halt s1' h', ?_, ⟨rfl, ha⟩, trivial⟩
      rw [rwS_loop]
      exact wrap1 (.loopHalt e')
  | @loopNext y st st1 y2 st2 y3 st3 cnd post body v ob o he hv hbody hn hpost hloop ihb ihp ihl =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    have hs0 := hs
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hcp := ctxLe_push hc hle hp
    have hlec := lor_mono hle (blockA_le T body hcp hp)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      obtain ⟨ob', eb, rb, bb⟩ := ihb _ _ _ _ s1' hcp hp hs.2 hb' (agree_anti ha (le_lor_right _ _))
      obtain ⟨st2', hn', ha2, hb2⟩ := outAgree_next rb hn rfl bb
      obtain ⟨op, ep, rp, bp⟩ := ihp cl cr _ _ st2' hc hh hs.1.2 hb2 ha2
      obtain ⟨st3', rfl, ha3⟩ := outAgree_normal rp
      obtain ⟨o', el, rl, bl⟩ := ihl cl cr ℓ lr st3' hc hle hs0 bp (by rw [stmtA_loop]; exact ha3)
      refine ⟨o', ?_, rl, bl⟩
      rw [rwS_loop] at el ⊢
      exact wrap1 (.loopNext e' hv (unwrap1 eb) hn' (unwrap1 ep) (unwrap1 el))
  | @loopBreak y st st1 y2 st2 cnd post body v he hv hbody ihb =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hcp := ctxLe_push hc hle hp
    have hlec := lor_mono hle (blockA_le T body hcp hp)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      obtain ⟨ob', eb, rb, bb⟩ := ihb _ _ _ _ s1' hcp hp hs.2 hb' (agree_anti ha (le_lor_right _ _))
      cases ob' with
      | brk y' st2' =>
        obtain ⟨rfl, ha2⟩ := rb
        refine ⟨.normal _ st2', ?_, ⟨rfl, ha2⟩, bb⟩
        rw [rwS_loop]
        exact wrap1 (.loopBreak e' hv (unwrap1 eb))
      | _ => exact rb.elim
  | @loopBodyExit y st st1 cnd post body v o he hv hbody hx ihb =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hcp := ctxLe_push hc hle hp
    have hlec := lor_mono hle (blockA_le T body hcp hp)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      obtain ⟨ob', eb, rb, bb⟩ := ihb _ _ _ _ s1' hcp hp hs.2 hb' (agree_anti ha (le_lor_right _ _))
      obtain ⟨rb', hx'⟩ := outAgree_exit (ℓ' := ℓ) hx (show (cl.push _ _).cur = cl.cur from rfl) rb
      refine ⟨ob', ?_, rb', bb⟩
      rw [rwS_loop]
      exact wrap1 (.loopBodyExit e' hv (unwrap1 eb) hx')
  | @loopPostExit y st st1 y2 st2 cnd post body v ob o he hv hbody hn hpost hx ihb ihp =>
    intro cl cr ℓ lr s' hc hle hs hb hag
    rw [sitesS_loop, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [stmtA_loop] at hag
    have hag2 := agree_anti hag (loopHead_post T cl cnd post body ℓ)
    have hh := loopHead_le T cnd post body hc hle
    have hp := blockA_le T post hc hh
    have hcp := ctxLe_push hc hle hp
    have hlec := lor_mono hle (blockA_le T body hcp hp)
    obtain ⟨r', e', hr', hb'⟩ := ev_one hO he hb hlec hs.1.1 hag2
    cases r' with
    | halt => simp [ResAgree] at hr'
    | val s1' vs' =>
      obtain ⟨rfl, ha⟩ := hr'
      obtain ⟨ob', eb, rb, bb⟩ := ihb _ _ _ _ s1' hcp hp hs.2 hb' (agree_anti ha (le_lor_right _ _))
      obtain ⟨st2', hn', ha2, hb2⟩ := outAgree_next rb hn rfl bb
      obtain ⟨op, ep, rp, bp⟩ := ihp cl cr _ _ st2' hc hh hs.1.2 hb2 ha2
      obtain ⟨rp', hx'⟩ := outAgree_exit (c' := cl) (ℓ' := ℓ) hx rfl rp
      refine ⟨op, ?_, rp', bp⟩
      rw [rwS_loop]
      exact wrap1 (.loopPostExit e' hv (unwrap1 eb) hn' (unwrap1 ep) hx')

/-! ## Functions -/

/-- A function body rewritten with its exit set (`rewrite_stmt` on
`Stmt::Function`: cur_exit and live after the body are both `exit[f]`). -/
def rwFn (T : Tab) (f : Name) (fd : FunDef) : FunDef :=
  { fd with body := rwL T ⟨T.exit f, []⟩ fd.body (T.exit f) }

/-- The pass with given summaries: the top-level code rewritten with
nothing live after it, every function body with its exit set. -/
def scratchWith (T : Tab) (p : Program) : Program :=
  { code := rwL T ⟨L0, []⟩ p.code L0, fns := p.fns.map (fun q => (q.1, rwFn T q.1 q.2)) }

theorem sim_call {T : Tab} {big : R → Prop} {O O' : Oracle (MSt R) H} (hO : OCall T big O O')
    (hst : StoreHyp O big) (hpop : PopHyp O') (hm : T.isFn "mstore" = false)
    {f : Name} {fd : FunDef} {vs : List Word} {s s' : MSt R} {r : Res (MSt R) H} {L : Live}
    (h : CallY O fd vs s r) (hb : big s.rest) (hag : Agree (lor (T.gen f) (land L (T.thru f))) s s')
    (hL : Le L (T.exit f)) (hg : Le (blockA T ⟨L0, []⟩ fd.body L0) (T.gen f))
    (ht : Le (blockA T ⟨LAll, []⟩ fd.body LAll) (T.thru f))
    (hsites : sitesL T ⟨T.exit f, []⟩ fd.body (T.exit f) = true) :
    ∃ r', CallY O' (rwFn T f fd) vs s' r' ∧ ResAgree L r r' ∧ BigRes big r := by
  have hc : CtxLe ⟨L, []⟩ ⟨T.exit f, []⟩ := fun i hi => ⟨hL i hi, trivial⟩
  have hag' : Agree (stmtA T ⟨L, []⟩ (.block fd.body) L) s s' :=
    agree_anti hag (body_exact T fd.body _ _ L hg ht)
  cases h with
  | done he =>
    obtain ⟨o', e', r', b'⟩ := sim_stmt hO hst hpop hm he _ _ L _ s' hc hL hsites hb hag'
    obtain ⟨st', rfl, ha⟩ := outAgree_normal r'
    exact ⟨_, .done (unwrap1 e'), ⟨rfl, ha⟩, b'⟩
  | leave he =>
    obtain ⟨o', e', r', b'⟩ := sim_stmt hO hst hpop hm he _ _ L _ s' hc hL hsites hb hag'
    cases o' with
    | leave y' st' =>
      obtain ⟨rfl, ha⟩ := r'
      exact ⟨_, .leave (unwrap1 e'), ⟨rfl, ha⟩, b'⟩
    | _ => exact r'.elim
  | halt he =>
    obtain ⟨o', e', r', b'⟩ := sim_stmt hO hst hpop hm he _ _ L _ s' hc hL hsites hb hag'
    cases o' with
    | halt st' h' =>
      obtain ⟨rfl, ha⟩ := r'
      exact ⟨_, .halt (unwrap1 e'), ⟨rfl, ha⟩, trivial⟩
    | _ => exact r'.elim

theorem lookup_map (T : Tab) : ∀ (l : List (Name × FunDef)) (f : Name),
    (l.map (fun q => (q.1, rwFn T q.1 q.2))).lookup f = (l.lookup f).map (rwFn T f)
  | [], _ => rfl
  | (g, fd) :: l, f => by
    simp only [List.map, List.lookup]
    by_cases h : f = g
    · subst h; simp
    · have : (f == g) = false := by simp [h]
      simp only [this]
      exact lookup_map T l f

theorem lookup_mem : ∀ {l : List (Name × FunDef)} {f : Name} {fd : FunDef}, l.lookup f = some fd → (f, fd) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (g, fd') :: l, f, fd, h => by
    simp only [List.lookup] at h
    by_cases hf : f = g
    · subst hf
      simp at h
      subst h
      exact List.mem_cons_self
    · have : (f == g) = false := by simp [hf]
      simp only [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem scratchWith_fs (T : Tab) (p : Program) (f : Name) :
    (scratchWith T p).fs f = (p.fs f).map (rwFn T f) := lookup_map T p.fns f

theorem progY_builtin {B : Oracle (MSt R) H} {fs : Name → Option FunDef} {f : Name} (hf : fs f = none) :
    ∀ n vs s r, ProgY B fs n f vs s r ↔ B f vs s r
  | 0, _, _, _ => ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
  | _ + 1, _, _, _ => by
    constructor
    · intro h
      rcases h with h | ⟨fd, h1, _⟩
      · exact h.2
      · rw [hf] at h1; cases h1
    · intro h
      exact Or.inl ⟨hf, h⟩

/-- The summaries' check (what Rust's fixed-point loops end with): per
function, gen and thru are post-fixed points of its body, and every call
site in the code and the bodies is followed by bytes within its callee's
exit set. -/
def convFn (T : Tab) (q : Name × FunDef) : Bool :=
  leB (blockA T ⟨L0, []⟩ q.2.body L0) (T.gen q.1) && leB (blockA T ⟨LAll, []⟩ q.2.body LAll) (T.thru q.1) &&
    sitesL T ⟨T.exit q.1, []⟩ q.2.body (T.exit q.1)

def convB (T : Tab) (p : Program) : Bool := p.fns.all (convFn T) && sitesL T ⟨L0, []⟩ p.code L0

theorem ocall_prog {B : Oracle (MSt R) H} {big : R → Prop} (hB : ScratchHyp B big) {T : Tab} {p : Program}
    (hiso : ∀ f, T.isFn f = (p.fs f).isSome) (hmst : p.fs "mstore" = none) (hpopn : p.fs "pop" = none)
    (hconv : convB T p = true) :
    ∀ n, OCall T big (ProgY B p.fs n) (ProgY B (scratchWith T p).fs n) := by
  have hm : T.isFn "mstore" = false := by rw [hiso, hmst]; rfl
  have hnone : ∀ f, p.fs f = none → (scratchWith T p).fs f = none := by
    intro f hf; rw [scratchWith_fs, hf]; rfl
  simp only [convB, Bool.and_eq_true, List.all_eq_true] at hconv
  -- builtins
  have hbuiltin : ∀ n f vs s s' r L, p.fs f = none → ProgY B p.fs n f vs s r → big s.rest →
      Agree (callA T f (vs.map some) L) s s' →
      ∃ r', ProgY B (scratchWith T p).fs n f vs s' r' ∧ ResAgree L r r' ∧ BigRes big r := by
    intro n f vs s s' r L hf h hbig hag
    have hb := (progY_builtin hf n vs s r).1 h
    have hfn : T.isFn f = false := by rw [hiso, hf]; rfl
    simp only [callA, hfn] at hag
    obtain ⟨r', hb', hr'⟩ := hB.ni f vs s s' r L hb hag
    refine ⟨r', (progY_builtin (hnone f hf) n vs s' r').2 hb', hr', ?_⟩
    cases r with
    | val s1 vs1 => exact hB.grow f vs s s1 vs1 hb hbig
    | halt => trivial
  intro n
  induction n with
  | zero =>
    intro f vs s s' r L h hb hag _
    exact hbuiltin 0 f vs s s' r L h.1 h hb hag
  | succ n ih =>
    intro f vs s s' r L h hb hag hL
    cases hf : p.fs f with
    | none => exact hbuiltin (n + 1) f vs s s' r L hf h hb hag
    | some fd =>
      rcases h with ⟨hf', _⟩ | ⟨fd', hf', hc⟩
      · rw [hf] at hf'; cases hf'
      · rw [hf] at hf'
        cases hf'
        have hfn : T.isFn f = true := by rw [hiso, hf]; rfl
        simp only [callA, hfn, ite_true] at hag
        have hst : StoreHyp (ProgY B p.fs n) big := fun q v s r hb hq h =>
          hB.store q v s r hb hq ((progY_builtin hmst n _ s r).1 h)
        have hpop : PopHyp (ProgY B (scratchWith T p).fs n) := fun v s =>
          (progY_builtin (hnone _ hpopn) n _ s _).2 (hB.pop v s)
        have hq := hconv.1 (f, fd) (lookup_mem hf)
        simp only [convFn, Bool.and_eq_true] at hq
        obtain ⟨r', hc', hr', hb'⟩ := sim_call ih hst hpop hm hc hb hag (hL hfn)
          ((leB_iff _ _).1 hq.1.1) ((leB_iff _ _).1 hq.1.2) hq.2
        refine ⟨r', Or.inr ⟨rwFn T f fd, ?_, hc'⟩, hr', hb'⟩
        rw [scratchWith_fs, hf]
        rfl

/-! ## The top level: solc's free memory pointer first -/

/-- `starts_with_free_pointer`: the first statement executed is `mstore(64, ..)`. -/
def isFP : Expr → Bool
  | .call f [.lit v, _] => f == "mstore" && v == 64
  | _ => false

mutual
def sfp : List Stmt → Bool
  | [] => false
  | s :: _ => sfpS s
def sfpS : Stmt → Bool
  | .block b => sfp b
  | .expr e => isFP e
  | _ => false
end

mutual
/-- `e` calls no user function. -/
def noUser (p : Program) : Expr → Bool
  | .lit _ => true
  | .var _ => true
  | .call f args => (p.fs f).isNone && noUserL p args
def noUserL (p : Program) : List Expr → Bool
  | [] => true
  | a :: as => noUser p a && noUserL p as
end

/-- The value stored by the free memory pointer setup calls no user
function (solc stores `memoryguard(0x80)` or a literal), so it runs before
any rewritten code. -/
def fpE (p : Program) : Expr → Bool
  | .call _ [_, e] => noUser p e
  | _ => true

mutual
def fpOK (p : Program) : List Stmt → Bool
  | [] => true
  | s :: _ => fpOKS p s
def fpOKS (p : Program) : Stmt → Bool
  | .block b => fpOK p b
  | .expr e => fpE p e
  | _ => true
end

def NoUserCode (p : Program) : Code → Bool
  | .one e => noUser p e
  | .args es => noUserL p es

theorem ev_congr {p : Program} {O O' : Oracle (MSt R) H}
    (hsub : ∀ f vs s r, p.fs f = none → O f vs s r → O' f vs s r) {y : Name → Word} {s : MSt R} {k : Code}
    {r : Res (MSt R) H} (h : Ev O y s k r) : NoUserCode p k = true → Ev O' y s k r := by
  induction h with
  | lit => intro _; exact .lit
  | var => intro _; exact .var
  | call _ ho iha =>
    intro hn
    simp only [NoUserCode, noUser, Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
    exact .call (iha hn.2) (hsub _ _ _ _ hn.1 ho)
  | callHalt _ iha =>
    intro hn
    simp only [NoUserCode, noUser, Bool.and_eq_true] at hn
    exact .callHalt (iha hn.2)
  | nil => intro _; exact .nil
  | cons _ _ ih1 ih2 =>
    intro hn
    simp only [NoUserCode, noUserL, Bool.and_eq_true] at hn
    exact .cons (ih1 hn.2) (ih2 hn.1)
  | haltTail _ ih =>
    intro hn
    simp only [NoUserCode, noUserL, Bool.and_eq_true] at hn
    exact .haltTail (ih hn.2)
  | haltHead _ _ ih1 ih2 =>
    intro hn
    simp only [NoUserCode, noUserL, Bool.and_eq_true] at hn
    exact .haltHead (ih1 hn.2) (ih2 hn.1)

theorem sfp_cases {s : Stmt} {rest : List Stmt} (h : sfp (s :: rest) = true) :
    (∃ b, s = .block b ∧ sfp b = true) ∨ (∃ e, s = .expr (.call "mstore" [.lit 64, e])) := by
  simp only [sfp] at h
  cases s with
  | block b => exact Or.inl ⟨b, rfl, by simpa [sfpS] using h⟩
  | expr e =>
    right
    simp only [sfpS] at h
    match e, h with
    | .call f [.lit v, e1], h =>
      simp only [isFP, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e1, rfl⟩
    | .lit _, h => simp [isFP] at h
    | .var _, h => simp [isFP] at h
    | .call _ [], h => simp [isFP] at h
    | .call _ [_], h => simp [isFP] at h
    | .call _ [.var _, _], h => simp [isFP] at h
    | .call _ [.call _ _, _], h => simp [isFP] at h
    | .call _ (_ :: _ :: _ :: _), h => simp [isFP] at h
  | letv => simp [sfpS] at h
  | assign => simp [sfpS] at h
  | if_ => simp [sfpS] at h
  | switch => simp [sfpS] at h
  | for_ => simp [sfpS] at h
  | loop_ => simp [sfpS] at h
  | brk => simp [sfpS] at h
  | cont => simp [sfpS] at h
  | leave => simp [sfpS] at h

/-- The outcome agreement implies the observable one, up to scratch memory. -/
theorem outAgree_obs {c : Ctx} {ℓ : Live} {o o' : OutY (MSt R) H} (h : OutAgree c ℓ o o') :
    OutObs ScratchEq o o' := by
  cases o <;> cases o' <;> simp only [OutAgree, OutObs, ScratchEq] at h ⊢
  all_goals first
    | exact agree_anti h.2 (le_L0 _)
    | exact ⟨agree_anti h.2 (le_L0 _), h.1⟩
    | exact h.elim

section Top

variable {B : Oracle (MSt R) H} {big : R → Prop} {T : Tab} {p : Program}

theorem store_prog (hB : ScratchHyp B big) (hmst : p.fs "mstore" = none) (n : Nat) :
    StoreHyp (ProgY B p.fs n) big := fun q v s r hb hq h =>
  hB.store q v s r hb hq ((progY_builtin hmst n _ s r).1 h)

theorem pop_prog (hB : ScratchHyp B big) (hpopn : p.fs "pop" = none) (n : Nat) :
    PopHyp (ProgY B (scratchWith T p).fs n) := fun v s => by
  have : (scratchWith T p).fs "pop" = none := by rw [scratchWith_fs, hpopn]; rfl
  exact (progY_builtin this n _ s _).2 (hB.pop v s)

theorem top_sim (hB : ScratchHyp B big) (hiso : ∀ f, T.isFn f = (p.fs f).isSome)
    (hmst : p.fs "mstore" = none) (hpopn : p.fs "pop" = none) (hconv : convB T p = true) (n : Nat) (c : Ctx) :
    ∀ (code : List Stmt) (l : Live) (y : Name → Word) (s : MSt R) (o : OutY (MSt R) H),
      sfp code = true → fpOK p code = true → sitesL T c code l = true →
      ExecY (ProgY B p.fs n) y s (.block code) o →
      ∃ o', ExecY (ProgY B (scratchWith T p).fs n) y s (.block (rwL T c code l)) o' ∧
        OutAgree c l o o' ∧ BigOut big o
  | [], _, _, _, _, h, _, _, _ => by simp [sfp] at h
  | s0 :: rest, l, y, s, o, hsfp, hfp, hs, he => by
    have hO := ocall_prog hB hiso hmst hpopn hconv n
    have hst := store_prog hB hmst n
    have hpop := pop_prog (T := T) hB hpopn n
    have hm : T.isFn "mstore" = false := by rw [hiso, hmst]; rfl
    simp only [sitesL, Bool.and_eq_true] at hs
    simp only [rwL]
    rcases sfp_cases hsfp with ⟨b, rfl, hb⟩ | ⟨e, rfl⟩
    · have hfpb : fpOK p b = true := by simpa [fpOK, fpOKS] using hfp
      cases he with
      | blockCons h1 h2 =>
        obtain ⟨o1, e1, r1, b1⟩ := top_sim hB hiso hmst hpopn hconv n c b _ y s _ hb hfpb hs.1 h1
        obtain ⟨s1', rfl, ha1⟩ := outAgree_normal r1
        obtain ⟨o2, e2, r2, b2⟩ := sim_stmt hO hst hpop hm h2 c c l l s1' (ctx_refl c) (le_refl' l) hs.2 b1 ha1
        exact ⟨o2, blkY_app (wrap1 e1) (unwrap1 e2), r2, b2⟩
      | blockAbrupt h1 hab =>
        obtain ⟨o1, e1, r1, b1⟩ := top_sim hB hiso hmst hpopn hconv n c b _ y s _ hb hfpb hs.1 h1
        obtain ⟨r1', hab'⟩ := outAgree_abrupt (ℓ' := l) hab r1
        exact ⟨o1, blkY_app_abrupt (wrap1 e1) hab', r1', b1⟩
    · have hfpe : noUser p e = true := by simpa [fpOK, fpOKS, fpE] using hfp
      have hrw : rwS T c (.expr (.call "mstore" [.lit 64, e])) (blockA T c rest l) =
          [.expr (.call "mstore" [.lit 64, e])] := by
        rcases rwS_expr T c (.call "mstore" [.lit 64, e]) (blockA T c rest l) with h | ⟨a0, a1, h1, hd, _⟩
        · exact h
        · cases h1
          obtain ⟨q, hq, hq32, _⟩ := dead_inv hd
          simp only [litOf, Option.some.injEq] at hq
          omega
      rw [hrw]
      have hsub : ∀ f vs s r, p.fs f = none → ProgY B p.fs n f vs s r → ProgY B (scratchWith T p).fs n f vs s r := by
        intro f vs s r hf h
        have hf' : (scratchWith T p).fs f = none := by rw [scratchWith_fs, hf]; rfl
        exact (progY_builtin hf' n vs s r).2 ((progY_builtin hf n vs s r).1 h)
      have hnu : NoUserCode p (.one (.call "mstore" [.lit 64, e])) = true := by
        simp [NoUserCode, noUser, noUserL, hmst, hfpe]
      cases he with
      | @blockCons _ _ _ st1 _ _ _ h1 h2 =>
        cases h1 with
        | expr hev =>
          have hb1 : big st1.rest := by
            cases hev with
            | call ha ho =>
              cases ha with
              | cons ha1 hl =>
                cases hl
                exact hB.fp _ _ _ _ ((progY_builtin hmst n _ _ _).1 ho)
          obtain ⟨o2, e2, r2, b2⟩ :=
            sim_stmt hO hst hpop hm h2 c c l l _ (ctx_refl c) (le_refl' l) hs.2 hb1 (agree_refl _ _)
          exact ⟨o2, blkY_app (wrap1 (.expr (ev_congr hsub hev hnu))) (unwrap1 e2), r2, b2⟩
      | blockAbrupt h1 hab =>
        cases h1 with
        | expr => simp [OutY.abrupt] at hab
        | exprHalt hev =>
          exact ⟨_, blkY_app_abrupt (wrap1 (.exprHalt (ev_congr hsub hev hnu))) (by simp [OutY.abrupt]),
            ⟨rfl, agree_refl _ _⟩, trivial⟩
termination_by code => sizeOf code

/-- **The pass with converged summaries.** -/
theorem scratch_with_correct (hB : ScratchHyp B big) (hiso : ∀ f, T.isFn f = (p.fs f).isSome)
    (hmst : p.fs "mstore" = none) (hpopn : p.fs "pop" = none) (hfp : fpOK p p.code = true)
    (hconv : convB T p = true) (hsfp : sfp p.code = true) :
    Simulates B Eq ScratchEq p (scratchWith T p) := by
  intro n y st st' o hin he
  subst hin
  have hs : sitesL T ⟨L0, []⟩ p.code L0 = true := by
    simp only [convB, Bool.and_eq_true] at hconv; exact hconv.2
  obtain ⟨o', e', r', _⟩ := top_sim hB hiso hmst hpopn hconv n ⟨L0, []⟩ p.code L0 y st o hsfp hfp hs he
  exact ⟨o', e', outAgree_obs r'⟩

end Top

/-! ## The summaries, computed as in `eliminate_object` -/

def lzero : Name → Live := fun _ => L0
def lorF (a b : Name → Live) : Name → Live := fun f => lor (a f) (b f)
def single (f : Name) (l : Live) : Name → Live := fun g => if g = f then l else L0

mutual
/-- The bytes live after each user call in `e` (`track_exit`). -/
def colE (T : Tab) : Expr → Live → Name → Live
  | .lit _, _ => lzero
  | .var _, _ => lzero
  | .call f args, l => lorF (if T.isFn f then single f l else lzero) (colArgs T args (callA T f (args.map litOf) l))
def colArgs (T : Tab) : List Expr → Live → Name → Live
  | [], _ => lzero
  | a :: as, l => lorF (colE T a l) (colArgs T as (exprA T a l))
end

mutual
def colS (T : Tab) (c : Ctx) : Stmt → Live → Name → Live
  | .block ss, l => colL T c ss l
  | .letv _ (some e), l => colE T e l
  | .letv _ none, _ => lzero
  | .assign _ e, l => colE T e l
  | .expr e, l => colE T e l
  | .if_ cnd b, l => lorF (colE T cnd (lor l (blockA T c b l))) (colL T c b l)
  | .switch e cs d, l =>
      lorF (lorF (colE T e (lor (lor (if d.isSome then L0 else l) (casesA T c cs l)) (optA T c d l)))
        (colCases T c cs l)) (colOpt T c d l)
  | .for_ init cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      lorF (lorF (lorF (colL T c init h) (colE T cnd (lor l (blockA T (c.push l p) body p)))) (colL T c post h))
        (colL T (c.push l p) body p)
  | .loop_ cnd post body, l =>
      let h := iter (fun h => exprA T cnd (lor l (blockA T (c.push l (blockA T c post h)) body
        (blockA T c post h)))) 2
      let p := blockA T c post h
      lorF (lorF (colE T cnd (lor l (blockA T (c.push l p) body p))) (colL T c post h)) (colL T (c.push l p) body p)
  | .brk, _ => lzero
  | .cont, _ => lzero
  | .leave, _ => lzero
def colL (T : Tab) (c : Ctx) : List Stmt → Live → Name → Live
  | [], _ => lzero
  | s :: ss, l => lorF (colS T c s (blockA T c ss l)) (colL T c ss l)
def colCases (T : Tab) (c : Ctx) : List (Word × List Stmt) → Live → Name → Live
  | [], _ => lzero
  | (_, b) :: cs, l => lorF (colL T c b l) (colCases T c cs l)
def colOpt (T : Tab) (c : Ctx) : Option (List Stmt) → Live → Name → Live
  | none, _ => lzero
  | some b, l => colL T c b l
end

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => iterN f k (f a)

/-- `x |= v` on one function's entry. -/
def updL (t : Name → Live) (f : Name) (v : Live) : Name → Live := fun g => if g = f then lor (t f) v else t g

/-- One round of the gen/thru loop: each function in turn, with nothing and
with everything live at its exits. -/
def genRound (isFn : Name → Bool) (fns : List (Name × FunDef)) (gt : (Name → Live) × (Name → Live)) :
    (Name → Live) × (Name → Live) :=
  fns.foldl (fun gt q =>
    let T : Tab := ⟨isFn, gt.1, gt.2, lzero⟩
    (updL gt.1 q.1 (blockA T ⟨L0, []⟩ q.2.body L0), updL gt.2 q.1 (blockA T ⟨LAll, []⟩ q.2.body LAll))) gt

/-- One round of the exit loop: the code with nothing live after it, then
each function with its current exit set. -/
def exitRound (isFn : Name → Bool) (g t : Name → Live) (fns : List (Name × FunDef)) (code : List Stmt)
    (e : Name → Live) : Name → Live :=
  let e1 := lorF e (colL ⟨isFn, g, t, e⟩ ⟨L0, []⟩ code L0)
  fns.foldl (fun e q => lorF e (colL ⟨isFn, g, t, e⟩ ⟨e q.1, []⟩ q.2.body (e q.1))) e1

/-- The summaries. Rust iterates each loop until nothing changes; masks only
grow and have 64 bits per entry, so these round counts are enough (that
bound is not proved here: `convB` checks the result, see `scratchProg`). -/
def tabsOf (p : Program) : Tab :=
  let isFn := fun f => (p.fs f).isSome
  let gt := iterN (genRound isFn p.fns) (128 * p.fns.length + 1) (lzero, lzero)
  let e := iterN (exitRound isFn gt.1 gt.2 p.fns p.code) (64 * p.fns.length + 1) lzero
  ⟨isFn, gt.1, gt.2, e⟩

/-- **The pass** (`eliminate_object`): when the code starts with solc's free
memory pointer setup, rewrite with the summaries. The Lean transcription
also requires the computed summaries to pass `convB`, which Rust's loops
guarantee by running to a fixed point. -/
def scratchProg (p : Program) : Program :=
  if sfp p.code && convB (tabsOf p) p then scratchWith (tabsOf p) p else p

/-- What the proof needs of the program: no user function is called
`mstore` or `pop` (Yul forbids it), and the free memory pointer setup
stores a value that calls no user function. -/
structure WF (p : Program) : Prop where
  mstore : p.fs "mstore" = none
  pop : p.fs "pop" = none
  fp : fpOK p p.code = true

/-- **Dead scratch stores are correct.** Over builtins satisfying
`ScratchHyp`, every run of a well-formed program's code is matched by a run
of the rewritten program's code from the same state, with the same kind of
outcome and halting reason and final states equal except possibly on the 64
scratch bytes. -/
theorem scratch_correct {B : Oracle (MSt R) H} {big : R → Prop} (hB : ScratchHyp B big) {p : Program}
    (hwf : WF p) : Simulates B Eq ScratchEq p (scratchProg p) := by
  unfold scratchProg
  split
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    exact scratch_with_correct hB (fun _ => rfl) hwf.mstore hwf.pop hwf.fp hg.2 hg.1
  · intro n y st st' o hin he
    subst hin
    refine ⟨o, he, ?_⟩
    cases o <;> simp [OutObs, ScratchEq, agree_refl]

/-! ## Faithfulness and the byte model -/

/-- `An::loop_head` as written in Rust: stop at the first head that one more
round does not grow. -/
def rustLoop (F : Live → Live) : Nat → Live → Live
  | 0, h => h
  | k + 1, h => if leB (F h) h then h else rustLoop F k (lor h (F h))

/-- Rust's loop (three rounds suffice) returns `iter F 2` on the 64 scratch
bytes, so `loopHead` is `loop_head`. -/
theorem rustLoop_eq {F : Live → Live} (hF : ∀ i h h', LeAt i h h' → LeAt i (F h) (F h')) :
    ∀ i, i < 64 → rustLoop F 3 L0 i = iter F 2 i := by
  intro i hi
  have hpost := iter_post hF
  simp only [rustLoop]
  by_cases h0 : leB (F L0) L0 = true
  · rw [if_pos h0]
    have h0' := (leB_iff _ _).1 h0
    have hf0 : F L0 i = false := by
      cases hx : F L0 i
      · rfl
      · exact absurd (h0' i hi hx) (by simp [L0])
    have h1 : iter F 1 i = false := by simp [iter, lor, L0, hf0]
    have hf1 : F (iter F 1) i = false := by
      cases hx : F (iter F 1) i
      · rfl
      · have := hF i (iter F 1) L0 (fun h => by rw [h1] at h; cases h) hx
        rw [hf0] at this; cases this
    have h2 : iter F 2 i = false := by
      show (iter F 1 i || F (iter F 1) i) = false
      simp [h1, hf1]
    rw [h2]
    rfl
  · rw [if_neg h0]
    have e1 : lor L0 (F L0) = iter F 1 := rfl
    rw [e1]
    by_cases h1 : leB (F (iter F 1)) (iter F 1) = true
    · rw [if_pos h1]
      have h1' := (leB_iff _ _).1 h1
      show iter F 1 i = (iter F 1 i || F (iter F 1) i)
      cases hx : F (iter F 1) i
      · simp
      · simp [h1' i hi hx]
    · rw [if_neg h1]
      have e2 : lor (iter F 1) (F (iter F 1)) = iter F 2 := rfl
      rw [e2]
      have h2 : leB (F (iter F 2)) (iter F 2) = true := (leB_iff _ _).2 (fun j _ hj => hpost j hj)
      rw [if_pos h2]

theorem loopHead_rust (T : Tab) (c : Ctx) (cnd : Expr) (post body : List Stmt) (l : Live) :
    ∀ i, i < 64 → rustLoop (loopF T c cnd post body l) 3 L0 i = loopHead T c cnd post body l i :=
  rustLoop_eq (loopF_at T c cnd post body l)

/-- S1 for `mload(p)` in the byte model: it reads exactly bytes [p, p + 32). -/
theorem mload_reads (p : Nat) (s s' : MSt R) (h : Agree (wordsAt (some p) (some 32)) s s') :
    MemoryProof.Spec.mload s.mem p = MemoryProof.Spec.mload s'.mem p := by
  unfold MemoryProof.Spec.mload
  apply MemoryProof.be_congr
  intro j h1 h2
  apply h.2 j
  by_cases h64 : 64 ≤ j
  · exact Or.inl h64
  · right
    by_cases hw : 2 ^ 256 ≤ p + 32
    · simp [wordsAt, hw, LAll]
    · show (if 32 = 0 then L0 else if 2 ^ 256 ≤ p + 32 then LAll else span p (p + 32)) j = true
      rw [if_neg (by decide), if_neg hw]
      simp only [span, decide_eq_true_eq]
      omega

/-- S2 for `mstore(p, v)` in the byte model: from states agreeing on
`L` minus its bytes, the stores agree on `L` (and leave the rest alone). -/
theorem mstore_kills (p v : Nat) (L : Live) (s s' : MSt R) (h : Agree (lminus L (span p (p + 32))) s s') :
    Agree L ⟨MemoryProof.Spec.mstore s.mem p v, s.rest⟩ ⟨MemoryProof.Spec.mstore s'.mem p v, s'.rest⟩ := by
  refine ⟨h.1, fun a ha => ?_⟩
  show MemoryProof.Spec.mstore s.mem p v a = MemoryProof.Spec.mstore s'.mem p v a
  unfold MemoryProof.Spec.mstore
  split
  · rfl
  · rename_i hin
    apply h.2 a
    rcases ha with ha | ha
    · exact Or.inl ha
    · by_cases h64 : 64 ≤ a
      · exact Or.inl h64
      · right
        simp only [lminus, ha, span, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
        omega

end Hyperdrive.ScratchProof
