import Hyperdrive.Semantics
import Hyperdrive.Memory

/-!
# The Yul -> Yul passes before the lowering

`crates/hd-lower/src/fold.rs` and `memfwd.rs` rewrite Yul before it is
lowered, so the lowering (and `lower_correct`) is unchanged. This file
proves the facts each rewrite rests on.

- Folding (F1): a call of a pure builtin on literals evaluates exactly like
  the literal of its value (`fold_call`). "Pure" is a property of the
  builtin's oracle (`PureOn`): its result depends only on its arguments, it
  leaves the state alone and does not halt. `fold.rs`'s `eval` is the EVM
  definition of each folded builtin, tested against revm.
- Forwarding (M1, M2): after `mstore(o, v)`, `mload(o)` returns v
  (`mload_mstore`), and a write that leaves the bytes [o, o + 32) alone does
  not change what `mload(o)` returns (`mload_frame`; `mstore` at a disjoint
  offset is one such write, `mload_mstore_disjoint`). With
  `MemoryProof.load_eq` / `store_eq` the runtime's chunked memory has the
  same properties.
-/

namespace Hyperdrive.PassesProof

open Hyperdrive

variable {St H : Type}

/-! ## Folding -/

/-- The oracle's builtin `f` is the pure function `g`. -/
def PureOn (O : Oracle St H) (f : Name) (g : List Word → Word) : Prop :=
  ∀ vs st r, O f vs st r ↔ r = .val st [g vs]

theorem lits_eval (O : Oracle St H) (env : Name → Word) (st : St) :
    ∀ ls : List Word, Ev O env st (.args (ls.map .lit)) (.val st ls)
  | [] => .nil
  | _ :: ls => .cons (lits_eval O env st ls) .lit

theorem lits_eval_det (O : Oracle St H) (env : Name → Word) (st : St) :
    ∀ (ls : List Word) (r : Res St H), Ev O env st (.args (ls.map .lit)) r → r = .val st ls
  | [], r, h => by cases h; rfl
  | l :: ls, r, h => by
    cases h with
    | cons ht hh =>
      have := lits_eval_det O env st ls _ ht
      cases this
      cases hh
      rfl
    | haltTail ht => exact absurd (lits_eval_det O env st ls _ ht) (by simp)
    | haltHead ht hh =>
      have := lits_eval_det O env st ls _ ht
      cases this
      cases hh

/-- F1: folding a pure builtin applied to literals. -/
theorem fold_call (O : Oracle St H) (env : Name → Word) (f : Name) (g : List Word → Word)
    (hp : PureOn O f g) (ls : List Word) (st : St) (r : Res St H) :
    Ev O env st (.one (.call f (ls.map .lit))) r ↔ Ev O env st (.one (.lit (g ls))) r := by
  constructor
  · intro h
    cases h with
    | call ha ho =>
      have := lits_eval_det O env st ls _ ha
      cases this
      rw [(hp _ _ _).1 ho]
      exact .lit
    | callHalt ha => exact absurd (lits_eval_det O env st ls _ ha) (by simp)
  · intro h
    cases h
    exact .call (lits_eval O env st ls) ((hp _ _ _).2 rfl)

/-! ## Forwarding -/

open MemoryProof

/-- M2: mload(o) depends only on the bytes [o, o + 32). -/
theorem mload_frame (mem mem' : Nat → Nat) (o : Nat) (h : ∀ j, o ≤ j → j < o + 32 → mem' j = mem j) :
    Spec.mload mem' o = Spec.mload mem o :=
  be_congr _ _ _ _ h

/-- M1: mload right after mstore at the same offset returns the stored word. -/
theorem mload_mstore (mem : Nat → Nat) (o v : Nat) (hv : v < 2 ^ 256) :
    Spec.mload (Spec.mstore mem o v) o = v := by
  unfold Spec.mload
  have e : be (Spec.mstore mem o v) o 32 = be (fun j => v / 256 ^ (32 - 1 - j) % 256) 0 32 := by
    rw [show o = o + 0 from rfl, be_shift]
    apply be_congr
    intro j _ h2
    unfold Spec.mstore
    rw [if_pos (by omega)]
    congr 2
    congr 1
    omega
  rw [e, be_digits v 32 0 32 (by omega)]
  have : v < 256 ^ 32 := by
    have : (2 : Nat) ^ 256 = 256 ^ 32 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    omega
  simp [Nat.mod_eq_of_lt this]

/-- M2 for mstore: a store at a disjoint offset leaves mload(o) unchanged. -/
theorem mload_mstore_disjoint (mem : Nat → Nat) (o p v : Nat) (hd : o + 32 ≤ p ∨ p + 32 ≤ o) :
    Spec.mload (Spec.mstore mem p v) o = Spec.mload mem o := by
  apply mload_frame
  intro j h1 h2
  unfold Spec.mstore
  rw [if_neg (by omega)]

end Hyperdrive.PassesProof
