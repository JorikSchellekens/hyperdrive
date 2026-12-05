import Hyperdrive.Boundary

/-
Call frames (runtime/rt/call.cairo: invoke, decode, set_returndata; the
callee side of rt::ctx: return and revert).

A callee ends in one of three ways, and the caller must see what the EVM
shows it:
  - return(data):  success 1, returndata = data, effects kept;
  - revert(data):  success 0, returndata = data, effects rolled back;
  - exceptional halt (any other panic): success 0, returndata empty,
    effects rolled back.
The callee's runtime encodes return as the Ok value [n, len, chunks...]
and revert as the panic ['hd_revert', len, chunks...]; Starknet may append
its own felts to panic data. Hypotheses (named, not proved):
  H-ROLLBACK: a failed inner call returns Err and Starknet (v0.13.4+)
    discards its storage writes, events, deploys and token movements;
  H-TAG: only rt::revert starts panic data with 'hd_revert'.
Under them `call_outcome` shows the caller's success flag and returndata
equal the EVM's (bytes via BoundaryProof.decode_eq), `rollback` the world
state, and `value_call` that a call with value moves exactly the EVM's
balances and leaves no allowance behind.
-/

namespace Hyperdrive.FramesProof

open Hyperdrive.BoundaryProof

/-- EVM end of a callee frame: data as bytes (cs: 16-byte chunks, len). -/
inductive End
  | ret (cs : Nat → Nat) (len : Nat)
  | revert (cs : Nat → Nat) (len : Nat)
  | halt

/-- What the call syscall gives back: Ok felts, or Err panic felts. A felt
list is a function from index plus the first felt. -/
inductive Sys
  | ok (d : Nat → Nat)
  | err (tag : Nat) (d : Nat → Nat)

def TAG : Nat := 0x68645f726576657274  -- 'hd_revert'

/-- The callee's encoding of its end. `extra` is whatever Starknet appends
past the encoding; `other` is the first felt of a non-revert panic. -/
def encode (extra : Nat → Nat) (other : Nat) : End → Sys
  | .ret cs len => .ok (fun k => if k = 0 then len else if k ≤ nChunks len then cs (k - 1) else extra k)
  | .revert cs len => .err TAG (fun k => if k = 0 then len else if k ≤ nChunks len then cs (k - 1) else extra k)
  | .halt => .err other (fun _ => 0)

/-- rt::call::decode: success, and the returned bytes as (decoded felts, len).
Ok: `from_felts(ret[1..])`; Err tagged: `from_felts_prefix(panic[1..])`;
other Err: empty. -/
def decodeSys : Sys → Bool × (Nat → Nat) × Nat
  | .ok d => (true, decode d, d 0)
  | .err t d => if t = TAG then (false, decode d, d 0) else (false, fun _ => 0, 0)

/-- What the EVM shows the caller: success and returndata (as a byte function). -/
def evmView : End → Bool × (Nat → Nat)
  | .ret cs len => (true, fun i => if i < len then byteAt cs (nChunks len) i else 0)
  | .revert cs len => (false, fun i => if i < len then byteAt cs (nChunks len) i else 0)
  | .halt => (false, fun _ => 0)

/-- The caller's view through the runtime equals the EVM's: same success
flag, same returndata length, and the same byte at every offset. -/
theorem call_outcome (e : End) (extra : Nat → Nat) (other : Nat) (hother : other ≠ TAG) :
    let r := decodeSys (encode extra other e)
    r.1 = (evmView e).1 ∧
    ∀ i, (if i < r.2.2 then byteAt r.2.1 (nChunks r.2.2) i else 0) = (evmView e).2 i := by
  cases e with
  | ret cs len =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [encode, decodeSys, evmView, ↓reduceIte]
    rw [decode_eq cs len _ (by simp) (fun k hk => by simp [show k + 1 ≤ nChunks len by omega])]
    split <;> simp_all
  | revert cs len =>
    refine ⟨by simp [encode, decodeSys, evmView], fun i => ?_⟩
    simp only [encode, decodeSys, evmView, ↓reduceIte]
    rw [decode_eq cs len _ (by simp) (fun k hk => by simp [show k + 1 ≤ nChunks len by omega])]
    split <;> simp_all
  | halt =>
    simp [encode, decodeSys, evmView, hother]

/-- `set_returndata`: memory receives min(outsize, len) bytes. -/
theorem copy_len (osz len : Nat) : (if osz < len then osz else len) = min osz len := by
  unfold min instMinNat minOfLe; simp only; split <;> split <;> omega

/-! World state and rollback. -/

/-- A world: storage of every contract, as slot functions. -/
abbrev World := Nat → Nat → Nat

/-- Starknet's inner call under H-ROLLBACK: the callee runs from w; Ok keeps
its world, Err restores w. -/
def snCall (w : World) (run : World → World × Bool) : World × Bool :=
  let (w', ok) := run w
  if ok then (w', true) else (w, false)

/-- The EVM's message call: the same. -/
def evmCall (w : World) (run : World → World × Bool) : World × Bool :=
  let (w', ok) := run w
  (if ok then w' else w, ok)

theorem rollback (w : World) (run : World → World × Bool) : snCall w run = evmCall w run := by
  unfold snCall evmCall; split; rename_i w' ok _; cases ok <;> rfl

/-! Calls with value (rt::value): approve the callee, call `__evm_call_value`,
whose first act is `transfer_from(caller, callee, v)`; on failure withdraw
the approval. -/

structure Tok where
  bal : Nat → Nat
  allow : Nat → Nat → Nat

def updB (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else f b

/-- ERC20 transfer (balance checked by the caller). -/
def transfer (t : Tok) (src dst v : Nat) : Tok :=
  let t1 := { t with bal := updB t.bal src (t.bal src - v) }
  { t1 with bal := updB t1.bal dst (t1.bal dst + v) }

def approve (t : Tok) (o s v : Nat) : Tok := { t with allow := fun a b => if a = o ∧ b = s then v else t.allow a b }

def transferFrom (t : Tok) (o s v : Nat) : Tok :=
  let t1 := transfer t o s v
  { t1 with allow := fun a b => if a = o ∧ b = s then t.allow o s - v else t1.allow a b }

/-- hyperdrive's call with value from `me` to contract `c`: `ok` is whether
the callee's body succeeded (its frame, including the pull, is rolled back
otherwise). -/
def hdValueCall (t : Tok) (me c v : Nat) (ok : Bool) : Tok :=
  let t1 := approve t me c v
  let t2 := if ok then transferFrom t1 me c v else t1
  if ok then t2 else approve t2 me c 0

/-- The EVM: value moves iff the call succeeds. -/
def evmValueCall (t : Tok) (me c v : Nat) (ok : Bool) : Nat → Nat :=
  if ok then (transfer t me c v).bal else t.bal

/-- Balances match the EVM, and no approval is left behind, whatever the
callee did. -/
theorem value_call (t : Tok) (me c v : Nat) (ok : Bool) :
    (hdValueCall t me c v ok).bal = evmValueCall t me c v ok ∧ (hdValueCall t me c v ok).allow me c = 0 := by
  cases ok
  · simp [hdValueCall, evmValueCall, approve]
  · refine ⟨?_, ?_⟩
    · simp [hdValueCall, evmValueCall, transferFrom, transfer, approve]
    · simp [hdValueCall, transferFrom, approve]

end Hyperdrive.FramesProof
