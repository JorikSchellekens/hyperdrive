import Hyperdrive.Frames

/-
Native value (runtime/rt/value.cairo; the value paths of rt/call.cairo
`call`/`invoke`, of rt/create.cairo `deploy`, and of runtime/registry.cairo
`fund_create`, `register_impl`, `create_failed`).

Value is the balance of the network's value token, an ERC20 named in the
alias registry (0: none). Hypothesis H-ERC20 (named, not proved): the token
behaves as a standard ERC20: `balance_of` answers the balance, `transfer`
and `transfer_from` succeed (returning true) exactly when the sender's
balance (and for `transfer_from` the allowance) covers the amount, and
`approve` always succeeds. Failed token calls change nothing. Starknet's
inner-call rollback is H-ROLLBACK (Frames.lean).

Proved here, against the EVM's value semantics (Yellow Paper, CALL and
CREATE: a value transfer that the sender cannot cover fails without running
the callee; otherwise the value moves before the callee runs and moves back
if the callee fails; value in a static frame is an exceptional halt):
  - `no_token`: without a value token every balance is 0 and every
    transfer fails, the EVM in a world without balances;
  - `receive_eq`: `__evm_call_value`'s entry hook pulls exactly the value
    the caller approved, and consumes the approval;
  - `call_value_eq`: a call with value, in every branch (static frame,
    insufficient balance, address without code, contract that returns or
    fails), leaves the token state (balances and allowances) and success
    flag the EVM's balances and flag would be, with no allowance left;
  - `value_native_halts`: value to a precompile or a native link halts the
    frame (a documented refusal, never a wrong transfer);
  - `value_unknown_fails`: value to an alias with no known Starknet
    address (Registry.lean `payeeOf` is none) fails, or halts in a static
    frame, and moves nothing (the EVM would pay that address; here the
    tokens would be lost);
  - `create_value_eq`: `new C{value: v}` (escrow in the registry, payout
    on registration, refund in `create_failed`) moves exactly the EVM's
    balances, and leaves no escrow or allowance behind.
-/

namespace Hyperdrive.ValueProof

open Hyperdrive.FramesProof

/-! ## The token (H-ERC20) -/

/-- ERC20 `transfer(dst, v)` from `src`: none if the balance does not cover it. -/
def erc20Transfer (t : Tok) (src dst v : Nat) : Option Tok :=
  if v ≤ t.bal src then some (transfer t src dst v) else none

/-- ERC20 `transfer_from(o, s, v)` by spender s (to s). -/
def erc20TransferFrom (t : Tok) (o s v : Nat) : Option Tok :=
  if v ≤ t.allow o s ∧ v ≤ t.bal o then some (transferFrom t o s v) else none

/-- What a token call gives `token_call`: `Ok([1])` and the new state, or a
failure (Err, or Ok with a false flag) and no change. -/
def tokenCall (token : Nat) (t : Tok) (r : Option Tok) : Bool × Tok :=
  if token = 0 then (false, t) else
  match r with
  | some t' => (true, t')
  | none => (false, t)

/-! ## rt::value, transcribed -/
namespace Rt

/-- `balance_of(who)`: 0 without a token. -/
def balanceOf (token : Nat) (t : Tok) (who : Nat) : Nat := if token = 0 then 0 else t.bal who

/-- `transfer(to, amount)` from this contract `me`. -/
def transfer (token : Nat) (t : Tok) (me dst v : Nat) : Bool × Tok :=
  tokenCall token t (erc20Transfer t me dst v)

/-- `approve(spender, amount)` by `me`. -/
def approve (token : Nat) (t : Tok) (me s v : Nat) : Bool × Tok :=
  tokenCall token t (some (FramesProof.approve t me s v))

/-- `receive(value)` in contract `me` called by `src`: none is the panic
'hd: value not received'. -/
def receive (token : Nat) (t : Tok) (src me v : Nat) : Option Tok :=
  if v = 0 then some t else
  let r := tokenCall token t (erc20TransferFrom t src me v)
  if r.1 then some r.2 else none

end Rt

/-- The EVM's balance view of the runtime: the token balance, or 0 for all
without a token. -/
def evmBal (token : Nat) (t : Tok) (a : Nat) : Nat := Rt.balanceOf token t a

theorem no_token (t : Tok) (me a v : Nat) :
    Rt.balanceOf 0 t a = 0 ∧ (Rt.transfer 0 t me a v).1 = false ∧ (Rt.approve 0 t me a v).1 = false ∧
    (v ≠ 0 → Rt.receive 0 t a me v = none) := by
  refine ⟨rfl, rfl, rfl, fun hv => ?_⟩
  simp [Rt.receive, hv, tokenCall]

/-- The entry hook pulls exactly `v` from the caller, given the caller's
approval of exactly `v` (what `call` gives) and its balance. -/
theorem receive_eq (token : Nat) (t : Tok) (src me v : Nat) (htok : token ≠ 0)
    (ha : t.allow src me = v) (hb : v ≤ t.bal src) :
    ∃ t', Rt.receive token t src me v = some t' ∧ t'.bal = (FramesProof.transfer t src me v).bal ∧
      t'.allow src me = 0 := by
  unfold Rt.receive
  by_cases hv : v = 0
  · subst hv
    refine ⟨t, by simp, ?_, ha⟩
    funext b
    simp only [FramesProof.transfer, updB, Nat.sub_zero, Nat.add_zero]
    by_cases h1 : b = me <;> by_cases h2 : b = src <;> simp_all
  · have hc : erc20TransferFrom t src me v = some (transferFrom t src me v) := by
      simp [erc20TransferFrom, ha, hb]
    simp only [hv, ↓reduceIte, tokenCall, htok, hc]
    refine ⟨_, rfl, rfl, ?_⟩
    simp [transferFrom, ha]

/-! ## A call with value (rt::call::call / invoke) -/

/-- What the call reaches (rt::alias::resolve_adapter, rt::precompile). -/
inductive Target
  | precompile
  | native (a : Nat)     -- a native Cairo contract behind a link (adapter)
  | codeless (a : Nat)   -- an address without code, a known account (Registry.lean `payeeOf`)
  | unknown              -- an address without code that no known account has (`payeeOf` none)
  | contract (c : Nat)   -- a hyperdrive contract

/-- How the calling frame goes on: an exceptional halt, or a success flag
and the token state. -/
inductive Res
  | halt
  | done (ok : Bool) (t : Tok)

/-- `call(g, a, v, ...)` from `me` in a frame with static flag `st`.
`body` is the callee's code after its entry hook, on the token state it
starts from: some (its end state) if it returns, none if it fails. -/
def Rt.call (token : Nat) (t : Tok) (st : Bool) (me v : Nat) (tgt : Target) (body : Tok → Option Tok) : Res :=
  if v ≠ 0 ∧ st then .halt else
  if v ≠ 0 ∧ Rt.balanceOf token t me < v then .done false t else
  match tgt with
  | .precompile => if v ≠ 0 then .halt else .done true t
  | .native _ => if v ≠ 0 then .halt else .done true t
  | .codeless a =>
    if v ≠ 0 then let r := Rt.transfer token t me a v; .done r.1 r.2 else .done true t
  | .unknown => if v ≠ 0 then .done false t else .done true t
  | .contract c =>
    if v ≠ 0 then
      let a := Rt.approve token t me c v
      if ¬ a.1 then .halt else
      -- `__evm_call_value`: receive, then the body; Err rolls back to a.2
      let r := match Rt.receive token a.2 me c v with
        | some t1 => (match body t1 with | some t2 => (true, t2) | none => (false, a.2))
        | none => (false, a.2)
      if r.1 then .done true r.2 else .done false (Rt.approve token r.2 me c 0).2
    else
      match body t with
      | some t2 => .done true t2
      | none => .done false t

/-- The EVM's CALL with value (precompiles and native links aside). -/
def Spec.call (token : Nat) (t : Tok) (st : Bool) (me v : Nat) (tgt : Target) (body : Tok → Option Tok) : Res :=
  if v ≠ 0 ∧ st then .halt else
  if v ≠ 0 ∧ evmBal token t me < v then .done false t else
  match tgt with
  | .precompile => .done true t
  | .native _ => .done true t
  | .codeless a => .done true (if v ≠ 0 then FramesProof.transfer t me a v else t)
  | .unknown => .done true t  -- without value only (value: `value_unknown_fails`)
  | .contract c =>
    let t1 := if v ≠ 0 then FramesProof.transfer t me c v else t
    match body t1 with
    | some t2 => .done true t2
    | none => .done false t

/-- Pulling the approved value leaves the token as a plain transfer would,
when no allowance from `me` to `c` was outstanding. -/
theorem pull_eq (t : Tok) (me c v : Nat) (h0 : t.allow me c = 0) :
    transferFrom (FramesProof.approve t me c v) me c v = FramesProof.transfer t me c v := by
  unfold transferFrom FramesProof.transfer FramesProof.approve
  simp only
  congr 1
  funext a b
  by_cases h : a = me ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h; simp [h0]
  · simp [h]

theorem unapprove_eq (t : Tok) (me c v : Nat) (h0 : t.allow me c = 0) :
    FramesProof.approve (FramesProof.approve t me c v) me c 0 = t := by
  unfold FramesProof.approve
  cases t with
  | mk bal allow =>
    simp only [Tok.mk.injEq, true_and]
    funext a b
    by_cases h : a = me ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp at h0 ⊢; exact h0.symm
    · simp [h]

/-- A call with value in every branch the EVM defines (not to a precompile
or native link, nor with value to an unknown address) ends as the EVM's:
same halt or success flag, same token state. The hypothesis `h0` is the
invariant `FramesProof.value_call` maintains: no allowance from this
contract to the callee is outstanding. -/
theorem call_value_eq (token : Nat) (t : Tok) (st : Bool) (me v : Nat) (tgt : Target)
    (body : Tok → Option Tok)
    (htgt : ∀ a, tgt ≠ .precompile ∧ tgt ≠ .native a)
    (hu : tgt = .unknown → v = 0)
    (h0 : ∀ c, tgt = .contract c → t.allow me c = 0) :
    Rt.call token t st me v tgt body = Spec.call token t st me v tgt body := by
  unfold Rt.call Spec.call evmBal
  split
  · rfl
  split
  · rfl
  rename_i hst hbal
  cases tgt with
  | precompile => exact absurd rfl (htgt 0).1
  | native a => exact absurd rfl (htgt a).2
  | codeless a =>
    simp only
    split
    · rename_i hv
      have htok : token ≠ 0 := by
        intro h; subst h; simp [Rt.balanceOf] at hbal; omega
      have hb : v ≤ t.bal me := by simp [Rt.balanceOf, htok] at hbal; omega
      simp [Rt.transfer, tokenCall, htok, erc20Transfer, hb]
    · rfl
  | unknown =>
    have hv := hu rfl
    simp [hv]
  | contract c =>
    simp only
    have hc := h0 c rfl
    split
    · rename_i hv
      have htok : token ≠ 0 := by
        intro h; subst h; simp [Rt.balanceOf] at hbal; omega
      have hb : v ≤ t.bal me := by simp [Rt.balanceOf, htok] at hbal; omega
      have ha : (FramesProof.approve t me c v).allow me c = v := by simp [FramesProof.approve]
      have hab : (FramesProof.approve t me c v).bal = t.bal := rfl
      have hc2 : erc20TransferFrom (FramesProof.approve t me c v) me c v = some (FramesProof.transfer t me c v) := by
        simp [erc20TransferFrom, ha, hab, hb, pull_eq t me c v hc]
      simp only [Rt.approve, tokenCall, htok, ↓reduceIte]
      simp only [Rt.receive, hv, ↓reduceIte, tokenCall, htok, hc2]
      cases body (FramesProof.transfer t me c v) with
      | some t2 => simp
      | none => simp [unapprove_eq t me c v hc]
    · cases body t <;> rfl

/-- Value to a precompile or a native link halts the calling frame (the
runtime refuses rather than lose the value; documented in rt::call). -/
theorem value_native_halts (token : Nat) (t : Tok) (st : Bool) (me v a : Nat) (body : Tok → Option Tok)
    (hv : v ≠ 0) (hb : v ≤ Rt.balanceOf token t me) :
    Rt.call token t st me v .precompile body = .halt ∧ Rt.call token t st me v (.native a) body = .halt := by
  unfold Rt.call
  by_cases hs : st = true
  · simp [hv, hs]
  · have : ¬ Rt.balanceOf token t me < v := by omega
    simp [hv, hs, this]

/-- Value to an alias with no known Starknet address never moves tokens:
the call halts in a static frame and otherwise fails with the token state
unchanged (Solidity's `transfer` then reverts, `call` returns false). -/
theorem value_unknown_fails (token : Nat) (t : Tok) (st : Bool) (me v : Nat) (body : Tok → Option Tok)
    (hv : v ≠ 0) :
    Rt.call token t st me v .unknown body = (if st then .halt else .done false t) := by
  unfold Rt.call
  cases st <;> simp [hv]

/-! ## create with value (rt::create::deploy, HdRegistry) -/

/-- The token and the registry's escrow for this creator. -/
structure CState where
  t : Tok
  escrow : Nat

/-- `deploy` with value v from `me` (registry `reg`, child `ch`). `ctor` is
the child's constructor body (after registration) on the token state:
some if it succeeds. Value 0 skips the escrow. none is a halt. Returns
(success, state). -/
def Rt.create (token : Nat) (s : CState) (st : Bool) (me reg ch v : Nat) (ctor : Tok → Option Tok) :
    Option (Bool × CState) :=
  if st then none else
  if v ≠ 0 ∧ Rt.balanceOf token s.t me < v then some (false, s) else
  -- approve the registry, `fund_create` pulls the value into escrow
  let s1 : CState :=
    if v ≠ 0 then
      let a := Rt.approve token s.t me reg v
      match erc20TransferFrom a.2 me reg v with
      | some t' => ⟨t', s.escrow + v⟩
      | none => s
    else s
  -- `__hd_init`: register (pays out the escrow), then the constructor; Err rolls back
  let paid : Tok := if s1.escrow ≠ 0 then FramesProof.transfer s1.t reg ch s1.escrow else s1.t
  match ctor paid with
  | some t2 => some (true, ⟨t2, 0⟩)
  | none =>
    -- `create_failed`: refund the escrow
    some (false, ⟨if s1.escrow ≠ 0 then FramesProof.transfer s1.t reg me s1.escrow else s1.t, 0⟩)

/-- The EVM's CREATE with value: the value moves to the new account before
its init code runs, and stays with the creator if it fails. -/
def Spec.create (token : Nat) (t : Tok) (st : Bool) (me ch v : Nat) (ctor : Tok → Option Tok) :
    Option (Bool × Tok) :=
  if st then none else
  if v ≠ 0 ∧ evmBal token t me < v then some (false, t) else
  match ctor (if v ≠ 0 then FramesProof.transfer t me ch v else t) with
  | some t2 => some (true, t2)
  | none => some (false, t)

/-- Two transfers through the registry are one transfer, for the balances. -/
theorem via_reg (t : Tok) (me reg ch v : Nat) (hm : me ≠ reg) (hc : ch ≠ reg) (_hb : v ≤ t.bal me) :
    (FramesProof.transfer (FramesProof.transfer t me reg v) reg ch v).bal = (FramesProof.transfer t me ch v).bal := by
  funext b
  simp only [FramesProof.transfer, updB]
  by_cases h1 : b = ch <;> by_cases h2 : b = reg <;> by_cases h3 : b = me <;> simp_all <;> omega

theorem back_reg (t : Tok) (me reg v : Nat) (hm : me ≠ reg) (_hb : v ≤ t.bal me) :
    (FramesProof.transfer (FramesProof.transfer t me reg v) reg me v).bal = t.bal := by
  funext b
  simp only [FramesProof.transfer, updB]
  by_cases h2 : b = reg <;> by_cases h3 : b = me <;> simp_all <;> omega

/-- `new C{value: v}`: the creator's success and every balance are the
EVM's, and the registry's escrow returns to 0. With value, the constructor
sees the same balances as on the EVM; `ctor` is taken to depend on the
balances only (`hctor`; the allowance the creator gave the registry is
consumed to 0, `h0`). -/
theorem create_value_eq (token : Nat) (t : Tok) (st : Bool) (me reg ch v : Nat) (ctor : Tok → Option Tok)
    (hm : me ≠ reg) (hc : ch ≠ reg) (h0 : t.allow me reg = 0)
    (hctor : ∀ x y : Tok, x.bal = y.bal → (ctor x).map Tok.bal = (ctor y).map Tok.bal ∧ ((ctor x).isSome = (ctor y).isSome)) :
    ((Rt.create token ⟨t, 0⟩ st me reg ch v ctor).map (fun r => (r.1, r.2.t.bal, r.2.escrow))) =
      ((Spec.create token t st me ch v ctor).map (fun r => (r.1, r.2.bal, 0))) := by
  unfold Rt.create Spec.create evmBal
  split
  · rfl
  split
  · rfl
  rename_i hbal
  simp only
  by_cases hv : v = 0
  · subst hv
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases ctor t <;> rfl
  · have htok : token ≠ 0 := by
      intro h; subst h; simp [Rt.balanceOf] at hbal; omega
    have hb : v ≤ t.bal me := by simp [Rt.balanceOf, htok] at hbal; omega
    have ha : (FramesProof.approve t me reg v).allow me reg = v := by simp [FramesProof.approve]
    have hc2 : erc20TransferFrom (FramesProof.approve t me reg v) me reg v = some (FramesProof.transfer t me reg v) := by
      have hab : (FramesProof.approve t me reg v).bal = t.bal := rfl
      simp only [erc20TransferFrom, ha, hab, hb, pull_eq t me reg v h0]
      simp
    simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, Rt.approve, tokenCall, htok, hc2, Nat.zero_add]
    have e := via_reg t me reg ch v hm hc hb
    obtain ⟨hmap, hsome⟩ := hctor _ _ e
    revert hmap hsome
    cases h1 : ctor (FramesProof.transfer (FramesProof.transfer t me reg v) reg ch v) <;>
      cases h2 : ctor (FramesProof.transfer t me ch v) <;> simp_all [back_reg t me reg v hm hb]

/-! ## selfdestruct (rt::env::selfdestruct, HD0164) -/

/-- `selfdestruct(b)` in contract `me`, beneficiary `to` (resolved alias);
`created` is `created_this_tx()`; `known` is whether the beneficiary is a
contract or a known account (Registry.lean `payeeOf`). none is a halt. -/
def Rt.selfdestruct (token : Nat) (t : Tok) (st created known : Bool) (me dst : Nat) : Option Tok :=
  if st then none else if created then none else
  let bal := Rt.balanceOf token t me
  if bal = 0 then some t else if dst = me then some t else
  if ¬ known then none else
  let r := Rt.transfer token t me dst bal
  if r.1 then some r.2 else none

/-- EIP-6780 for a contract not created in this transaction: halts in a
static frame; else the whole balance goes to the beneficiary (staying put
if that is the contract itself), and the account and storage remain. -/
def Spec.selfdestruct (token : Nat) (t : Tok) (st : Bool) (me dst : Nat) : Option (Nat → Nat) :=
  if st then none else
  some (if dst = me then evmBal token t else evmBal token (FramesProof.transfer t me dst (evmBal token t me)))

/-- selfdestruct moves exactly the EIP-6780 balances (the contract created
in the same transaction, which the EVM would delete, halts instead: the
documented refusal). -/
theorem selfdestruct_eq (token : Nat) (t : Tok) (st : Bool) (me dst : Nat) :
    (Rt.selfdestruct token t st false true me dst).map (evmBal token) = Spec.selfdestruct token t st me dst := by
  unfold Rt.selfdestruct Spec.selfdestruct
  cases st
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases htok : token = 0
    · subst htok
      simp [Rt.balanceOf, evmBal]
      intro _; rfl
    · by_cases hd : dst = me
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        by_cases hb : Rt.balanceOf token t me = 0
        · simp only [hb, ↓reduceIte, Option.map_some]
          congr 1
          funext a
          simp only [evmBal, Rt.balanceOf, htok, ↓reduceIte] at hb ⊢
          simp only [FramesProof.transfer, updB, hb, Nat.sub_zero, Nat.add_zero]
          by_cases h1 : a = dst <;> by_cases h2 : a = me <;> simp_all
        · have hc : erc20Transfer t me dst (t.bal me) = some (FramesProof.transfer t me dst (t.bal me)) := by
            simp [erc20Transfer]
          simp only [Rt.balanceOf, htok, ↓reduceIte] at hb
          simp [Rt.transfer, tokenCall, htok, Rt.balanceOf, hc, hb, evmBal]
  · rfl

/-- selfdestruct to a beneficiary with no known Starknet address halts
(when there is a balance to move) and never moves tokens. -/
theorem selfdestruct_unknown (token : Nat) (t t' : Tok) (st created : Bool) (me dst : Nat)
    (h : Rt.selfdestruct token t st created false me dst = some t') : t' = t := by
  unfold Rt.selfdestruct at h
  by_cases a : st = true
  · simp [a] at h
  by_cases b : created = true
  · simp [b] at h
  simp only [a, b, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact (Option.some.inj h).symm
  split at h
  · exact (Option.some.inj h).symm
  simp at h

end Hyperdrive.ValueProof
