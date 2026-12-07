import Hyperdrive.Memory
import Hyperdrive.Boundary
import Hyperdrive.Registry
import Hyperdrive.Word

/-
Environment builtins (runtime/rt/ctx.cairo: calldataload, calldatasize,
calldatacopy, returndatasize, returndatacopy, codesize, codecopy,
datasize, dataoffset, msize, memoryguard, callvalue; runtime/rt/memory.cairo
`expand`; runtime/rt/env.cairo: caller, origin, address, balance,
extcodesize, timestamp, number, chainid, coinbase, blockhash, gas, tload,
tstore, setimmutable, loadimmutable, log, selfdestruct (in Value.lean's
terms), linkersymbol; runtime/rt/entry.cairo `dispatch_value`;
runtime/rt/alias.cairo: alias_of_at, alias_of_mode, tx_account_alias,
deployer; runtime/rt/call.cairo: the target address, the static flag,
delegatecall's entry flag; runtime/rt/adapter.cairo: selector, word,
arg_small, arg_address).

Two tiers. Builtins with an EVM meaning on Starknet (calldata, returndata,
code arguments, memory size, logs, the call target, the static flag) are
proved equal to the Yellow Paper. Builtins whose meaning is a deliberate
Starknet mapping (docs/diagnostics.md, "mapped" and "divergent": caller and
origin as 160-bit aliases, balances as value-token balances, extcodesize as
"is a hyperdrive contract", transient storage keyed by transaction hash,
blockhash with Starknet's 10-block lag, gas as a constant) are proved to
implement exactly the documented mapping, stated here as `Spec`.

Syscalls (get_execution_info, call_contract_syscall to the registry,
storage, emit_event) are trusted and appear as parameters.
-/

namespace Hyperdrive.EnvProof

open Hyperdrive.MemoryProof
open Hyperdrive.BoundaryProof

/-! ## Byte strings: calldata, returndata, code arguments -/

/-- The `Bytes` invariant (rt/bytes.cairo): chunks are u128 and every byte
at or past `len` is zero. `from_felts` establishes it (BoundaryProof). -/
def Inv (cs : Nat → Nat) (len : Nat) : Prop :=
  (∀ k, cs k < 2 ^ 128) ∧ ∀ i, len ≤ i → byteAt cs (nChunks len) i = 0

/-- The EVM's view of a byte string: byte i below len, zero past it. -/
def view (cs : Nat → Nat) (len : Nat) (i : Nat) : Nat := if i < len then byteAt cs (nChunks len) i else 0

namespace Rt

/-- `bytes::load_word(b, off)`: the same chunk arithmetic as memory's
`load` (Memory.lean), over `chunk(b, k)` (0 past the chunks). -/
def loadWord (cs : Nat → Nat) (len off : Nat) : Nat := MemoryProof.Rt.load (chunk cs (nChunks len)) off

/-- `bytes::load(b, off)` (calldataload): offsets that do not fit a u32 read 0. -/
def load (cs : Nat → Nat) (len off : Nat) : Nat := if off < 2 ^ 32 then loadWord cs len off else 0

/-- `ctx::clamp(f, len)`: the copy's source offset. -/
def clamp (f len : Nat) : Nat := if f ≥ len then len else f

end Rt

namespace Spec
/-- calldataload(p): the 32 bytes at p, zero past the end. -/
def load (B : Nat → Nat) (len p : Nat) : Nat := be (fun i => if i < len then B i else 0) p 32
end Spec

theorem be_zero (f : Nat → Nat) (a n : Nat) (h : ∀ j, a ≤ j → j < a + n → f j = 0) : be f a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [be]
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (a + n) (by omega) (by omega)]

theorem be_lt (f : Nat → Nat) (hf : ∀ j, f j < 256) (a n : Nat) : be f a n < 256 ^ n := by
  induction n with
  | zero => simp [be]
  | succ n ih =>
    simp only [be, Nat.pow_succ]
    have := hf (a + n)
    have : be f a n * 256 + f (a + n) < (be f a n + 1) * 256 := by omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ ih)

/-- calldataload reads exactly the EVM's 32 calldata bytes, zero past the
end, at every offset (offsets of 2^32 and more read 0, as they lie past any
calldata). -/
theorem calldataload_eq (cs : Nat → Nat) (len p : Nat) (h : Inv cs len) (hl : len < 2 ^ 32) :
    Rt.load cs len p = Spec.load (byteAt cs (nChunks len)) len p := by
  unfold Rt.load Spec.load
  split
  · unfold Rt.loadWord
    have hc : Chunked (chunk cs (nChunks len)) := by
      intro k; unfold chunk; split
      · exact h.1 k
      · exact Nat.two_pow_pos 128
    rw [load_eq _ hc]
    unfold Spec.mload
    apply be_congr
    intro j _ _
    show byteAt cs (nChunks len) j = _
    split
    · rfl
    · exact h.2 j (by omega)
  · rename_i hp
    exact (be_zero _ _ _ (fun j h1 _ => if_neg (by omega))).symm

/-- `calldatacopy`, `codecopy` and `create::prepare` copy from the clamped
offset: with copy_from_bytes zero-filling past the source's end
(`MemoryProof.copy_eq`), the source byte at distance d is the EVM's,
calldata[f + d] or 0 past the end, for every offset f. -/
theorem clamp_src (cs : Nat → Nat) (len f d : Nat) :
    srcAt (chunk cs (nChunks len)) len (Rt.clamp f len) d = view cs len (f + d) := by
  unfold srcAt Rt.clamp view
  split
  · simp only [show ¬ len + d < len by omega, ↓reduceIte, show ¬ f + d < len by omega]
  · rfl

/-- The source bytes past the end are zero, as `copy_eq` requires. -/
theorem copy_src_zero (cs : Nat → Nat) (len off : Nat) (h : Inv cs len) :
    ∀ d, len ≤ off + d → MemoryProof.Rt.sbyte (chunk cs (nChunks len)) (off + d) = 0 :=
  fun _ hd => h.2 _ hd

/-- calldatacopy / codecopy(t, f, s): after the copy every memory byte is
the EVM's: calldata[f + (a - t)] (zero past the end) for a in [t, t + s),
unchanged elsewhere. -/
theorem calldatacopy_eq (cs : Nat → Nat) (len t f s : Nat) (c : Nat → Nat) (h : Inv cs len) (a : Nat) :
    byteOf (MemoryProof.Rt.copy (chunk cs (nChunks len)) len t (Rt.clamp f len) s c) a =
      copied (fun d => view cs len (f + d)) (byteOf c) t s a := by
  have hsc : Chunked (chunk cs (nChunks len)) := by
    intro k; unfold chunk; split
    · exact h.1 k
    · exact Nat.two_pow_pos 128
  rw [copy_eq _ _ _ _ _ _ hsc (copy_src_zero cs len _ h)]
  unfold copied
  split
  · exact clamp_src cs len f _
  · rfl

/-! ### returndatacopy's bound -/

/-- `returndatacopy`'s check: end = f + s mod 2^256 (word::add); halt if it
wrapped (end < f) or passes the returndata. -/
def Rt.rdcHalts (f s len : Nat) : Bool :=
  let e := (f + s) % 2 ^ 256
  decide (e < f) || decide (e > len)

/-- The EVM (EIP-211): returndatacopy halts exceptionally iff f + s exceeds
the returndata size, computed without overflow. -/
theorem returndatacopy_halts (f s len : Nat) (hf : f < 2 ^ 256) (hs : s < 2 ^ 256) (hl : len < 2 ^ 256) :
    Rt.rdcHalts f s len = decide (f + s > len) := by
  unfold Rt.rdcHalts
  by_cases w : f + s < 2 ^ 256
  · rw [Nat.mod_eq_of_lt w]
    by_cases h : f + s > len <;> simp [h] <;> omega
  · have e : (f + s) % 2 ^ 256 = f + s - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have : f + s - 2 ^ 256 < f := by omega
    simp [this]; omega

/-- In range, returndatacopy copies returndata[f..f+s] exactly (no clamp
is needed: f + s ≤ len). -/
theorem returndatacopy_eq (cs : Nat → Nat) (len t f s : Nat) (c : Nat → Nat) (h : Inv cs len)
    (hin : f + s ≤ len) (a : Nat) :
    byteOf (MemoryProof.Rt.copy (chunk cs (nChunks len)) len t f s c) a =
      copied (fun d => view cs len (f + d)) (byteOf c) t s a := by
  have e : Rt.clamp f len = f := by unfold Rt.clamp; split <;> omega
  have := calldatacopy_eq cs len t f s c h a
  rw [e] at this
  exact this

/-! ### Memory size (msize) -/

/-- `memory::expand(m, off, len)` on the byte size. -/
def Rt.expand (size off len : Nat) : Nat :=
  if len = 0 then size else if off + len > size then (off + len + 31) / 32 * 32 else size

/-- The Yellow Paper's active words μ_i after touching [off, off + len). -/
def Spec.expand (mu off len : Nat) : Nat :=
  if len = 0 then mu else max mu ((off + len + 31) / 32)

/-- msize after an access is 32 times the Yellow Paper's μ_i'. -/
theorem expand_eq (mu off len : Nat) : Rt.expand (32 * mu) off len = 32 * Spec.expand mu off len := by
  unfold Rt.expand Spec.expand
  split
  · rfl
  · split <;> (simp only [Nat.max_def]; split <;> omega)

/-! ### Frame fields: the documented mapping -/

/-- The frame (rt::ctx::Frame) fields the size builtins read. -/
structure Frame where
  calldataLen : Nat
  returndataLen : Nat
  codeLen : Nat
  value : Nat
  isStatic : Bool

/-- calldatasize, returndatasize, codesize, callvalue, memoryguard,
datasize, dataoffset, gas as the runtime computes them. -/
def Rt.reads (f : Frame) (x : Nat) : List Nat :=
  [f.calldataLen, f.returndataLen, f.codeLen, f.value, x, 0, 0, 0xffffffffffffffff]

/-- The specs: the three sizes and the value of this frame; memoryguard is
the identity (solc annotation); in the creation object the virtual code is
the constructor arguments, every object has size and offset 0 (so solc's
`codecopy(p, datasize(self), sub(codesize(), datasize(self)))` copies the
arguments, `clamp_src`), and gas() is a fixed 2^64 - 1 (HD0150). -/
def Spec.reads (f : Frame) (x : Nat) : List Nat :=
  [f.calldataLen, f.returndataLen, f.codeLen, f.value, x, 0, 0, 2 ^ 64 - 1]

theorem frame_reads (f : Frame) (x : Nat) : Rt.reads f x = Spec.reads f x := rfl

/-- solc's constructor-argument copy: with datasize 0 it reads code bytes
[0, codesize), i.e. all constructor arguments, the EVM's tail of the init
code past the creation object. -/
theorem ctor_args_copy (codeLen : Nat) : codeLen - 0 = codeLen ∧ Rt.clamp 0 codeLen = 0 := by
  unfold Rt.clamp; constructor
  · rfl
  · split <;> omega

/-! ## The dispatcher's selector (rt::entry::dispatch_value, rt::adapter::selector) -/

theorem two224 : (2 : Nat) ^ 224 = 256 ^ 28 := by
  rw [show (224 : Nat) = 8 * 28 from rfl, Nat.pow_mul]

/-- `dispatch_value`: `w.high / 2^96` of the word at 0 is `shr(224, calldataload(0))`. -/
theorem dispatch_eq (cs : Nat → Nat) (len : Nat) (h : Inv cs len) (hl : len < 2 ^ 32) :
    Rt.loadWord cs len 0 / 2 ^ 128 / 2 ^ 96 = WordProof.Spec.shr 224 (Spec.load (byteAt cs (nChunks len)) len 0) := by
  have e := calldataload_eq cs len 0 h hl
  unfold Rt.load at e
  simp only [show (0 : Nat) < 2 ^ 32 by decide, ↓reduceIte] at e
  rw [Nat.div_div_eq_div_mul, ← e]
  unfold WordProof.Spec.shr
  simp

/-- The 4-byte selector is the first four calldata bytes: `load(cd, 0) / 2^224`
(rt::adapter::selector, past its `len < 4` check) is their big-endian value. -/
theorem selector_eq (B : Nat → Nat) (hB : ∀ i, B i < 256) (len : Nat) :
    Spec.load B len 0 / 2 ^ 224 = be (fun i => if i < len then B i else 0) 0 4 := by
  unfold Spec.load
  have hf : ∀ j, (fun i => if i < len then B i else 0) j < 256 := by
    intro j; simp only; split
    · exact hB j
    · decide
  rw [show (32 : Nat) = 4 + 28 from rfl, be_split, two224]
  have := be_lt _ hf (0 + 4) 28
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt this, Nat.zero_add]

/-! ## Adapters' ABI checks (rt::adapter) -/

/-- `arg_small`'s limit loop: `limit = 1; repeat bits times: limit *= 2`. -/
def Rt.limitLoop : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => Rt.limitLoop n (acc * 2)

theorem limitLoop_eq (n acc : Nat) : Rt.limitLoop n acc = acc * 2 ^ n := by
  induction n generalizing acc with
  | zero => simp [Rt.limitLoop]
  | succ n ih => rw [Rt.limitLoop, ih, Nat.pow_succ]; grind

/-- solc's decoder: argument k of `f(...)` is the word at 4 + 32k and must
lie inside calldata; a uintN / bool must be below 2^N; an address below
2^160. The adapter reverts exactly then. -/
def Rt.argOk (len k bits w : Nat) (isAddr : Bool) : Bool :=
  decide (¬ (4 + 32 * k + 32 > len)) &&
    (if isAddr then decide (¬ w > 2 ^ 160 - 1) else decide (¬ w ≥ Rt.limitLoop bits 1))

def Spec.argOk (len k bits w : Nat) (isAddr : Bool) : Bool :=
  decide (4 + 32 * (k + 1) ≤ len) && decide (w < 2 ^ (if isAddr then 160 else bits))

theorem argOk_eq (len k bits w : Nat) (isAddr : Bool) : Rt.argOk len k bits w isAddr = Spec.argOk len k bits w isAddr := by
  unfold Rt.argOk Spec.argOk
  rw [limitLoop_eq, Nat.one_mul]
  have : (¬ (4 + 32 * k + 32 > len)) ↔ (4 + 32 * (k + 1) ≤ len) := by omega
  cases isAddr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (congr 1 <;> apply decide_eq_decide.mpr <;> first | exact this | omega)

/-! ## Addresses (rt::alias, rt::env::caller / origin / address) -/

def LOW : Nat := 2 ^ 160

/-- `low160(a)`: `a & LOW160`. -/
def Rt.low160 (a : Nat) : Nat := a &&& (2 ^ 160 - 1)

theorem low160_eq (a : Nat) : Rt.low160 a = a % LOW := Nat.and_two_pow_sub_one_eq_mod a 160

/-- The registry's answers (trusted contract calls): `alias_of` (contracts
and claimed accounts) and `contract_alias_of` (contracts only), 0 for none. -/
structure Answers where
  aliasOf : Nat → Nat
  contractAliasOf : Nat → Nat

/-- `registry_alias(sel, a)`: the registry's answer, else the low 160 bits. -/
def Rt.registryAlias (reg : Nat) (ans : Nat → Nat) (a : Nat) : Nat :=
  if reg = 0 then Rt.low160 a else if ans a = 0 then Rt.low160 a else ans a

/-- The build constants of `addr_mode(mode)` (hd-lower contract.rs). -/
def ethAccounts (mode : Nat) : Bool := mode % 2 = 0
def starknetAliases (mode : Nat) : Bool := mode / 2 % 2 = 1

/-- `alias_of_at(a, me)` in a build of address mode `mode`. -/
def Rt.aliasOfAt (mode reg selfA : Nat) (R : Answers) (a me : Nat) : Nat :=
  if a = me then selfA else
  if starknetAliases mode && !ethAccounts mode then Rt.low160 a else
  if ethAccounts mode then Rt.registryAlias reg R.aliasOf a else Rt.registryAlias reg R.contractAliasOf a

/-- `alias_of_mode(a, mode)` (HdAbi, shared by every mode). -/
def Rt.aliasOfMode (mode reg selfA : Nat) (R : Answers) (a me : Nat) : Nat :=
  if a = me then selfA else
  if mode = 1 + 2 then Rt.low160 a else
  if mode = 1 then Rt.registryAlias reg R.contractAliasOf a else Rt.registryAlias reg R.aliasOf a

/-- HdAbi maps an address argument exactly as the contract's own build
would (`alias_of_at`), for each of the four address modes, given the mode
the typed entry point passes in its descriptor: `[3]` for mode 0, `[8 + m]`
otherwise (typed.rs `desc`), decoded as `t == 3 ? 0 : t - 8` (rt::abi). -/
theorem alias_of_mode_eq (mode reg selfA : Nat) (R : Answers) (a me : Nat) (hm : mode < 4) :
    let t := if mode = 0 then 3 else 8 + mode
    (if t = 3 then 0 else t - 8) = mode ∧
      Rt.aliasOfMode mode reg selfA R a me = Rt.aliasOfAt mode reg selfA R a me := by
  refine ⟨by split <;> simp_all <;> omega, ?_⟩
  unfold Rt.aliasOfMode Rt.aliasOfAt ethAccounts starknetAliases
  have : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

/-- The registry's answers drawn from a registry state (Registry.lean):
`alias_of` is `by_address`; `contract_alias_of` is `by_address` for a
contract (an alias that is not a claim). -/
def answers (r : RegistryProof.Reg) (cl : Nat → Bool) : Answers :=
  ⟨r.byAddr, fun x => if r.byAddr x ≠ 0 ∧ cl (r.byAddr x) = false then r.byAddr x else 0⟩

/-- With a registry, `alias_of_at` is Registry.lean's `aliasWith` in every
mode: the alias the registry theorems (`resolve_accounts_mode`,
`resolve_starknet_mode`, `resolve_registered`) resolve back. -/
theorem aliasOfAt_eq (mode reg selfA : Nat) (r : RegistryProof.Reg) (cl : Nat → Bool) (a me : Nat)
    (hm : mode < 4) (hreg : reg ≠ 0) (hme : a ≠ me) :
    Rt.aliasOfAt mode reg selfA (answers r cl) a me =
      RegistryProof.aliasWith r cl (mode % 2 = 1) (mode / 2 % 2 = 1) a := by
  unfold Rt.aliasOfAt Rt.registryAlias RegistryProof.aliasWith answers ethAccounts starknetAliases
  simp only [hme, hreg, ↓reduceIte, low160_eq, LOW, RegistryProof.LOW]
  have : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> split <;> simp_all

/-- `deployer(caller)`: through a Universal Deployer, the transaction's account. -/
def Rt.deployer (udc udcLegacy account caller : Nat) : Nat :=
  if caller = udc ∨ caller = udcLegacy then account else caller

/-- `caller_lookup`: the deployer behind the Starknet caller; the
transaction's account without a registry call when claims are ignored
(`tx_account_alias`); else `alias_of_at`. -/
def Rt.callerLookup (mode reg selfA udc udcL : Nat) (R : Answers) (caller account me : Nat) : Nat :=
  let src := Rt.deployer udc udcL account caller
  if src = account ∧ ethAccounts mode = false then Rt.low160 src
  else Rt.aliasOfAt mode reg selfA R src me

/-- The documented mapping (HD0101, HD0102): msg.sender is the alias, as
this contract sees it, of the caller, where a Universal Deployer stands for
the transaction's account. -/
def Spec.caller (mode reg selfA udc udcL : Nat) (R : Answers) (caller account me : Nat) : Nat :=
  Rt.aliasOfAt mode reg selfA R (Rt.deployer udc udcL account caller) me

/-- The transaction's account shortcut (`tx_account_alias`, claims ignored)
is `alias_of_at`, given A-TX-ACCOUNT: the account is not this contract and
not a registered contract. -/
theorem tx_shortcut (mode reg selfA : Nat) (r : RegistryProof.Reg) (cl : Nat → Bool) (account me : Nat)
    (he : ethAccounts mode = false)
    (hacct : account ≠ me ∧ (r.byAddr account = 0 ∨ cl (r.byAddr account) = true)) :
    Rt.low160 account = Rt.aliasOfAt mode reg selfA (answers r cl) account me := by
  unfold Rt.aliasOfAt
  rw [if_neg hacct.1]
  simp only [he, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · unfold Rt.registryAlias answers
    rcases hacct.2 with h0 | hc
    · simp [h0]
    · simp [hc]

/-- caller() implements the mapping: the registry-free shortcut for the
transaction's account gives what `alias_of_at` would, given A-TX-ACCOUNT
(the account is not this contract and not a registered contract). -/
theorem caller_lookup_eq (mode reg selfA udc udcL : Nat) (r : RegistryProof.Reg) (cl : Nat → Bool)
    (caller account me : Nat)
    (hacct : account ≠ me ∧ (r.byAddr account = 0 ∨ cl (r.byAddr account) = true)) :
    Rt.callerLookup mode reg selfA udc udcL (answers r cl) caller account me =
      Spec.caller mode reg selfA udc udcL (answers r cl) caller account me := by
  unfold Rt.callerLookup Spec.caller
  dsimp only
  by_cases hc : Rt.deployer udc udcL account caller = account ∧ ethAccounts mode = false
  · rw [if_pos hc, hc.1]
    exact tx_shortcut mode reg selfA r cl account me hc.2 hacct
  · rw [if_neg hc]

/-- origin(): the same mapping for the transaction's account. -/
def Rt.origin (mode reg selfA : Nat) (R : Answers) (account me : Nat) : Nat :=
  if ethAccounts mode = false then Rt.low160 account else Rt.aliasOfAt mode reg selfA R account me

theorem origin_eq (mode reg selfA : Nat) (r : RegistryProof.Reg) (cl : Nat → Bool) (account me : Nat)
    (hacct : account ≠ me ∧ (r.byAddr account = 0 ∨ cl (r.byAddr account) = true)) :
    Rt.origin mode reg selfA (answers r cl) account me = Rt.aliasOfAt mode reg selfA (answers r cl) account me := by
  unfold Rt.origin
  split
  · rename_i he; exact tx_shortcut mode reg selfA r cl account me he hacct
  · rfl

/-- caller()'s per-frame cache: NO_CALLER is u256 { high: 2^32, low: 0 } =
2^160, never a 160-bit alias. `forget_caller` resets it before any call or
create. -/
def NO_CALLER : Nat := 2 ^ 32 * 2 ^ 128

/-- `caller(ctx)`: the cached alias, or a lookup that fills the cache.
Returns (result, new cache). -/
def Rt.caller (cache lookup : Nat) : Nat × Nat := if cache ≠ NO_CALLER then (cache, cache) else (lookup, lookup)

/-- With the cache either empty or holding the current lookup (true from
frame start and after every forget_caller, while no other code runs), the
cached caller() returns what a fresh lookup does and keeps the invariant. -/
theorem caller_cache (cache lookup : Nat) (hl : lookup < LOW) (hc : cache = NO_CALLER ∨ cache = lookup) :
    Rt.caller cache lookup = (lookup, lookup) ∧ lookup ≠ NO_CALLER := by
  have hn : lookup ≠ NO_CALLER := by unfold NO_CALLER LOW at *; omega
  refine ⟨?_, hn⟩
  unfold Rt.caller
  rcases hc with rfl | rfl
  · simp
  · simp [hn]

/-! ## Block context (HD0151..HD0154) -/

/-- `blockhash(n)` with current block c and Starknet's block hashes H. -/
def Rt.blockhash (H : Nat → Nat) (c n : Nat) : Nat :=
  if n ≥ c then 0 else
  let back := c - n
  if back > 256 ∨ back < 10 then 0 else H n

/-- The EVM's BLOCKHASH: the hash of one of the 256 most recent complete blocks, else 0. -/
def Spec.blockhash (H : Nat → Nat) (c n : Nat) : Nat := if c - 256 ≤ n ∧ n < c then H n else 0

/-- blockhash is the EVM's except for the 9 most recent blocks, which
Starknet does not serve yet and read 0 (the divergence HD0153 names). -/
theorem blockhash_eq (H : Nat → Nat) (c n : Nat) :
    Rt.blockhash H c n = (if c - 9 ≤ n ∧ n < c then 0 else Spec.blockhash H c n) := by
  unfold Rt.blockhash Spec.blockhash
  by_cases h1 : n ≥ c
  · simp [h1, show ¬ n < c by omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c - n > 256 ∨ c - n < 10
    · rw [if_pos h2]
      rcases h2 with h | h
      · simp [show ¬ c - 9 ≤ n by omega, show ¬ c - 256 ≤ n by omega]
      · simp [show c - 9 ≤ n by omega, show n < c by omega]
    · rw [if_neg h2, if_neg (by omega), if_pos (by omega)]

/-! ## Transient storage (HD0121): keyed by transaction hash -/

/-- A transient store in transaction `tx`: slot, value. -/
structure TStore where
  tx : Nat
  slot : Nat
  val : Nat

/-- The runtime: every namespace a word map (StorageProof.write_eq);
`tstore` in transaction h writes namespace ns(h) = poseidon('hd.transient', h). -/
def Rt.trun (ns : Nat → Nat) (E : Nat → Nat → Nat) : List TStore → Nat → Nat → Nat
  | [] => E
  | w :: ws => Rt.trun ns (fun n s => if n = ns w.tx ∧ s = w.slot then w.val else E n s) ws

/-- EIP-1153: transient storage starts at 0 in every transaction and sees
only that transaction's stores. -/
def Spec.tload : List TStore → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: ws, h, s => if ws.any (fun x => x.tx = h ∧ x.slot = s) then Spec.tload ws h s
      else if w.tx = h ∧ w.slot = s then w.val else Spec.tload ws h s

theorem tload_cons (w : TStore) (ws : List TStore) (h s : Nat) :
    Spec.tload (w :: ws) h s = if ws.any (fun x => x.tx = h ∧ x.slot = s) then Spec.tload ws h s
      else if w.tx = h ∧ w.slot = s then w.val else Spec.tload ws h s := rfl

theorem trun_read (ns : Nat → Nat) (hns : ∀ a b, ns a = ns b → a = b) (E : Nat → Nat → Nat)
    (ws : List TStore) (h s : Nat) :
    Rt.trun ns E ws (ns h) s =
      if ws.any (fun x => x.tx = h ∧ x.slot = s) then Spec.tload ws h s else E (ns h) s := by
  induction ws generalizing E with
  | nil => simp [Rt.trun]
  | cons w ws ih =>
    simp only [Rt.trun]
    rw [ih]
    have key : (ns h = ns w.tx ∧ s = w.slot) ↔ (w.tx = h ∧ w.slot = s) := by
      constructor
      · rintro ⟨a, b⟩; exact ⟨(hns _ _ a).symm, b.symm⟩
      · rintro ⟨a, b⟩; exact ⟨by rw [a], b.symm⟩
    by_cases ha : ws.any (fun x => decide (x.tx = h ∧ x.slot = s)) = true
    · have hc : (w :: ws).any (fun x => decide (x.tx = h ∧ x.slot = s)) = true := by
        simp only [List.any_cons, ha, Bool.or_true]
      rw [if_pos ha, if_pos hc]
      rw [tload_cons]
      rw [if_pos ha]
    · rw [if_neg ha]
      by_cases hw : w.tx = h ∧ w.slot = s
      · have hc : (w :: ws).any (fun x => decide (x.tx = h ∧ x.slot = s)) = true := by
          simp only [List.any_cons, decide_eq_true hw, Bool.true_or]
        rw [if_pos hc, if_pos (key.mpr hw)]
        rw [tload_cons]
        rw [if_neg ha, if_pos hw]
      · have hc : ¬ (w :: ws).any (fun x => decide (x.tx = h ∧ x.slot = s)) = true := by
          simp only [List.any_cons, decide_eq_false hw, Bool.false_or]; exact ha
        rw [if_neg hc, if_neg (fun x => hw (key.mp x))]

/-- tload after any sequence of tstores (across transactions) is the EVM's
transient value, given fresh namespaces (never written before) and distinct
namespaces for distinct transactions (Poseidon collision resistance). -/
theorem tload_eq (ns : Nat → Nat) (hns : ∀ a b, ns a = ns b → a = b) (E : Nat → Nat → Nat)
    (hfresh : ∀ h s, E (ns h) s = 0) (ws : List TStore) (h s : Nat) :
    Rt.trun ns E ws (ns h) s = Spec.tload ws h s := by
  rw [trun_read ns hns E ws h s, hfresh]
  split
  · rfl
  · rename_i hn
    clear hfresh
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have h1 : ¬ ws.any (fun x => decide (x.tx = h ∧ x.slot = s)) = true := by
        intro c; apply hn; simp only [List.any_cons, c, Bool.or_true]
      have h2 : ¬ (w.tx = h ∧ w.slot = s) := by
        intro c; apply hn; simp only [List.any_cons, decide_eq_true c, Bool.true_or]
      rw [tload_cons, if_neg h1, if_neg h2]
      exact (ih h1).symm ▸ rfl

/-! ## Immutables (HD0122) -/

/-- `loadimmutable(name)`: this contract's immutable, or in a delegatecall
frame the code owner's (its `__hd_immutable` entry, `own_immutable`).
`S a name` is contract a's 'hd.immutable' slot `name`. -/
def Rt.loadimmutable (S : Nat → Nat → Nat) (codeOwner me name : Nat) : Nat :=
  if codeOwner = 0 then S me name else S codeOwner name

/-- On the EVM immutables are part of the code that runs: in a delegatecall
frame, the delegate's code. -/
def Spec.loadimmutable (S : Nat → Nat → Nat) (codeAddr name : Nat) : Nat := S codeAddr name

theorem loadimmutable_eq (S : Nat → Nat → Nat) (codeOwner me name : Nat) :
    Rt.loadimmutable S codeOwner me name =
      Spec.loadimmutable S (if codeOwner = 0 then me else codeOwner) name := by
  unfold Rt.loadimmutable Spec.loadimmutable; split <;> rfl

/-! ## Logs (HD0130) -/

/-- `log`'s keys: each topic as (high, low). -/
def Rt.keys : List Nat → List Nat
  | [] => []
  | t :: ts => t / 2 ^ 128 :: t % 2 ^ 128 :: Rt.keys ts

/-- A reader's decoding of the keys: pairs back to words. -/
def topicsOf : List Nat → List Nat
  | h :: l :: rest => (h * 2 ^ 128 + l) :: topicsOf rest
  | _ => []

/-- logN emits exactly N topics, recovered in order from 2N felts, each
below 2^128 (a u128 felt); a static frame halts first (`require_not_static`),
and the data is `to_felts(memory[p..p+s])` (BoundaryProof.decode_eq,
MemoryProof.read_eq). -/
theorem log_keys (ts : List Nat) :
    topicsOf (Rt.keys ts) = ts ∧ (Rt.keys ts).length = 2 * ts.length := by
  refine ⟨?_, ?_⟩
  · induction ts with
    | nil => rfl
    | cons t ts ih => simp only [Rt.keys, topicsOf, ih, Nat.div_add_mod']
  · induction ts with
    | nil => rfl
    | cons t ts ih => simp only [Rt.keys, List.length_cons, ih]; omega

theorem keys_u128 (ts : List Nat) (h : ∀ t ∈ ts, t < 2 ^ 256) : ∀ k ∈ Rt.keys ts, k < 2 ^ 128 := by
  induction ts with
  | nil => simp [Rt.keys]
  | cons t ts ih =>
    intro k hk
    simp only [Rt.keys, List.mem_cons] at hk
    have ht := h t (by simp)
    rcases hk with rfl | rfl | hk
    · exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact ht)
    · exact Nat.mod_lt _ (by decide)
    · exact ih (fun x hx => h x (by simp [hx])) k hk

/-! ## Calls: target, static flag, delegatecall entry -/

/-- The call target is the low 160 bits of the address word, as on the EVM. -/
theorem target_eq (a : Nat) : a &&& (2 ^ 160 - 1) = a % 2 ^ 160 := Nat.and_two_pow_sub_one_eq_mod a 160

/-- The callee frame's static flag: `call` passes this frame's, `staticcall`
true, `delegatecall` this frame's (slot 2 of the delegate flag). -/
inductive Op | call | staticcall | delegatecall
  deriving DecidableEq

def Rt.calleeStatic (op : Op) (st : Bool) : Bool :=
  match op with
  | .call => st
  | .staticcall => true
  | .delegatecall => st

/-- The EVM: STATICCALL sets the static flag; CALL and DELEGATECALL inherit it. -/
theorem callee_static (op : Op) (st : Bool) :
    Rt.calleeStatic op st = (st || decide (op = .staticcall)) := by
  cases op <;> cases st <;> rfl

/-- The delegatecall flag slots in the executing storage: 0 armed, 1 value,
2 static, 3 code owner. -/
abbrev Slots := Nat → Nat

def setS (s : Slots) (k v : Nat) : Slots := fun j => if j = k then v else s j

/-- `delegate_entry`: none (panic) unless armed; else clears and returns
(value, static, owner) and the slots. -/
def Rt.entry (s : Slots) : Option ((Nat × Bool × Nat) × Slots) :=
  if s 0 = 1 then some ((s 1, decide (s 2 = 1), s 3), setS s 0 0) else none

/-- `delegatecall`: arm, run the target's code by library call (the entry,
then the body, on the same storage; an Err rolls the library call back),
disarm. `body` gets what the entry returned. Returns the final slots and
what the body saw. -/
def Rt.delegatecall (s : Slots) (value : Nat) (st : Bool) (owner : Nat)
    (body : (Nat × Bool × Nat) → Slots → Option Slots) : Slots × Option (Nat × Bool × Nat) :=
  let armed := setS (setS (setS (setS s 0 1) 1 value) 2 (if st then 1 else 0)) 3 owner
  match Rt.entry armed with
  | none => (setS armed 0 0, none)
  | some (seen, s1) =>
    match body seen s1 with
    | some s2 => (setS s2 0 0, some seen)
    | none => (setS armed 0 0, some seen)

/-- The delegated code sees the delegating frame's value, static flag and
code owner, and runs with the flag cleared (so nothing it calls can enter
`__evm_delegatecall` on its storage); the flag is cleared afterwards
whether it returned or failed. -/
theorem delegatecall_ok (s : Slots) (value : Nat) (st : Bool) (owner : Nat)
    (body : (Nat × Bool × Nat) → Slots → Option Slots) :
    (Rt.delegatecall s value st owner body).2 = some (value, st, owner) ∧
      (Rt.delegatecall s value st owner body).1 0 = 0 ∧
      (∀ s1 seen, Rt.entry (setS (setS (setS (setS s 0 1) 1 value) 2 (if st then 1 else 0)) 3 owner) = some (seen, s1) → s1 0 = 0) := by
  have he : Rt.entry (setS (setS (setS (setS s 0 1) 1 value) 2 (if st then 1 else 0)) 3 owner) =
      some ((value, st, owner), setS (setS (setS (setS (setS s 0 1) 1 value) 2 (if st then 1 else 0)) 3 owner) 0 0) := by
    unfold Rt.entry setS
    cases st <;> simp
  refine ⟨?_, ?_, ?_⟩
  · unfold Rt.delegatecall; dsimp only; rw [he]; simp only; cases body (value, st, owner) _ <;> rfl
  · unfold Rt.delegatecall; dsimp only; rw [he]; simp only; cases body (value, st, owner) _ <;> simp [setS]
  · intro s1 seen h; rw [he] at h; cases h; simp [setS]

/-- A direct external call of `__evm_delegatecall` runs on the target's own
storage, where the flag is not armed: it panics, so no one forges msg.value. -/
theorem entry_unarmed (s : Slots) (h : s 0 ≠ 1) : Rt.entry s = none := by
  unfold Rt.entry; simp [h]

end Hyperdrive.EnvProof
