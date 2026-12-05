/-
create and create2 (runtime/registry.cairo: create_address, create2_address,
register, create_failed; runtime/rt/create.cairo; runtime/rt/alias.cairo:
defer, take_deferred).

1. The CREATE address preimage `create_address` builds is the Yellow Paper's
   RLP([sender as 20 bytes, nonce as a scalar]) for every 64-bit nonce
   (`create_rlp`), and the CREATE2 preimage is EIP-1014's
   0xff ++ sender(20) ++ salt(32) ++ inithash(32) (`create2_layout`). The
   digest's byte order and the [12..] slice are Keccak.lean's `digest_eq`
   and a 160-bit mask.
2. The creator's EVM nonce advances by exactly one per CREATE, whether the
   constructor succeeds or reverts, and a successful child gets the address
   of the nonce before (`create_nonce`).
3. Two-phase deployment: the Solidity constructor (`__hd_init`) runs at
   most once and only for the deployer (`init_once`).
-/

namespace Hyperdrive.CreateProof

/-! Big-endian byte strings. -/

/-- Value of a big-endian byte list. -/
def beVal : List Nat → Nat
  | [] => 0
  | b :: t => b * 256 ^ t.length + beVal t

/-- k big-endian bytes of s: byte i (from the right) is s / 256^i % 256. This
is the runtime's `while k > 0 { k -= 1; append(s / pow256(k) % 256) }` and
`append_word(w, 16)`. -/
def bytesBE : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s => (s / 256 ^ k % 256) :: bytesBE k s

theorem bytesBE_length (k s : Nat) : (bytesBE k s).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bytesBE, ih]

theorem bytesBE_val (k s : Nat) : beVal (bytesBE k s) = s % 256 ^ k := by
  induction k with
  | zero => simp [bytesBE, beVal, Nat.mod_one]
  | succ k ih =>
    simp only [bytesBE, beVal, bytesBE_length, ih]
    rw [Nat.mod_pow_succ]; grind

theorem bytesBE_lt (k s : Nat) : ∀ b ∈ bytesBE k s, b < 256 := by
  induction k with
  | zero => simp [bytesBE]
  | succ k ih =>
    intro b hb; simp only [bytesBE, List.mem_cons] at hb
    rcases hb with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact ih b h

/-- The low k bytes of s only depend on s mod 256^k... and the high part:
k + j bytes of s are the k bytes of s / 256^j, then the j bytes of s. This is
`append_word(high, 16); append_word(low, 16)` for a u256. -/
theorem bytesBE_split (k j s : Nat) : bytesBE (k + j) s = bytesBE k (s / 256 ^ j) ++ bytesBE j s := by
  induction k with
  | zero => simp [bytesBE]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [bytesBE, ih, List.cons_append, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [Nat.add_comm j k]

theorem bytesBE_mod (k s m : Nat) (h : 256 ^ k ∣ m) : bytesBE k (s % m) = bytesBE k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bytesBE]
    have hk : 256 ^ k ∣ m := Nat.dvd_trans (Nat.pow_dvd_pow 256 (Nat.le_succ k)) h
    rw [ih hk]
    congr 1
    obtain ⟨c, hc⟩ := h
    subst hc
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

/-! Minimal big-endian encoding of a scalar (the Yellow Paper's BE). -/

/-- Little-endian digits, as the runtime's loop `while x != 0 { be.append(x % 256); x /= 256 }`. -/
def le (x : Nat) : List Nat := if x = 0 then [] else x % 256 :: le (x / 256)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- BE(n): the runtime reads `le` backwards. -/
def BE (n : Nat) : List Nat := (le n).reverse

theorem beVal_snoc (l : List Nat) (b : Nat) : beVal (l ++ [b]) = beVal l * 256 + b := by
  induction l with
  | nil => simp [beVal]
  | cons a t ih =>
    simp only [List.cons_append, beVal, List.length_append, List.length_cons, List.length_nil, ih, Nat.pow_succ]
    grind

theorem BE_val (n : Nat) : beVal (BE n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold BE
    rw [le]
    split
    · subst_vars; rfl
    · rename_i h
      rw [List.reverse_cons, beVal_snoc]
      have := ih (n / 256) (Nat.div_lt_self (by omega) (by decide))
      unfold BE at this; rw [this]; omega

theorem BE_lt (n : Nat) : ∀ b ∈ BE n, b < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold BE; rw [le]
    split
    · simp
    · rename_i h
      intro b hb
      rw [List.reverse_cons, List.mem_append] at hb
      rcases hb with hb | hb
      · exact ih (n / 256) (Nat.div_lt_self (by omega) (by decide)) b hb
      · simp at hb; rw [hb]; exact Nat.mod_lt _ (by decide)

/-- BE(n) has no leading zero byte: it is the minimal encoding. -/
theorem BE_minimal (n : Nat) : (BE n).head? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold BE; rw [le]
    split
    · simp
    · rename_i h
      rw [List.reverse_cons]
      by_cases z : n / 256 = 0
      · rw [le]; simp only [z, ↓reduceIte, List.reverse_nil, List.nil_append, List.head?_cons, ne_eq,
          Option.some.injEq]
        omega
      · have := ih (n / 256) (Nat.div_lt_self (by omega) (by decide))
        unfold BE at this
        have ne : (le (n / 256)).reverse ≠ [] := by
          intro e; have := congrArg beVal e
          rw [show beVal (le (n / 256)).reverse = n / 256 from BE_val (n / 256)] at this
          exact z this
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ne
        rw [hx] at this ⊢; simpa using this

theorem le_length (n k : Nat) (h : n < 256 ^ k) : (le n).length ≤ k := by
  induction k generalizing n with
  | zero => simp at h; subst h; rw [le]; simp
  | succ k ih =>
    rw [le]; split
    · simp
    · simp only [List.length_cons]
      have := ih (n / 256) (by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by grind))
      omega

theorem BE_length (n k : Nat) (h : n < 256 ^ k) : (BE n).length ≤ k := by
  unfold BE; rw [List.length_reverse]; exact le_length n k h

theorem BE_small (n : Nat) (h0 : n ≠ 0) (h : n < 256) : BE n = [n] := by
  unfold BE; rw [le]; simp only [h0, ↓reduceIte]
  have : n / 256 = 0 := Nat.div_eq_of_lt h
  rw [this, le]; simp [Nat.mod_eq_of_lt h]

theorem BE_long (n : Nat) (h : 256 ≤ n) : 2 ≤ (BE n).length := by
  unfold BE; rw [le]; simp only [show n ≠ 0 by omega, ↓reduceIte, List.reverse_cons, List.length_append,
    List.length_reverse, List.length_cons, List.length_nil]
  rw [le]; simp only [show n / 256 ≠ 0 by omega, ↓reduceIte, List.length_cons]; omega

/-! RLP (Yellow Paper, appendix B). -/

def rlpStr (bs : List Nat) : List Nat :=
  if bs.length = 1 ∧ bs.head? = some (bs.headD 0) ∧ bs.headD 0 < 128 then bs
  else if bs.length < 56 then (128 + bs.length) :: bs
  else (183 + (BE bs.length).length) :: BE bs.length ++ bs

def rlpList (payload : List Nat) : List Nat :=
  if payload.length < 56 then (192 + payload.length) :: payload
  else (247 + (BE payload.length).length) :: BE payload.length ++ payload

/-- The runtime's rlp(nonce) in `create_address`. -/
def nonceEnc (n : Nat) : List Nat :=
  if n = 0 then [128] else if n < 128 then [n] else (128 + (BE n).length) :: BE n

/-- `create_address`'s keccak input: [0xc0 + 21 + |rlp(nonce)|, 0x94,
sender's 20 bytes, rlp(nonce)]. -/
def createPre (s n : Nat) : List Nat := (192 + 21 + (nonceEnc n).length) :: 148 :: (bytesBE 20 s ++ nonceEnc n)

theorem nonceEnc_eq (n : Nat) (h : n < 2 ^ 64) : nonceEnc n = rlpStr (BE n) := by
  unfold nonceEnc rlpStr
  have len8 := BE_length n 8 (by simpa using h)
  by_cases z : n = 0
  · subst z; simp [BE, le]
  · by_cases s : n < 128
    · rw [BE_small n z (by omega)]; simp [z, s]
    · simp only [z, s, ↓reduceIte]
      have : ¬ ((BE n).length = 1 ∧ (BE n).head? = some ((BE n).headD 0) ∧ (BE n).headD 0 < 128) := by
        intro ⟨h1, _, h3⟩
        by_cases big : 256 ≤ n
        · have := BE_long n big; omega
        · rw [BE_small n z (by omega)] at h3; simp at h3; omega
      rw [if_neg this, if_pos (by omega)]

/-- CREATE: the runtime's preimage is RLP([B20(sender), BE(nonce)]). -/
theorem create_rlp (s n : Nat) (h : n < 2 ^ 64) :
    createPre s n = rlpList (rlpStr (bytesBE 20 s) ++ rlpStr (BE n)) := by
  have l20 := bytesBE_length 20 s
  have a : rlpStr (bytesBE 20 s) = 148 :: bytesBE 20 s := by
    unfold rlpStr; rw [l20]; simp
  have nl : (nonceEnc n).length ≤ 9 := by
    unfold nonceEnc; have := BE_length n 8 (by simpa using h)
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]; omega
  rw [a, ← nonceEnc_eq n h]
  unfold rlpList createPre
  rw [if_pos (by simp [l20]; omega)]
  simp [l20]; omega

/-- The 20 sender bytes encode the sender (an alias, below 2^160). -/
theorem sender_bytes (s : Nat) (h : s < 2 ^ 160) : beVal (bytesBE 20 s) = s := by
  rw [bytesBE_val]; exact Nat.mod_eq_of_lt (by simpa using h)

/-- `create2_address`'s keccak input: 0xff, the sender byte by byte, then
salt and inithash as two 16-byte words each. -/
def create2Pre (s salt ih : Nat) : List Nat :=
  255 :: bytesBE 20 s ++ (bytesBE 16 (salt / 2 ^ 128) ++ bytesBE 16 (salt % 2 ^ 128)) ++
    (bytesBE 16 (ih / 2 ^ 128) ++ bytesBE 16 (ih % 2 ^ 128))

/-- CREATE2 (EIP-1014): 0xff ++ sender(20) ++ salt(32) ++ inithash(32). -/
theorem create2_layout (s salt ih : Nat) :
    create2Pre s salt ih = 255 :: bytesBE 20 s ++ bytesBE 32 salt ++ bytesBE 32 ih := by
  have w : ∀ x, bytesBE 16 (x / 2 ^ 128) ++ bytesBE 16 (x % 2 ^ 128) = bytesBE 32 x := by
    intro x
    rw [bytesBE_mod 16 x (2 ^ 128) ⟨1, by decide⟩, show (2 : Nat) ^ 128 = 256 ^ 16 by decide, ← bytesBE_split]
  simp only [create2Pre, w, List.cons_append, List.append_assoc]

/-! Nonces and the two phases of a creation. -/

/-- The registry stores, per creator, `stored`; the EVM nonce is
stored + base, base = 1 for contracts (EIP-161), 0 for accounts. `register`
uses n = stored + base and writes n + 1 - base; `create_failed` writes
stored + 1. -/
structure Creator where
  stored : Nat
  base : Nat

def evmNonce (c : Creator) : Nat := c.stored + c.base

/-- The constructor phase `__hd_init` (registration, then the Solidity
constructor), as Starknet runs it: on success its writes stay; on failure
Starknet v0.13.4+ rolls them all back (hypothesis: the inner-call revert
semantics of Starknet, observed in blockifier's execute_inner_call). -/
inductive Ctor
  | ok
  | revert (data : List Nat)

/-- The outcome of `create` in rt/create.cairo: the creator's registry state
after, the address returned, and the return data. -/
def runCreate (c : Creator) (sender : Nat) (addr : Nat → Nat → Nat) : Ctor → Creator × Nat × List Nat
  | .ok =>
    let n := c.stored + c.base
    (⟨n + 1 - c.base, c.base⟩, addr sender n, [])
  | .revert d =>
    -- register's nonce write is rolled back with the constructor; create_failed advances it
    (⟨c.stored + 1, c.base⟩, 0, d)

/-- The EVM's CREATE: nonce + 1 either way; the new address (computed from
the nonce before) on success, 0 and the revert data on failure. -/
def evmCreate (nonce sender : Nat) (addr : Nat → Nat → Nat) : Ctor → Nat × Nat × List Nat
  | .ok => (nonce + 1, addr sender nonce, [])
  | .revert d => (nonce + 1, 0, d)

theorem create_nonce (c : Creator) (sender : Nat) (addr : Nat → Nat → Nat) (k : Ctor) :
    let r := runCreate c sender addr k
    (evmNonce r.1, r.2.1, r.2.2) = evmCreate (evmNonce c) sender addr k := by
  cases k <;> simp [runCreate, evmCreate, evmNonce] <;> omega

/-- `defer` records the deployer; `take_deferred(caller)` asserts the slot is
nonzero and equals caller, then clears it. -/
def take (slot caller : Nat) : Option Nat := if slot ≠ 0 ∧ slot = caller then some 0 else none

/-- The constructor runs only when the deployer asks, and at most once. -/
theorem init_once (d caller : Nat) (hd : d ≠ 0) :
    (take d caller).isSome ↔ caller = d := by
  unfold take; constructor
  · intro h; split at h <;> simp_all
  · intro h; subst h; simp [hd]

theorem init_twice (d c1 c2 : Nat) (s : Nat) (h : take d c1 = some s) : take s c2 = none := by
  unfold take at *; split at h
  · cases h; simp
  · cases h

end Hyperdrive.CreateProof
