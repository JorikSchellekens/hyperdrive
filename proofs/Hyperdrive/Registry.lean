/-
The alias registry (runtime/registry.cairo: register, claim, link, pin;
runtime/rt/alias.cairo: alias_of, resolve).

The registry keeps two maps: `by_alias` (EVM address to Starknet address,
0 = none) and `by_address` (Starknet address to EVM address, 0 = none).
Every write to them is guarded: `register` and `claim` require that the
caller has no alias yet and that the alias is free; `link` requires a free
alias and only sets `by_address` for an address without one.

Invariant `Consistent`: every registered Starknet address x (x ≠ 0) is
what its alias resolves to: by_alias (by_address x) = x. The registry starts
consistent and every entry point keeps it. Consequences:
- `resolve (alias_of x) = x`: msg.sender, address(this) and returned
  aliases point back at the contract or account they name;
- two registered addresses never share an alias (this is the registered
  half of assumption A-ALIAS, now a theorem).
What stays a hypothesis: an unregistered account's alias is its own low
160 bits, which must not equal a registered alias (`resolve_unregistered`).
-/

namespace Hyperdrive.RegistryProof

structure Reg where
  byAlias : Nat → Nat
  byAddr : Nat → Nat

def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

def Consistent (r : Reg) : Prop := ∀ x, x ≠ 0 → r.byAddr x ≠ 0 → r.byAlias (r.byAddr x) = x

/-- The constructor: both maps empty. -/
theorem fresh : Consistent ⟨fun _ => 0, fun _ => 0⟩ := by
  intro x _ h; exact absurd rfl h

/-- `register(deployer)` by contract `me`, and `claim(eth, sig)` by account
`me` (after the signature check): both assert `by_address(me) == 0` and
`by_alias(a) == 0`, then write `by_alias(a) := me`, `by_address(me) := a`.
The alias a is the CREATE address, a pinned CREATE2 or link address, or the
claimed key's address: the guards alone keep the registry consistent. -/
def register (r : Reg) (me a : Nat) : Reg := ⟨upd r.byAlias a me, upd r.byAddr me a⟩

theorem register_ok (r : Reg) (h : Consistent r) (me a : Nat) (hme : me ≠ 0)
    (g1 : r.byAddr me = 0) (g2 : r.byAlias a = 0) : Consistent (register r me a) := by
  intro x hx hr
  simp only [register, upd] at hr ⊢
  by_cases e : x = me
  · subst e; simp
  · simp only [e, ↓reduceIte] at hr ⊢
    have : r.byAddr x ≠ a := fun ha => by have := h x hx hr; rw [ha, g2] at this; exact hx this.symm
    simp only [this, ↓reduceIte]
    exact h x hx hr

/-- `link(alias, target)` (admin): asserts `by_alias(alias) == 0`, writes
`by_alias(alias) := target`, and `by_address(target) := alias` only if
target had no alias. -/
def link (r : Reg) (a t : Nat) : Reg :=
  ⟨upd r.byAlias a t, if r.byAddr t = 0 then upd r.byAddr t a else r.byAddr⟩

theorem link_ok (r : Reg) (h : Consistent r) (a t : Nat) (g : r.byAlias a = 0) :
    Consistent (link r a t) := by
  intro x hx hr
  have keep : ∀ y, y ≠ 0 → r.byAddr y ≠ 0 → r.byAddr y ≠ a := fun y hy hy' ha => by
    have := h y hy hy'; rw [ha, g] at this; exact hy this.symm
  by_cases t0 : r.byAddr t = 0
  · simp only [link, t0, ↓reduceIte, upd] at hr ⊢
    by_cases e : x = t
    · subst e; simp
    · simp only [e, ↓reduceIte] at hr ⊢
      simp only [keep x hx hr, ↓reduceIte]; exact h x hx hr
  · simp only [link, t0, ↓reduceIte, upd] at hr ⊢
    simp only [keep x hx hr, ↓reduceIte]; exact h x hx hr

/-- `pin`, `pin_create2`, `declare`, `set_library`, `set_value_token`,
`set_adapter`, `fund_create`, `create_failed` and the nonce writes of
`register` touch neither map. A failed `register` (its constructor reverted)
is rolled back by Starknet: the registry is unchanged. -/
theorem other_ok (r : Reg) (h : Consistent r) : Consistent r := h

/-- Two registered addresses never share an alias. -/
theorem alias_injective (r : Reg) (h : Consistent r) (x y : Nat) (hx : x ≠ 0) (hy : y ≠ 0)
    (rx : r.byAddr x ≠ 0) (e : r.byAddr x = r.byAddr y) : x = y := by
  have a := h x hx rx
  have b := h y hy (e ▸ rx)
  rw [e] at a; rw [a] at b; exact b

def LOW : Nat := 2 ^ 160

/-- rt::alias::alias_of: the registered alias, else the low 160 bits. -/
def aliasOf (r : Reg) (x : Nat) : Nat := if r.byAddr x ≠ 0 then r.byAddr x else x % LOW

/-- rt::alias::resolve: the registered address, else the alias itself (an
account's own number). -/
def resolve (r : Reg) (a : Nat) : Nat := if r.byAlias (a % LOW) ≠ 0 then r.byAlias (a % LOW) else a % LOW

/-- A registered contract or claimed account: resolving its alias gives it
back. Aliases are below 2^160 (`free_alias` asserts it; CREATE and CREATE2
addresses are masked to 160 bits). -/
theorem resolve_registered (r : Reg) (h : Consistent r) (x : Nat) (hx : x ≠ 0) (rx : r.byAddr x ≠ 0)
    (small : r.byAddr x < LOW) : resolve r (aliasOf r x) = x := by
  unfold resolve aliasOf
  simp only [rx, ne_eq, not_false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt small, h x hx rx, hx]

/-- An unregistered account below 2^160 resolves to itself, provided no
registered alias equals its number (the remaining half of A-ALIAS). -/
theorem resolve_unregistered (r : Reg) (x : Nat) (rx : r.byAddr x = 0) (small : x < LOW)
    (free : r.byAlias x = 0) : resolve r (aliasOf r x) = x := by
  unfold resolve aliasOf
  simp [rx, Nat.mod_eq_of_lt small, free]

/-! ## Address modes (hyperdrive.toml `[addresses]`)

A contract built with claims ignored (`ethereum_accounts = false`, mode bit
ACCOUNTS_LOW160) asks the registry for `contract_alias_of`, which hides
claimed aliases, and resolves with `resolve_with`, which treats a claimed
alias as unregistered. A contract built with `contract_aliases =
"starknet"` (bit STARKNET_ALIASES) sees every address as its low 160 bits
and resolves an alias no one registered through `by_low`, the index from
the low 160 bits of registered contracts to their address.

`cl a` says alias a was claimed by an account (registry `claimed`). -/

/-- `register_with(deployer, mode)` by contract `me`: the alias `a` is the
pinned alias, `me % LOW` (STARKNET_ALIASES) or the CREATE address; in
every mode the guards are those of `register`, and `by_low(me % LOW) := me`
if that entry is free (`record_low`, also done by `link`). -/
def recordLow (low : Nat → Nat) (x : Nat) : Nat → Nat :=
  if low (x % LOW) = 0 then upd low (x % LOW) x else low

/-- The low-bits index only points at addresses with those low bits. -/
def LowOk (low : Nat → Nat) : Prop := ∀ l, low l ≠ 0 → low l % LOW = l

theorem register_with_ok (r : Reg) (h : Consistent r) (low : Nat → Nat) (hl : LowOk low)
    (me a : Nat) (hme : me ≠ 0) (g1 : r.byAddr me = 0) (g2 : r.byAlias a = 0) :
    Consistent (register r me a) ∧ LowOk (recordLow low me) := by
  refine ⟨register_ok r h me a hme g1 g2, ?_⟩
  intro l hn
  unfold recordLow at hn ⊢
  by_cases f : low (me % LOW) = 0
  · simp only [f, ↓reduceIte, upd] at hn ⊢
    by_cases e : l = me % LOW
    · simp [e]
    · simp only [e, ↓reduceIte] at hn ⊢; exact hl l hn
  · simp only [f, ↓reduceIte] at hn ⊢; exact hl l hn

/-- rt::alias::alias_in: the alias of Starknet address x for a contract
with mode bits `accountsLow` and `starknet`. -/
def aliasWith (r : Reg) (cl : Nat → Bool) (accountsLow starknet : Bool) (x : Nat) : Nat :=
  if starknet = true ∧ accountsLow = true then x % LOW
  else if r.byAddr x ≠ 0 ∧ ¬ (accountsLow = true ∧ cl (r.byAddr x) = true) then r.byAddr x
  else x % LOW

/-! ## Registered accounts (registry `register_account`)

`ac l` is the account that registered low bits l (registry `accounts`, 0 =
none): an account records `accounts[x % LOW] := x` for itself, so contracts
that see it at its low 160 bits can resolve it back, at any size. -/

/-- The accounts index only points at accounts with those low bits. -/
def AcOk (ac : Nat → Nat) : Prop := ∀ l, ac l ≠ 0 → ac l % LOW = l

/-- Registered accounts' low bits are nobody else's: not a registered
alias, and not in the low-bits index of contracts. -/
def AcFree (r : Reg) (low : Nat → Nat) (ac : Nat → Nat) : Prop := ∀ l, ac l ≠ 0 → r.byAlias l = 0 ∧ low l = 0

/-- `register_account()` by account x: `accounts[x % LOW] := x`. -/
def registerAccount (ac : Nat → Nat) (x : Nat) : Nat → Nat := upd ac (x % LOW) x

/-- `register_account` keeps the index sound and disjoint, given its
guards: nonzero low bits, not a registered alias, not a contract's low
bits, and not another account's. It touches neither alias map, so
`Consistent` is untouched. -/
theorem register_account_ok (r : Reg) (low ac : Nat → Nat) (x : Nat) (hl : AcOk ac) (hf : AcFree r low ac)
    (hx : x % LOW ≠ 0) (g1 : r.byAlias (x % LOW) = 0) (g2 : low (x % LOW) = 0)
    (g3 : ac (x % LOW) = 0 ∨ ac (x % LOW) = x) :
    AcOk (registerAccount ac x) ∧ AcFree r low (registerAccount ac x) := by
  constructor
  · intro l hn
    unfold registerAccount upd at hn ⊢
    by_cases e : l = x % LOW
    · simp [e]
    · simp only [e, ↓reduceIte] at hn ⊢; exact hl l hn
  · intro l hn
    unfold registerAccount upd at hn
    by_cases e : l = x % LOW
    · subst e; exact ⟨g1, g2⟩
    · simp only [e, ↓reduceIte] at hn; exact hf l hn

/-- A contract's registration (`register_with`) keeps the accounts' low
bits free, given its guards: the alias and the contract's own low bits are
no account's. -/
theorem register_with_acfree (r : Reg) (low ac : Nat → Nat) (me a : Nat) (hf : AcFree r low ac)
    (g1 : ac a = 0) (g2 : ac (me % LOW) = 0) : AcFree (register r me a) (recordLow low me) ac := by
  intro l hn
  have la : l ≠ a := fun e => hn (e ▸ g1)
  have lm : l ≠ me % LOW := fun e => hn (e ▸ g2)
  obtain ⟨f1, f2⟩ := hf l hn
  refine ⟨by simp [register, upd, la, f1], ?_⟩
  unfold recordLow
  split
  · simp [upd, lm, f2]
  · exact f2

/-- `claim` (alias a, no low-bits record) keeps them free: `free_alias`
refuses an account's bits. -/
theorem claim_acfree (r : Reg) (low ac : Nat → Nat) (me a : Nat) (hf : AcFree r low ac) (g : ac a = 0) :
    AcFree (register r me a) low ac := by
  intro l hn
  have la : l ≠ a := fun e => hn (e ▸ g)
  obtain ⟨f1, f2⟩ := hf l hn
  exact ⟨by simp [register, upd, la, f1], f2⟩

/-- `link(a, t)` keeps them free: the alias and the target's low bits are
no account's. -/
theorem link_acfree (r : Reg) (low ac : Nat → Nat) (a t : Nat) (hf : AcFree r low ac)
    (g1 : ac a = 0) (g2 : ac (t % LOW) = 0) : AcFree (link r a t) (recordLow low t) ac := by
  intro l hn
  have la : l ≠ a := fun e => hn (e ▸ g1)
  have lt : l ≠ t % LOW := fun e => hn (e ▸ g2)
  obtain ⟨f1, f2⟩ := hf l hn
  refine ⟨by simp [link, upd, la, f1], ?_⟩
  unfold recordLow
  split
  · simp [upd, lt, f2]
  · exact f2

/-- rt::alias::resolve with registry `resolve_with`: the Starknet address
of alias a (a registered account by its low bits; otherwise an unregistered
alias is taken as the account's own number). -/
def resolveWith (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (accountsLow starknet : Bool) (a : Nat) : Nat :=
  if r.byAlias (a % LOW) ≠ 0 ∧ ¬ (cl (a % LOW) = true ∧ accountsLow = true) then r.byAlias (a % LOW)
  else if starknet = true ∧ low (a % LOW) ≠ 0 then low (a % LOW)
  else if ac (a % LOW) ≠ 0 then ac (a % LOW)
  else a % LOW

/-- Claims ignored (mode 1): a registered contract resolves back from its
alias, and an account resolves back from its low 160 bits, whether or not
it claimed an Ethereum address, provided its number is not the alias of a
contract (A-ALIAS) and no other account registered it. -/
theorem resolve_accounts_mode (r : Reg) (h : Consistent r) (cl : Nat → Bool) (low ac : Nat → Nat) (x : Nat) (hx : x ≠ 0) :
    (r.byAddr x ≠ 0 → cl (r.byAddr x) = false → r.byAddr x < LOW →
      resolveWith r cl low ac true false (aliasWith r cl true false x) = x) ∧
    ((r.byAddr x = 0 ∨ cl (r.byAddr x) = true) → x < LOW → (r.byAlias x = 0 ∨ cl x = true) →
      (ac x = 0 ∨ ac x = x) →
      resolveWith r cl low ac true false (aliasWith r cl true false x) = x) := by
  constructor
  · intro rx ncl small
    have back := h x hx rx
    unfold resolveWith aliasWith
    simp [rx, ncl, Nat.mod_eq_of_lt small, back, hx]
  · intro acct small free nac
    have al : aliasWith r cl true false x = x := by
      unfold aliasWith
      rcases acct with a0 | c
      · simp [a0, Nat.mod_eq_of_lt small]
      · simp [c, Nat.mod_eq_of_lt small]
    rw [al]
    unfold resolveWith
    have n1 : ¬ (r.byAlias (x % LOW) ≠ 0 ∧ ¬ (cl (x % LOW) = true ∧ true = true)) := by
      rw [Nat.mod_eq_of_lt small]
      rintro ⟨a, b⟩
      rcases free with f | c
      · exact a f
      · exact b ⟨c, rfl⟩
    rw [if_neg n1, if_neg (by simp), Nat.mod_eq_of_lt small]
    rcases nac with n | n <;> simp [n]

/-- `contract_aliases = "starknet"` without claims (mode 3): a registered
contract x resolves back from the low 160 bits of its address, if it was
registered under them (built in this mode: `register_with` gives it alias
x % LOW) or, registered under another alias (a CREATE alias, built in
another mode), no one holds x % LOW as alias and the low-bits index has x
(A-LOW160). -/
theorem resolve_starknet_mode (r : Reg) (h : Consistent r) (cl : Nat → Bool) (low ac : Nat → Nat) (x : Nat) (hx : x ≠ 0)
    (here : (r.byAddr x = x % LOW ∧ x % LOW ≠ 0 ∧ cl (x % LOW) = false) ∨
      (r.byAlias (x % LOW) = 0 ∧ low (x % LOW) = x)) :
    resolveWith r cl low ac true true (aliasWith r cl true true x) = x := by
  unfold resolveWith aliasWith
  rcases here with ⟨reg, nz, ncl⟩ | ⟨free, lw⟩
  · have rx : r.byAddr x ≠ 0 := by rw [reg]; exact nz
    have back := h x hx rx
    rw [reg] at back
    simp [back, hx, ncl]
  · simp [free, lw, hx]

/-! ## The transaction's account (native tokens)

An account is seen at the low 160 bits of its Starknet address, and an
account above 2^160 cannot be recovered from them by the registry unless
it registered them (`register_account`). The runtime recovers one more
account without any registry write: the account that sent the transaction
(`tx_info.account_contract_address`). When the registry resolves an alias
to nothing and the alias equals the low 160 bits of the transaction's
account, rt::alias::resolve_adapter returns that account. This is how a
Solidity contract's `token.transferFrom(msg.sender, ...)` or
`token.transfer(msg.sender, ...)` reaches the user's Starknet account on a
native token behind an adapter. -/

/-- rt::alias::resolve with the transaction's account `tx` (resolve_adapter):
resolveWith, except that an alias that falls through to its own number and
equals tx's low 160 bits is tx. -/
def resolveTx (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (accountsLow starknet : Bool) (tx a : Nat) : Nat :=
  if r.byAlias (a % LOW) ≠ 0 ∧ ¬ (cl (a % LOW) = true ∧ accountsLow = true) then r.byAlias (a % LOW)
  else if starknet = true ∧ low (a % LOW) ≠ 0 then low (a % LOW)
  else if ac (a % LOW) ≠ 0 then ac (a % LOW)
  else if tx ≠ 0 ∧ a % LOW = tx % LOW then tx
  else a % LOW

/-- The rule changes nothing for any other alias, nor for a transaction's
account below 2^160 (the local runner's accounts): every resolve-back
theorem above holds for resolveTx, and the differential tests against revm
see the same addresses. -/
theorem resolveTx_eq (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (acc st : Bool) (tx a : Nat)
    (h : a % LOW ≠ tx % LOW ∨ tx < LOW) :
    resolveTx r cl low ac acc st tx a = resolveWith r cl low ac acc st a := by
  unfold resolveTx resolveWith
  by_cases e : a % LOW = tx % LOW
  · rcases h with h | h
    · exact absurd e h
    · have : a % LOW = tx := by rw [e, Nat.mod_eq_of_lt h]
      simp [this]
  · simp [e]

/-- The transaction's account resolves back from the alias the contract
sees for it, at any size, in every mode: provided the contract sees it at
its low 160 bits (it registered nothing, or claims are ignored), no one
registered those bits as an alias (A-ALIAS for this account), in
`contract_aliases = "starknet"` mode no registered contract has those low
bits (A-LOW160), and no other account registered them. -/
theorem resolve_tx_account (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (acc st : Bool) (x : Nat) (hx : x ≠ 0)
    (seen : aliasWith r cl acc st x = x % LOW)
    (free : r.byAlias (x % LOW) = 0 ∨ (cl (x % LOW) = true ∧ acc = true))
    (nolow : st = false ∨ low (x % LOW) = 0) (nac : ac (x % LOW) = 0 ∨ ac (x % LOW) = x) :
    resolveTx r cl low ac acc st x (aliasWith r cl acc st x) = x := by
  rw [seen]
  unfold resolveTx
  have mm : x % LOW % LOW = x % LOW := Nat.mod_mod _ _
  rw [mm]
  have n1 : ¬ (r.byAlias (x % LOW) ≠ 0 ∧ ¬ (cl (x % LOW) = true ∧ acc = true)) := by
    rintro ⟨a, b⟩
    rcases free with f | f
    · exact a f
    · exact b f
  have n2 : ¬ (st = true ∧ low (x % LOW) ≠ 0) := by
    rintro ⟨a, b⟩
    rcases nolow with f | f
    · rw [f] at a; exact Bool.false_ne_true a
    · exact b f
  rw [if_neg n1, if_neg n2]
  rcases nac with n | n
  · rw [if_neg (by simp [n]), if_pos ⟨hx, rfl⟩]
  · rw [n]; simp [hx]

/-- An account that registered nothing is seen at its low 160 bits in
every mode. -/
theorem aliasWith_unregistered (r : Reg) (cl : Nat → Bool) (acc st : Bool) (x : Nat) (rx : r.byAddr x = 0) :
    aliasWith r cl acc st x = x % LOW := by
  unfold aliasWith; simp [rx]

/-- The default mode (claims ignored, CREATE aliases): the transaction's
account, whatever its size and whether or not it claimed an Ethereum
address, resolves back from `msg.sender`, given A-ALIAS for its low bits. -/
theorem resolve_tx_default (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (x : Nat) (hx : x ≠ 0)
    (acct : r.byAddr x = 0 ∨ cl (r.byAddr x) = true)
    (free : r.byAlias (x % LOW) = 0 ∨ cl (x % LOW) = true) (nac : ac (x % LOW) = 0 ∨ ac (x % LOW) = x) :
    resolveTx r cl low ac true false x (aliasWith r cl true false x) = x := by
  apply resolve_tx_account _ _ _ _ _ _ _ hx
  · unfold aliasWith; rcases acct with a | a <;> simp [a]
  · rcases free with f | f
    · exact Or.inl f
    · exact Or.inr ⟨f, rfl⟩
  · exact Or.inl rfl
  · exact nac

/-- A registered account (`register_account`) resolves back from the alias
the contract sees for it (its low 160 bits), at any size, in every mode
and for every transaction: no assumption about its bits is needed, since
the registry keeps them free (`AcFree`, from the guards). -/
theorem resolve_registered_account (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (hf : AcFree r low ac)
    (acc st : Bool) (tx x : Nat) (hx : x ≠ 0) (reg : ac (x % LOW) = x) (seen : aliasWith r cl acc st x = x % LOW) :
    resolveWith r cl low ac acc st (aliasWith r cl acc st x) = x ∧
      resolveTx r cl low ac acc st tx (aliasWith r cl acc st x) = x := by
  rw [seen]
  have nz : ac (x % LOW) ≠ 0 := by rw [reg]; exact hx
  obtain ⟨f1, f2⟩ := hf _ nz
  unfold resolveWith resolveTx
  simp [f1, f2, reg, hx]

/-! ## Adapter arguments (rt::adapter::arg_address)

An address argument of a native contract call (a token's `transfer(to)`,
`transferFrom(from, to)`, `approve(spender)`) must name the Starknet
address the calling contract means, or the call must fail: a token sent to
the alias's own number would be lost (no account lives there). The
adapter's lookup is fixed, whatever the calling contract's address mode,
so one adapter class serves every contract: the registry's `resolve_with`
in mode 2 (claimed Ethereum addresses resolve to their account; the
low-bits index and registered accounts are consulted), then the
transaction's account, then the alias's own number if a contract is
deployed there (`dep`: class hash nonzero, as for the local runner's
accounts), and otherwise none: the adapter reverts (functions that change
state) or reads the number as is (views, whose answer then concerns an
address with no account). -/
def adapterAddr (r : Reg) (low ac : Nat → Nat) (dep : Nat → Bool) (tx a : Nat) : Option Nat :=
  if r.byAlias (a % LOW) ≠ 0 then some (r.byAlias (a % LOW))
  else if low (a % LOW) ≠ 0 then some (low (a % LOW))
  else if ac (a % LOW) ≠ 0 then some (ac (a % LOW))
  else if tx ≠ 0 ∧ a % LOW = tx % LOW then some tx
  else if a % LOW ≠ 0 ∧ dep (a % LOW) = true then some (a % LOW)
  else none

/-- Fail closed: whatever the adapter passes on is the address registered
under the alias, a registered contract with those low 160 bits, an account
that registered those low 160 bits, the transaction's account with those
low 160 bits, or a deployed contract at exactly that number. Never an
address that merely shares nothing with the alias. -/
theorem adapter_sound (r : Reg) (low ac : Nat → Nat) (hl : LowOk low) (ha : AcOk ac) (dep : Nat → Bool) (tx a y : Nat)
    (h : adapterAddr r low ac dep tx a = some y) :
    r.byAlias (a % LOW) = y ∨ (low (a % LOW) = y ∧ y % LOW = a % LOW) ∨ (ac (a % LOW) = y ∧ y % LOW = a % LOW) ∨
      (y = tx ∧ y % LOW = a % LOW) ∨ (dep y = true ∧ y = a % LOW) := by
  unfold adapterAddr at h
  by_cases b : r.byAlias (a % LOW) ≠ 0
  · simp only [b, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl h
  · simp only [b, ↓reduceIte] at h
    by_cases l : low (a % LOW) ≠ 0
    · simp only [l, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
      refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [← h]; exact hl _ l
    · simp only [l, ↓reduceIte] at h
      by_cases c : ac (a % LOW) ≠ 0
      · simp only [c, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
        refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
        rw [← h]; exact ha _ c
      · simp only [c, ↓reduceIte] at h
        by_cases t : tx ≠ 0 ∧ a % LOW = tx % LOW
        · rw [if_pos t, Option.some.injEq] at h
          subst h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t.2.symm⟩)))
        · rw [if_neg t] at h
          by_cases d : a % LOW ≠ 0 ∧ dep (a % LOW) = true
          · rw [if_pos d, Option.some.injEq] at h
            subst h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d.2, rfl⟩)))
          · rw [if_neg d] at h; exact absurd h (by simp)

/-- The transaction's account reaches the native contract from its alias,
at any size, if no one registered its low 160 bits (A-ALIAS) and no
registered contract has them (A-LOW160), and no other account registered
them. -/
theorem adapter_tx (r : Reg) (low ac : Nat → Nat) (dep : Nat → Bool) (x : Nat) (hx : x ≠ 0)
    (free : r.byAlias (x % LOW) = 0) (nolow : low (x % LOW) = 0) (nac : ac (x % LOW) = 0 ∨ ac (x % LOW) = x) :
    adapterAddr r low ac dep x (x % LOW) = some x := by
  unfold adapterAddr
  rcases nac with n | n <;> simp [free, nolow, hx, n]

/-- A registered contract (or claimed account, or native link target)
reaches the native contract from its alias. -/
theorem adapter_registered (r : Reg) (h : Consistent r) (low ac : Nat → Nat) (dep : Nat → Bool) (tx x : Nat)
    (hx : x ≠ 0) (rx : r.byAddr x ≠ 0) (small : r.byAddr x < LOW) :
    adapterAddr r low ac dep tx (r.byAddr x) = some x := by
  unfold adapterAddr
  simp [Nat.mod_eq_of_lt small, h x hx rx, hx]

/-- A registered account reaches the native contract from its low 160
bits, at any size, whoever sends the transaction. -/
theorem adapter_registered_account (r : Reg) (low ac : Nat → Nat) (hf : AcFree r low ac) (dep : Nat → Bool)
    (tx x : Nat) (hx : x ≠ 0) (reg : ac (x % LOW) = x) :
    adapterAddr r low ac dep tx (x % LOW) = some x := by
  have nz : ac (x % LOW) ≠ 0 := by rw [reg]; exact hx
  obtain ⟨f1, f2⟩ := hf _ nz
  unfold adapterAddr
  simp [f1, f2, reg, hx]

/-! ## Value recipients (rt::alias::can_pay)

A call with value (or a selfdestruct) to an alias that resolves to no
contract pays the address `resolveTx` gives, but only if that address is
known to belong to the alias: the registry's answer (a claimed or
registered account) or the transaction's account (both differ from the
alias's own number unless the account is below 2^160), or the alias's own
number when a contract (an account) is deployed there (`dep`). Otherwise
the payment fails and nothing moves: an account above 2^160 is seen at its
low 160 bits, and value sent to that number would be lost. -/
def payeeOf (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (dep : Nat → Bool) (acc st : Bool) (tx a : Nat) :
    Option Nat :=
  if resolveTx r cl low ac acc st tx a ≠ a % LOW ∨ (a % LOW ≠ 0 ∧ dep (a % LOW) = true) then
    some (resolveTx r cl low ac acc st tx a)
  else none

/-- Value is paid only to the alias's registered address, a registered
contract with its low 160 bits, an account that registered its low 160
bits, the transaction's account with its low 160 bits, or a deployed
contract at exactly its number. Never to an address nothing ties to the
alias. -/
theorem payee_sound (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (hl : LowOk low) (ha : AcOk ac) (dep : Nat → Bool)
    (acc st : Bool) (tx a y : Nat) (h : payeeOf r cl low ac dep acc st tx a = some y) :
    r.byAlias (a % LOW) = y ∨ (low (a % LOW) = y ∧ y % LOW = a % LOW) ∨ (ac (a % LOW) = y ∧ y % LOW = a % LOW) ∨
      (y = tx ∧ y % LOW = a % LOW) ∨ (dep y = true ∧ y = a % LOW) := by
  unfold payeeOf at h
  by_cases c : resolveTx r cl low ac acc st tx a ≠ a % LOW ∨ (a % LOW ≠ 0 ∧ dep (a % LOW) = true)
  · rw [if_pos c, Option.some.injEq] at h
    subst h
    unfold resolveTx at c ⊢
    by_cases b : r.byAlias (a % LOW) ≠ 0 ∧ ¬ (cl (a % LOW) = true ∧ acc = true)
    · rw [if_pos b]; exact Or.inl rfl
    · rw [if_neg b] at c ⊢
      by_cases l : st = true ∧ low (a % LOW) ≠ 0
      · rw [if_pos l]; exact Or.inr (Or.inl ⟨rfl, hl _ l.2⟩)
      · rw [if_neg l] at c ⊢
        by_cases k : ac (a % LOW) ≠ 0
        · rw [if_pos k]; exact Or.inr (Or.inr (Or.inl ⟨rfl, ha _ k⟩))
        · rw [if_neg k] at c ⊢
          by_cases t : tx ≠ 0 ∧ a % LOW = tx % LOW
          · rw [if_pos t]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t.2.symm⟩)))
          · rw [if_neg t] at c ⊢
            rcases c with c | c
            · exact absurd rfl c
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c.2, rfl⟩)))
  · rw [if_neg c] at h; exact absurd h (by simp)

/-- A payee the resolution found is paid when it is not the alias's own
number, or when something is deployed at that number. -/
theorem payee_of_resolved (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (dep : Nat → Bool) (acc st : Bool)
    (tx a x : Nat) (hx : x ≠ 0) (e : resolveTx r cl low ac acc st tx a = x) (am : a % LOW = x % LOW)
    (hd : x < LOW → dep x = true) : payeeOf r cl low ac dep acc st tx a = some x := by
  unfold payeeOf
  rw [e, am]
  by_cases big : x < LOW
  · have m : x % LOW = x := Nat.mod_eq_of_lt big
    rw [if_pos (Or.inr ⟨by rw [m]; exact hx, by rw [m]; exact hd big⟩)]
  · have m : x % LOW ≠ x := by
      intro m; exact big (m ▸ Nat.mod_lt _ (by unfold LOW; exact Nat.two_pow_pos 160))
    rw [if_pos (Or.inl (Ne.symm m))]

/-- The transaction's account is paid from the alias the contract sees for
it, at any size (under resolve_tx_account's hypotheses: A-ALIAS for its low
bits, A-LOW160 in `contract_aliases = "starknet"` mode); an account below
2^160 is a deployed contract at its own number. -/
theorem payee_tx (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (dep : Nat → Bool) (acc st : Bool) (x : Nat)
    (hx : x ≠ 0) (seen : aliasWith r cl acc st x = x % LOW)
    (free : r.byAlias (x % LOW) = 0 ∨ (cl (x % LOW) = true ∧ acc = true))
    (nolow : st = false ∨ low (x % LOW) = 0) (nac : ac (x % LOW) = 0 ∨ ac (x % LOW) = x)
    (hd : x < LOW → dep x = true) :
    payeeOf r cl low ac dep acc st x (aliasWith r cl acc st x) = some x :=
  payee_of_resolved r cl low ac dep acc st x _ x hx (resolve_tx_account r cl low ac acc st x hx seen free nolow nac)
    (by rw [seen, Nat.mod_mod]) hd

/-- A registered account is paid from its low 160 bits, at any size and
whoever sends the transaction: the fix for a seller or receiver who is not
the transaction's sender. -/
theorem payee_registered_account (r : Reg) (cl : Nat → Bool) (low ac : Nat → Nat) (hf : AcFree r low ac)
    (dep : Nat → Bool) (acc st : Bool) (tx x : Nat) (hx : x ≠ 0) (reg : ac (x % LOW) = x)
    (seen : aliasWith r cl acc st x = x % LOW) (hd : x < LOW → dep x = true) :
    payeeOf r cl low ac dep acc st tx (aliasWith r cl acc st x) = some x :=
  payee_of_resolved r cl low ac dep acc st tx _ x hx (resolve_registered_account r cl low ac hf acc st tx x hx reg seen).2
    (by rw [seen, Nat.mod_mod]) hd

end Hyperdrive.RegistryProof
