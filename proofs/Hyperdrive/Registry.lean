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

/-- rt::alias::resolve with registry `resolve_with`: the Starknet address
of alias a (an unregistered alias is taken as the account's own number). -/
def resolveWith (r : Reg) (cl : Nat → Bool) (low : Nat → Nat) (accountsLow starknet : Bool) (a : Nat) : Nat :=
  if r.byAlias (a % LOW) ≠ 0 ∧ ¬ (cl (a % LOW) = true ∧ accountsLow = true) then r.byAlias (a % LOW)
  else if starknet = true ∧ low (a % LOW) ≠ 0 then low (a % LOW)
  else a % LOW

/-- Claims ignored (mode 1): a registered contract resolves back from its
alias, and an account resolves back from its low 160 bits, whether or not
it claimed an Ethereum address, provided its number is not the alias of a
contract (A-ALIAS). -/
theorem resolve_accounts_mode (r : Reg) (h : Consistent r) (cl : Nat → Bool) (low : Nat → Nat) (x : Nat) (hx : x ≠ 0) :
    (r.byAddr x ≠ 0 → cl (r.byAddr x) = false → r.byAddr x < LOW →
      resolveWith r cl low true false (aliasWith r cl true false x) = x) ∧
    ((r.byAddr x = 0 ∨ cl (r.byAddr x) = true) → x < LOW → (r.byAlias x = 0 ∨ cl x = true) →
      resolveWith r cl low true false (aliasWith r cl true false x) = x) := by
  constructor
  · intro rx ncl small
    have back := h x hx rx
    unfold resolveWith aliasWith
    simp [rx, ncl, Nat.mod_eq_of_lt small, back, hx]
  · intro acct small free
    have al : aliasWith r cl true false x = x := by
      unfold aliasWith
      rcases acct with a0 | c
      · simp [a0, Nat.mod_eq_of_lt small]
      · simp [c, Nat.mod_eq_of_lt small]
    rw [al]
    unfold resolveWith
    rcases free with f | c
    · simp [Nat.mod_eq_of_lt small, f]
    · simp [Nat.mod_eq_of_lt small, c]

/-- `contract_aliases = "starknet"` without claims (mode 3): a registered
contract x resolves back from the low 160 bits of its address, if it was
registered under them (built in this mode: `register_with` gives it alias
x % LOW) or, registered under another alias (a CREATE alias, built in
another mode), no one holds x % LOW as alias and the low-bits index has x
(A-LOW160). -/
theorem resolve_starknet_mode (r : Reg) (h : Consistent r) (cl : Nat → Bool) (low : Nat → Nat) (x : Nat) (hx : x ≠ 0)
    (here : (r.byAddr x = x % LOW ∧ x % LOW ≠ 0 ∧ cl (x % LOW) = false) ∨
      (r.byAlias (x % LOW) = 0 ∧ low (x % LOW) = x)) :
    resolveWith r cl low true true (aliasWith r cl true true x) = x := by
  unfold resolveWith aliasWith
  rcases here with ⟨reg, nz, ncl⟩ | ⟨free, lw⟩
  · have rx : r.byAddr x ≠ 0 := by rw [reg]; exact nz
    have back := h x hx rx
    rw [reg] at back
    simp [back, hx, ncl]
  · simp [free, lw, hx]

end Hyperdrive.RegistryProof
