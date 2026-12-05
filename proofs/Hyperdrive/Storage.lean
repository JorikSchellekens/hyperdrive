/-
Storage (runtime/rt/env.cairo: slot_address, read_slot, write_slot, sload,
sstore, tload, tstore).

Starknet storage holds felts; an EVM slot holds 256 bits. The runtime keeps
slot s of namespace ns as two felts: the low 128 bits at address
A(ns, s, 0) = H(ns, s) and the high 128 bits at A(ns, s, 1) = H(ns, s) + 1,
where H is Poseidon (namespace 0 is contract storage, others are transient
storage and hyperdrive's own slots).

Hypothesis (named, not proved): A is injective. Distinct (namespace, slot,
half) triples never share a Starknet address. This is Poseidon collision
resistance, the same assumption Cairo's own storage maps rely on.

Under it, every namespace behaves exactly as the EVM's word-to-word map.
-/

namespace Hyperdrive.StorageProof

def W : Nat := 2 ^ 256
def H : Nat := 2 ^ 128

/-- Runtime `read_slot`: u256 { low: S(A ns s 0), high: S(A ns s 1) }. -/
def read (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (ns s : Nat) : Nat :=
  S (A ns s 0) + S (A ns s 1) * H

def upd (S : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else S b

/-- Runtime `write_slot`: low half, then high half. -/
def write (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (ns s v : Nat) : Nat → Nat :=
  upd (upd S (A ns s 0) (v % H)) (A ns s 1) (v / H)

/-- The EVM's view: namespace ns is the word map E ns. -/
def Represents (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (E : Nat → Nat → Nat) : Prop :=
  ∀ ns s, read A S ns s = E ns s

def Injective (A : Nat → Nat → Nat → Nat) : Prop :=
  ∀ ns s p ns' s' p', p < 2 → p' < 2 → A ns s p = A ns' s' p' → ns = ns' ∧ s = s' ∧ p = p'

/-- Fresh storage (all felts zero) is the EVM's fresh storage (all words zero). -/
theorem fresh (A : Nat → Nat → Nat → Nat) : Represents A (fun _ => 0) (fun _ _ => 0) := by
  intro ns s; simp [read]

/-- sstore / tstore: after writing v < 2^256 to slot s of namespace ns, the
runtime storage represents the EVM storage with that one word updated. -/
theorem write_eq (A : Nat → Nat → Nat → Nat) (hA : Injective A) (S : Nat → Nat) (E : Nat → Nat → Nat)
    (hS : Represents A S E) (ns s v : Nat) (hv : v < W) :
    Represents A (write A S ns s v) (fun ns' s' => if ns' = ns ∧ s' = s then v else E ns' s') := by
  intro ns' s'
  unfold read write upd
  by_cases e : ns' = ns ∧ s' = s
  · obtain ⟨h1, h2⟩ := e
    subst h1 h2
    have n01 : A ns' s' 0 ≠ A ns' s' 1 := fun h => by have := (hA _ _ _ _ _ _ (by decide) (by decide) h).2.2; omega
    simp only [n01, ↓reduceIte, and_self]
    have := Nat.div_add_mod v H
    unfold W at hv
    grind
  · have d : ∀ p p', p < 2 → p' < 2 → A ns' s' p ≠ A ns s p' := by
      intro p p' hp hp' h
      have := hA _ _ _ _ _ _ hp hp' h
      exact e ⟨this.1, this.2.1⟩
    simp only [d 0 0 (by decide) (by decide), d 0 1 (by decide) (by decide), d 1 0 (by decide) (by decide),
      d 1 1 (by decide) (by decide), e, ↓reduceIte]
    exact hS ns' s'

/-- sload / tload read the word: the low half is below 2^128 and the high half
is below 2^128 after any sequence of writes, so `try_into().unwrap()` on each
half never fails. -/
theorem halves_fit (A : Nat → Nat → Nat → Nat) (S : Nat → Nat)
    (hS : ∀ a, S a < H) (ns s v : Nat) (hv : v < W) : ∀ a, write A S ns s v a < H := by
  intro a
  unfold write upd
  split
  · unfold W H at *; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hv)
  · split
    · exact Nat.mod_lt _ (by unfold H; decide)
    · exact hS a

end Hyperdrive.StorageProof
