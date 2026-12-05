/-
Storage (runtime/rt/env.cairo: slot_base, read_slot, write_slot, sload,
sstore, tload, tstore).

Starknet storage holds felts (below P = 2^251 + 17 * 2^192 + 1); an EVM slot
holds 256 bits. Slot s of namespace ns owns the two Starknet addresses
A(ns, s, 0) = H(ns, s) and A(ns, s, 1) = H(ns, s) + 1, where H is Poseidon
(namespace 0 is contract storage, others are transient storage and
hyperdrive's own slots). The runtime encodes a word v in them as:

* v < 2^251 (v.high < 2^123): the felt v at offset 0. Offset 1 is not
  written, and may hold a stale value from an earlier write.
* otherwise: the tag felt 2^251 + v.high at offset 0 and v.low at offset 1.
  The tag lies in [2^251, 2^251 + 2^128), below P and above every
  one-felt value, so the two cases never look alike.

Reading takes offset 0 as a u256 x (a felt is below 2^256): if x.high <
2^123 the word is x itself (one storage read); otherwise it is
u256 { low: offset 1, high: x.low } (two reads). Unwritten storage reads 0,
which is the one-felt encoding of 0, as the EVM.

Hypothesis (named, not proved): A is injective. Distinct (namespace, slot,
offset) triples never share a Starknet address. This is Poseidon collision
resistance, the same assumption Cairo's own storage maps rely on.

Under it, every namespace behaves exactly as the EVM's word-to-word map.
-/

namespace Hyperdrive.StorageProof

def W : Nat := 2 ^ 256
def H : Nat := 2 ^ 128
/-- The tag base, 2^251: offset-0 felts at or above it mark a two-felt word. -/
def T : Nat := 2 ^ 251
/-- The one-felt bound on a u256's high half: v < 2^251 iff v.high < 2^123. -/
def SMALL : Nat := 2 ^ 123
/-- The Stark prime: every stored felt must be below it. -/
def P : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- Runtime `read_slot`: x := S(A ns s 0) as a u256 (high x / H, low x % H);
x if x.high < 2^123, else u256 { low: S(A ns s 1), high: x.low }. -/
def read (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (ns s : Nat) : Nat :=
  if S (A ns s 0) / H < SMALL then S (A ns s 0)
  else S (A ns s 1) + (S (A ns s 0) % H) * H

def upd (S : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else S b

/-- Runtime `write_slot`: if v.high < 2^123, the felt v.high * 2^128 + v.low at
offset 0; else the tag 2^251 + v.high at offset 0, then v.low at offset 1. -/
def write (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (ns s v : Nat) : Nat → Nat :=
  if v / H < SMALL then upd S (A ns s 0) (v / H * H + v % H)
  else upd (upd S (A ns s 0) (T + v / H)) (A ns s 1) (v % H)

/-- The EVM's view: namespace ns is the word map E ns. -/
def Represents (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) (E : Nat → Nat → Nat) : Prop :=
  ∀ ns s, read A S ns s = E ns s

def Injective (A : Nat → Nat → Nat → Nat) : Prop :=
  ∀ ns s p ns' s' p', p < 2 → p' < 2 → A ns s p = A ns' s' p' → ns = ns' ∧ s = s' ∧ p = p'

/-- Fresh storage (all felts zero) is the EVM's fresh storage (all words zero). -/
theorem fresh (A : Nat → Nat → Nat → Nat) : Represents A (fun _ => 0) (fun _ _ => 0) := by
  intro ns s; simp [read, SMALL]

/-- Encoding then decoding one slot gives the word back, for every v < 2^256:
the one-felt case for v < 2^251 and the tagged case above it. -/
theorem decode_encode (A : Nat → Nat → Nat → Nat) (hA : Injective A) (S : Nat → Nat)
    (ns s v : Nat) (hv : v < W) : read A (write A S ns s v) ns s = v := by
  have n01 : A ns s 0 ≠ A ns s 1 := fun h => by
    have := (hA _ _ _ _ _ _ (by decide) (by decide) h).2.2; omega
  have dm := Nat.div_add_mod v H
  unfold read write upd
  unfold W at hv
  unfold H SMALL T at *
  by_cases hs : v / 2 ^ 128 < 2 ^ 123
  · have e1 : v / 2 ^ 128 * 2 ^ 128 + v % 2 ^ 128 = v := by omega
    simp only [hs, ↓reduceIte, e1]
  · have e2 : (2 ^ 251 + v / 2 ^ 128) / 2 ^ 128 = 2 ^ 123 := by omega
    have e3 : (2 ^ 251 + v / 2 ^ 128) % 2 ^ 128 = v / 2 ^ 128 := by omega
    simp only [hs, ↓reduceIte, n01, e2, e3, Nat.lt_irrefl]
    omega

/-- sstore / tstore: after writing v < 2^256 to slot s of namespace ns, the
runtime storage represents the EVM storage with that one word updated. -/
theorem write_eq (A : Nat → Nat → Nat → Nat) (hA : Injective A) (S : Nat → Nat) (E : Nat → Nat → Nat)
    (hS : Represents A S E) (ns s v : Nat) (hv : v < W) :
    Represents A (write A S ns s v) (fun ns' s' => if ns' = ns ∧ s' = s then v else E ns' s') := by
  intro ns' s'
  by_cases e : ns' = ns ∧ s' = s
  · obtain ⟨h1, h2⟩ := e
    subst h1 h2
    simp only [and_self, ↓reduceIte]
    exact decode_encode A hA S ns' s' v hv
  · have d : ∀ p p', p < 2 → p' < 2 → A ns' s' p ≠ A ns s p' := by
      intro p p' hp hp' h
      have := hA _ _ _ _ _ _ hp hp' h
      exact e ⟨this.1, this.2.1⟩
    simp only [e, ↓reduceIte]
    rw [← hS ns' s']
    unfold read write upd
    split <;>
    simp only [d 0 0 (by decide) (by decide), d 0 1 (by decide) (by decide), d 1 0 (by decide) (by decide),
      d 1 1 (by decide) (by decide), ↓reduceIte]

/-- Well-formed storage: every cell is a felt (below P), and a slot whose
offset 0 holds a tag has a u128 at offset 1. -/
def Wf (A : Nat → Nat → Nat → Nat) (S : Nat → Nat) : Prop :=
  (∀ a, S a < P) ∧ ∀ ns s, T ≤ S (A ns s 0) → S (A ns s 1) < H

theorem fresh_wf (A : Nat → Nat → Nat → Nat) : Wf A (fun _ => 0) := by
  constructor
  · intro a; unfold P; simp
  · intro ns s h; unfold T at h; simp at h

/-- Every felt `write_slot` stores is below P (so the felt arithmetic never
wraps), and well-formedness is kept: `read_slot`'s `try_into().unwrap()` of
offset 1 into a u128 never fails, and a read of x.high finds either a
one-felt word (x.high < 2^123) or a tag (x.high = 2^123, x.low = v.high). -/
theorem write_wf (A : Nat → Nat → Nat → Nat) (hA : Injective A) (S : Nat → Nat)
    (hS : Wf A S) (ns s v : Nat) (hv : v < W) : Wf A (write A S ns s v) := by
  obtain ⟨hP, hT⟩ := hS
  have n01 : A ns s 0 ≠ A ns s 1 := fun h => by
    have := (hA _ _ _ _ _ _ (by decide) (by decide) h).2.2; omega
  have dm := Nat.div_add_mod v H
  unfold W at hv
  unfold Wf write upd
  unfold H SMALL T P at *
  by_cases hs : v / 2 ^ 128 < 2 ^ 123
  · simp only [hs, ↓reduceIte]
    constructor
    · intro a
      by_cases ha : a = A ns s 0
      · simp only [ha, ↓reduceIte]; omega
      · simp only [ha, ↓reduceIte]; exact hP a
    · intro ns' s' ht
      by_cases e : ns' = ns ∧ s' = s
      · obtain ⟨h1, h2⟩ := e
        subst h1 h2
        simp only [↓reduceIte] at ht
        omega
      · have d : ∀ p, p < 2 → A ns' s' p ≠ A ns s 0 := by
          intro p hp h
          have := hA _ _ _ _ _ _ hp (by decide) h
          exact e ⟨this.1, this.2.1⟩
        simp only [d 0 (by decide), d 1 (by decide), ↓reduceIte] at ht ⊢
        exact hT ns' s' ht
  · simp only [hs, ↓reduceIte]
    constructor
    · intro a
      by_cases ha1 : a = A ns s 1
      · simp only [ha1, ↓reduceIte]; omega
      · by_cases ha0 : a = A ns s 0
        · simp only [ha0, n01, ↓reduceIte]; omega
        · simp only [ha1, ha0, ↓reduceIte]; exact hP a
    · intro ns' s' ht
      by_cases e : ns' = ns ∧ s' = s
      · obtain ⟨h1, h2⟩ := e
        subst h1 h2
        simp only [↓reduceIte]
        omega
      · have d : ∀ p p', p < 2 → p' < 2 → A ns' s' p ≠ A ns s p' := by
          intro p p' hp hp' h
          have := hA _ _ _ _ _ _ hp hp' h
          exact e ⟨this.1, this.2.1⟩
        simp only [d 0 0 (by decide) (by decide), d 0 1 (by decide) (by decide),
          d 1 0 (by decide) (by decide), d 1 1 (by decide) (by decide), ↓reduceIte] at ht ⊢
        exact hT ns' s' ht

end Hyperdrive.StorageProof
