/-
Storage slot hashing (M10b: crates/hd-lower/src/slots.rs and
runtime/rt/ctx.cairo slot_hash).

solc computes each storage slot as a constant (plus constant offsets) or as
keccak256(m) + o: mapping values, dynamic array data, struct members inside
them. The pass makes the contract compute P(m') + o instead, with P =
rt::ctx::slot_hash (2^255 + Poseidon). Its eligibility check guarantees
that no slot hash is observable (it only flows into storage slots, slot
arithmetic and the preimages of other rewritten hashes), so both programs
take the same steps and perform the same storage accesses, except that the
access the original makes to slot d is made at a renamed slot. What remains
to show, and what this file proves, is that renaming slots this way does
not change what storage returns.

A slot is described by `Slot`: a constant c, or the preimage key k (the
abstract identity of a preimage: the EVM hashes its bytes with keccak256,
the rewritten code hashes the same bytes with embedded slot hashes renamed,
see slots.rs) with an offset o. `evmSlot E` and `snSlot P` give the slot
number on each side.

Hypothesis A-SLOT-HASH (named, not proved), for each side's hash H: the
regions [H k, H k + 2^64) of distinct reachable preimages are disjoint from
each other and from the constant slots the contract uses (`Separated`), and
offsets are below 2^64 (solc's layout: array lengths are capped at 2^64,
indices are bounds-checked). On the EVM side this is the assumption
Solidity's storage layout itself rests on. On the Poseidon side it is
Poseidon collision resistance, and constants below 2^255 are separated for
free because slot_hash's results lie above 2^255 (`poseidon_small_consts`).

Theorem (`slot_hashing_preserves_storage`): under A-SLOT-HASH on both
sides, any sequence of sloads and sstores reads the same values in both
programs, and afterwards every reached slot holds the same word on both
sides, at its renamed place.
-/

namespace Hyperdrive.SlotsProof

/-- One storage access: read the slot described by d, or write v to it. -/
inductive Op (D : Type) where
  | rd (d : D)
  | wr (d : D) (v : Nat)

def Op.desc {D : Type} : Op D → D
  | .rd d => d
  | .wr d _ => d

def upd (S : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else S b

/-- Run accesses on the word map S with slot numbers from f: the values
read, in order, and the final map. -/
def run {D : Type} (f : D → Nat) : (Nat → Nat) → List (Op D) → List Nat × (Nat → Nat)
  | S, [] => ([], S)
  | S, .rd d :: as => (S (f d) :: (run f S as).1, (run f S as).2)
  | S, .wr d v :: as => run f (upd S (f d) v) as

def InjOn {D : Type} (f : D → Nat) (ds : List D) : Prop :=
  ∀ a b, a ∈ ds → b ∈ ds → f a = f b → a = b

/-- Renaming slots through two maps that are injective on the described
slots preserves every read and the final contents. -/
theorem run_rename {D : Type} (f g : D → Nat) (ds : List D) (hf : InjOn f ds) (hg : InjOn g ds) :
    ∀ (as : List (Op D)) (S T : Nat → Nat), (∀ o ∈ as, o.desc ∈ ds) →
    (∀ d ∈ ds, S (f d) = T (g d)) →
    (run f S as).1 = (run g T as).1 ∧ ∀ d ∈ ds, (run f S as).2 (f d) = (run g T as).2 (g d) := by
  intro as
  induction as with
  | nil => intro S T _ h; exact ⟨rfl, h⟩
  | cons o as ih =>
    intro S T hin h
    have hin' : ∀ o ∈ as, o.desc ∈ ds := fun o ho => hin o (List.mem_cons_of_mem _ ho)
    have hd : o.desc ∈ ds := hin o (by simp)
    cases o with
    | rd d =>
      have ⟨h1, h2⟩ := ih S T hin' h
      simp only [run]
      exact ⟨by rw [h d hd, h1], h2⟩
    | wr d v =>
      simp only [run]
      apply ih _ _ hin'
      intro e he
      simp only [upd]
      by_cases hed : e = d
      · subst hed; simp
      · have h1 : f e ≠ f d := fun x => hed (hf _ _ he hd x)
        have h2 : g e ≠ g d := fun x => hed (hg _ _ he hd x)
        simp [h1, h2, h e he]

/-- The offset bound of A-SLOT-HASH. -/
def R : Nat := 2 ^ 64

/-- A storage slot as solc's code describes it. -/
inductive Slot where
  | const (c : Nat)
  | hashed (k o : Nat)
  deriving DecidableEq

/-- The slot number, given the hash of each preimage key. -/
def slotOf (H : Nat → Nat) : Slot → Nat
  | .const c => c
  | .hashed k o => H k + o

/-- The original contract: keccak256 slots. -/
def evmSlot (E : Nat → Nat) : Slot → Nat := slotOf E
/-- The rewritten contract: rt::ctx::slot_hash slots. -/
def snSlot (P : Nat → Nat) : Slot → Nat := slotOf P

/-- d uses a reachable preimage key from ks or a constant from cs, and an
offset below 2^64. -/
def Fits (ks cs : List Nat) : Slot → Prop
  | .const c => c ∈ cs
  | .hashed k o => k ∈ ks ∧ o < R

/-- A-SLOT-HASH for hash H: the 2^64-slot regions of distinct reachable
preimages are disjoint, and no constant slot lies in one. -/
def Separated (H : Nat → Nat) (ks cs : List Nat) : Prop :=
  (∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → H k + R ≤ H k' ∨ H k' + R ≤ H k) ∧
  (∀ k ∈ ks, ∀ c ∈ cs, c < H k ∨ H k + R ≤ c)

/-- Under A-SLOT-HASH, distinct slot descriptions get distinct numbers. -/
theorem slotOf_inj (H : Nat → Nat) (ks cs : List Nat) (hs : Separated H ks cs) (ds : List Slot)
    (hds : ∀ d ∈ ds, Fits ks cs d) : InjOn (slotOf H) ds := by
  intro a b ha hb hab
  have fa := hds a ha
  have fb := hds b hb
  cases a with
  | const c =>
    cases b with
    | const c' => simp only [slotOf] at hab; rw [hab]
    | hashed k o =>
      simp only [slotOf] at hab
      simp only [Fits] at fa fb
      have := hs.2 k fb.1 c fa
      unfold R at *; omega
  | hashed k o =>
    cases b with
    | const c =>
      simp only [slotOf] at hab
      simp only [Fits] at fa fb
      have := hs.2 k fa.1 c fb
      unfold R at *; omega
    | hashed k' o' =>
      simp only [slotOf] at hab
      simp only [Fits] at fa fb
      by_cases hk : k = k'
      · subst hk
        have : o = o' := by omega
        rw [this]
      · have := hs.1 k fa.1 k' fb.1 hk
        unfold R at *; omega

/-- On the Poseidon side, constants below 2^255 (every slot solc's layout
assigns, and every keccak-derived constant below 2^255) are separated from
the hashed regions for free: slot_hash's results lie in [2^255, 2^255 + 2^252). -/
theorem poseidon_small_consts (P : Nat → Nat) (ks cs : List Nat) (hP : ∀ k ∈ ks, 2 ^ 255 ≤ P k)
    (hc : ∀ c ∈ cs, c < 2 ^ 255) : ∀ k ∈ ks, ∀ c ∈ cs, c < P k ∨ P k + R ≤ c := by
  intro k hk c hcs
  have := hP k hk
  have := hc c hcs
  exact Or.inl (by omega)

/-- The slot hashing pass preserves storage: started from empty storage
(all words zero, on both chains), the original accesses (keccak256 slots)
and the rewritten ones (Poseidon slots) read the same values, and every
reached slot ends with the same word at its renamed place. -/
theorem slot_hashing_preserves_storage (E P : Nat → Nat) (ks cs : List Nat)
    (hE : Separated E ks cs) (hP : Separated P ks cs)
    (ds : List Slot) (hds : ∀ d ∈ ds, Fits ks cs d)
    (as : List (Op Slot)) (hin : ∀ o ∈ as, o.desc ∈ ds) :
    (run (evmSlot E) (fun _ => 0) as).1 = (run (snSlot P) (fun _ => 0) as).1 ∧
    ∀ d ∈ ds, (run (evmSlot E) (fun _ => 0) as).2 (evmSlot E d) = (run (snSlot P) (fun _ => 0) as).2 (snSlot P d) :=
  run_rename (evmSlot E) (snSlot P) ds (slotOf_inj E ks cs hE ds hds) (slotOf_inj P ks cs hP ds hds)
    as _ _ hin (fun _ _ => rfl)

end Hyperdrive.SlotsProof
