import Hyperdrive.AbiDecode

/-!
# Typed ABI, part 4: the static fast path and the packed descriptors

A typed entry point whose parameters and results are all static (`__hd_fast`)
does not call the codec: the Rust generator (typed.rs `fast_ops`,
`fast_desc`, `function`) packs one 4-bit op per leaf value into a u128 and a
head (selector, calldata length, Serde felt count), and
`rt::abi::fast_calldata` / `fast_decode` encode and decode in the contract.
Dynamic signatures go to HdAbi with LEB128-packed descriptors (typed.rs
`tuple_desc`, rt::abi `unpack`).

Proved here:
- `fast_calldata_eq`: for every static argument tuple, `fast_calldata`
  with the generator's head and ops gives the same calldata as the codec,
  `wire (selector ++ Spec.enc args)`. Its per-word step is `put_u256` on a
  buffer holding 4 trailing bytes, so AbiBuf's proofs apply.
- `fast_decode_eq`: on return data solc encoded, `fast_decode` gives the
  result's Serde felts, as `decode` does (`typed_result_eq`).
- `unpack_pack`: HdAbi's `unpack` recovers exactly the descriptor values
  `tuple_desc` packed (LEB128, 31 bytes per felt, byte i at bits 8i).

The address argument word is `A a`, the contract's own `alias_of` (in the
codec, `alias_of_mode` with the descriptor's mode; EnvProof.alias_of_mode_eq
shows the two agree).
-/

namespace Hyperdrive.AbiProof

open Hyperdrive.CreateProof (bytesBE bytesBE_length beVal bytesBE_val bytesBE_split bytesBE_mod)

/-! ## The generator (typed.rs), transcribed -/

namespace Gen

mutual
/-- `Ty::fast_ops`: the ops of a static type, or none. -/
def fastOps : Ty → Option (List Nat)
  | .uint n => some [if n > 16 then 2 else 1]
  | .int n => some [if n > 16 then 2 else 3]
  | .fbytes n => if n = 32 then some [2] else none
  | .bool => some [1]
  | .addr _ => some [5]
  | .farr k t =>
    if k = 0 ∨ k > 255 then none else
    match fastOps t with
    | some os => some ([7, k % 16, k / 16] ++ (List.replicate k os).flatten)
    | none => none
  | .tup ts => fastOpss ts
  | .bytes => none
  | .arr _ => none
def fastOpss : List Ty → Option (List Nat)
  | [] => some []
  | t :: ts => match fastOps t, fastOpss ts with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The loop of `fast_desc` counting words (non-7 ops) and Serde felts. -/
def count : List Nat → Nat × Nat
  | [] => (0, 0)
  | 7 :: _ :: _ :: rest => let c := count rest; (c.1, c.2 + 1)
  | op :: rest => let c := count rest; (c.1 + 1, c.2 + (if op = 2 then 2 else 1))

/-- `ops.iter().rev().fold(0, |acc, o| (acc << 4) | o)` -/
def packOps (ops : List Nat) : Nat := ops.reverse.foldl (fun acc o => acc * 16 + o) 0

/-- `fast_desc`: packed ops and (words, felts), if the ops fit in a u128. -/
def fastDesc (ts : List Ty) : Option (Nat × Nat × Nat) :=
  match fastOpss ts with
  | some ops => if ops.length > 32 then none else some (packOps ops, (count ops).1, (count ops).2)
  | none => none

/-- The head `function` passes `__hd_fast`. -/
def head (sel words felts : Nat) : Nat := sel + (4 + 32 * words) * 2 ^ 32 + felts * 2 ^ 64

end Gen

/-! ## The runtime (rt::abi `fast_calldata`, `fast_decode`), transcribed -/

namespace Rt

/-- `to_u128(f, ref ok)` -/
def toU128 (f : Nat) : Nat × Bool := if f < 2 ^ 128 then (f, true) else (0, false)

/-- `pop0(ref s)` -/
def pop0 (s : List Nat) : Nat × List Nat :=
  match s with
  | [] => (0, [])
  | x :: s => (x, s)

/-- The loop of `fast_calldata`: d the remaining ops, s the felts, carry the
last 4 bytes written, out the chunks so far. `A` is `alias_of`. -/
def floop (A : Nat → Nat) (d : Nat) (s : List Nat) (carry : Nat) (ok : Bool) (out : List Nat) :
    List Nat × Nat × Bool :=
  if h : d = 0 then (out, carry, ok) else
  let rest := d / 16
  let op := d % 16
  let (f, s) := pop0 s
  if op = 7 then
    let k := rest % 256
    floop A (rest / 256) s carry (ok && f == k) out
  else
    let (high, low, s, ok) :=
      if op = 5 then (A f / 2 ^ 128, A f % 2 ^ 128, s, ok)
      else if op = 3 then
        let x := toU128 ((f + 2 ^ 127) % P)
        ((if x.1 < 2 ^ 127 then 2 ^ 128 - 1 else 0), x.1 ^^^ 2 ^ 127, s, ok && x.2)
      else
        let l := toU128 f
        if op = 2 then
          let (g, s) := pop0 s
          let hh := toU128 g
          (hh.1, l.1, s, ok && l.2 && hh.2)
        else (0, l.1, s, ok && l.2)
    let h := high / 2 ^ 32
    let hr := high % 2 ^ 32
    let l := low / 2 ^ 32
    let lr := low % 2 ^ 32
    floop A rest s lr ok (out ++ [carry * 2 ^ 96 + h, hr * 2 ^ 96 + l])
termination_by d
decreasing_by all_goals omega

/-- `fast_calldata(head, ins, args)` -/
def fast_calldata (A : Nat → Nat) (head ins : Nat) (args : List Nat) : Option (List Nat) :=
  let sel := head % 2 ^ 32
  let rest := head / 2 ^ 32
  let len := rest % 2 ^ 32
  let n := rest / 2 ^ 32
  if args.length ≠ n then none else
  let r := floop A ins args sel true []
  if r.2.2 then some ([len] ++ r.1 ++ [r.2.1 * 2 ^ 96]) else none

/-- The loop of `fast_decode` over the return data's chunks `cs`. Felt
arithmetic is mod P. -/
def dfloop (d : Nat) (cs : List Nat) (o : List Nat) : List Nat :=
  if h : d = 0 then o else
  let rest := d / 16
  let op := d % 16
  if op = 7 then dfloop (rest / 256) cs (o ++ [rest % 256]) else
  let (high, cs) := pop0 cs
  let (low, cs) := pop0 cs
  let v := if op = 5 then (low + high % 2 ^ 32 * 2 ^ 128) % P
    else if op = 3 then (if high ≠ 0 then (low + P - 2 ^ 128) % P else low)
    else low
  dfloop rest cs (o ++ [v] ++ (if op = 2 then [high] else []))
termination_by d
decreasing_by all_goals omega

/-- `fast_decode(r, outs)` on return data with chunks `cs`. -/
def fast_decode (cs : List Nat) (outs : Nat) : List Nat := dfloop outs cs []

end Rt


/-! ## Bits -/

theorem tb_add (z i : Nat) (hz : z < 2 ^ 127) :
    (2 ^ 127 + z).testBit i = ((z.testBit i) ^^ decide (127 = i)) := by
  rcases Nat.lt_trichotomy i 127 with lt | eq | gt
  · rw [Nat.testBit_two_pow_add_gt lt]; simp [show (127 : Nat) ≠ i by omega]
  · subst eq; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz]; simp
  · have a : z.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))
    have b : (2 ^ 127 + z).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 2 ^ 127 + z < 2 ^ 128 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [a, b]; simp [show (127 : Nat) ≠ i by omega]

/-- `x ^ TOP_BIT` flips bit 127 of a u128. -/
theorem xor_top (y : Nat) (h : y < 2 ^ 128) :
    y ^^^ 2 ^ 127 = if y < 2 ^ 127 then y + 2 ^ 127 else y - 2 ^ 127 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  split
  · rename_i lt
    rw [Nat.add_comm, tb_add y i lt]
  · rename_i ge
    have e : y = 2 ^ 127 + (y - 2 ^ 127) := by omega
    conv => lhs; rw [e]
    rw [tb_add _ i (by omega)]
    cases (y - 2 ^ 127).testBit i <;> cases decide (127 = i) <;> rfl

/-! ## One word of the fast path is `put_u256` -/

/-- The fast path's two chunks and new carry are `put_u256` on a buffer whose
last 4 bytes (the carry) are not yet in a chunk. -/
theorem fstep (cs : List Nat) (carry high low : Nat) (hl : low < 2 ^ 128) :
    Rt.put_u256 ⟨cs, carry, 4⟩ (high * 2 ^ 128 + low) =
      ⟨cs ++ [carry * 2 ^ 96 + high / 2 ^ 32, (high % 2 ^ 32) * 2 ^ 96 + low / 2 ^ 32], low % 2 ^ 32, 4⟩ := by
  have p32 : MemoryProof.Rt.pow2_128 32 = 2 ^ 32 := MemoryProof.pow2_128_eq _ (by decide)
  have p96 : MemoryProof.Rt.pow2_128 96 = 2 ^ 96 := MemoryProof.pow2_128_eq _ (by decide)
  have e1 : (high * 2 ^ 128 + low) / 2 ^ 128 = high := by omega
  have e2 : (high * 2 ^ 128 + low) % 2 ^ 128 = low := by omega
  simp [Rt.put_u256, Rt.put, e1, e2, p32, p96]

/-! ## Items: the leaves of a static value -/

inductive Item where
  | len (k : Nat)
  | word (op : Nat) (fs : List Nat) (w : Nat)

def Item.ops : Item → List Nat
  | .len k => [7, k % 16, k / 16]
  | .word op _ _ => [op]

def Item.felts : Item → List Nat
  | .len k => [k]
  | .word _ fs _ => fs

def Item.bytes : Item → List Nat
  | .len _ => []
  | .word _ _ w => Hyperdrive.AbiProof.word w

def Item.isWord : Item → Nat
  | .len _ => 0
  | .word _ _ _ => 1

/-- A well-formed item: its op reads exactly its felts and gives its word. -/
def Item.Ok (A : Nat → Nat) : Item → Prop
  | .len k => 1 ≤ k ∧ k ≤ 255
  | .word op fs w =>
    (op = 1 ∧ fs = [w] ∧ w < 2 ^ 128) ∨
    (op = 2 ∧ fs = [w % 2 ^ 128, w / 2 ^ 128] ∧ w < 2 ^ 256) ∨
    (op = 3 ∧ ∃ x : Int, -(2 ^ 127) ≤ x ∧ x < 2 ^ 127 ∧ fs = [feltI x] ∧ w = (x % 2 ^ 256).toNat) ∨
    (op = 5 ∧ ∃ a, fs = [a] ∧ w = A a ∧ A a < 2 ^ 256)

/-- Σ o_i 16^i -/
def pk : List Nat → Nat
  | [] => 0
  | o :: os => o + 16 * pk os

theorem packOps_fold (l : List Nat) (a : Nat) :
    l.reverse.foldl (fun acc o => acc * 16 + o) a = a * 16 ^ l.length + pk l := by
  induction l generalizing a with
  | nil => simp [pk]
  | cons o os ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.length_cons, pk, Nat.pow_succ]
    grind

theorem packOps_eq (l : List Nat) : Gen.packOps l = pk l := by
  unfold Gen.packOps; rw [packOps_fold]; simp

def opsI (its : List Item) : List Nat := its.flatMap Item.ops
def feltsI (its : List Item) : List Nat := its.flatMap Item.felts
def bytesI (its : List Item) : List Nat := its.flatMap Item.bytes
def wordsI (its : List Item) : Nat := (its.map Item.isWord).sum

def ItemsOk (A : Nat → Nat) (its : List Item) : Prop := ∀ it ∈ its, it.Ok A

/-! ## The calldata loop -/

theorem floop_items (A : Nat → Nat) : ∀ (its : List Item), ItemsOk A its →
    ∀ (s : List Nat) (cs : List Nat) (carry : Nat), carry < 2 ^ 32 → (∀ c ∈ cs, c < 2 ^ 128) →
    ∃ cs' carry', Rt.floop A (pk (opsI its)) (feltsI its ++ s) carry true cs = (cs', carry', true) ∧
      Inv ⟨cs', carry', 4⟩ ∧
      (Buf.bytes ⟨cs', carry', 4⟩) = Buf.bytes ⟨cs, carry, 4⟩ ++ bytesI its := by
  intro its
  induction its with
  | nil =>
    intro _ s cs carry hc hcs
    refine ⟨cs, carry, ?_, ⟨hcs, by show 4 < 16; omega, by simpa using hc⟩, by simp [bytesI]⟩
    rw [Rt.floop]; simp [pk, opsI]
  | cons it its ih =>
    intro hok s cs carry hc hcs
    have hit := hok it (by simp)
    have hrest : ItemsOk A its := fun x hx => hok x (by simp [hx])
    cases it with
    | len k =>
      simp only [Item.Ok] at hit
      have d : pk (opsI (.len k :: its)) = 7 + 16 * ((k % 16 + 16 * (k / 16)) + 256 * pk (opsI its)) := by
        simp [opsI, pk, Item.ops]; omega
      have step : Rt.floop A (pk (opsI (.len k :: its))) (feltsI (.len k :: its) ++ s) carry true cs =
          Rt.floop A (pk (opsI its)) (feltsI its ++ s) carry true cs := by
        rw [d, Rt.floop, dif_neg (by omega)]
        simp only [feltsI, List.flatMap_cons, Item.felts, List.cons_append, List.nil_append, Rt.pop0]
        have a : (7 + 16 * (k % 16 + 16 * (k / 16) + 256 * pk (opsI its))) % 16 = 7 := by omega
        have b : (7 + 16 * (k % 16 + 16 * (k / 16) + 256 * pk (opsI its))) / 16 % 256 = k := by omega
        have c : (7 + 16 * (k % 16 + 16 * (k / 16) + 256 * pk (opsI its))) / 16 / 256 = pk (opsI its) := by omega
        simp only [a, b, c, ↓reduceIte, beq_self_eq_true, Bool.and_self]
      obtain ⟨cs', carry', e, i, bb⟩ := ih hrest s cs carry hc hcs
      exact ⟨cs', carry', by rw [step, e], i, by rw [bb]; simp [bytesI, Item.bytes]⟩
    | word op fs w =>
      -- the step's high and low halves
      have key : ∃ high low, high < 2 ^ 128 ∧ low < 2 ^ 128 ∧ high * 2 ^ 128 + low = w ∧
          Rt.floop A (pk (opsI (.word op fs w :: its))) (feltsI (.word op fs w :: its) ++ s) carry true cs =
          Rt.floop A (pk (opsI its)) (feltsI its ++ s) (low % 2 ^ 32) true
            (cs ++ [carry * 2 ^ 96 + high / 2 ^ 32, high % 2 ^ 32 * 2 ^ 96 + low / 2 ^ 32]) := by
        simp only [opsI, feltsI, List.flatMap_cons, Item.ops, Item.felts, List.singleton_append, pk] at *
        simp only [Item.Ok] at hit
        rcases hit with ⟨o, f, hw⟩ | ⟨o, f, hw⟩ | ⟨o, x, lo, hi, f, hw⟩ | ⟨o, a, f, hw, ha⟩
        · subst o f
          refine ⟨0, w, by decide, hw, by omega, ?_⟩
          rw [Rt.floop, dif_neg (by omega)]
          simp [Rt.pop0, Rt.toU128, hw, show (1 + 16 * pk (List.flatMap Item.ops its)) % 16 = 1 by omega,
            show (1 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega]
        · subst o f
          refine ⟨w / 2 ^ 128, w % 2 ^ 128, by omega, by omega, by omega, ?_⟩
          rw [Rt.floop, dif_neg (by omega)]
          simp [Rt.pop0, Rt.toU128, show w % 2 ^ 128 < 2 ^ 128 by omega, show w / 2 ^ 128 < 2 ^ 128 by omega,
            show (2 + 16 * pk (List.flatMap Item.ops its)) % 16 = 2 by omega,
            show (2 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega]
        · subst o f hw
          have fx : (feltI x + 2 ^ 127) % P = (x + 2 ^ 127).toNat := by unfold feltI P; split <;> omega
          have xt := xor_top (x + 2 ^ 127).toNat (by omega)
          refine ⟨if (x + 2 ^ 127).toNat < 2 ^ 127 then 2 ^ 128 - 1 else 0, (x + 2 ^ 127).toNat ^^^ 2 ^ 127,
            by split <;> omega, by rw [xt]; split <;> omega, by rw [xt]; split <;> omega, ?_⟩
          have tu : Rt.toU128 (x + 2 ^ 127).toNat = ((x + 2 ^ 127).toNat, true) := by
            unfold Rt.toU128; rw [if_pos (by omega)]
          rw [Rt.floop, dif_neg (by omega)]
          simp only [Rt.pop0, List.cons_append, List.nil_append, fx, tu]
          simp [
            show (3 + 16 * pk (List.flatMap Item.ops its)) % 16 = 3 by omega,
            show (3 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega]
        · subst o f hw
          refine ⟨A a / 2 ^ 128, A a % 2 ^ 128, by omega, by omega, by omega, ?_⟩
          rw [Rt.floop, dif_neg (by omega)]
          simp [Rt.pop0, show (5 + 16 * pk (List.flatMap Item.ops its)) % 16 = 5 by omega,
            show (5 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega]
      obtain ⟨high, low, hh, hl, hw, step⟩ := key
      have binv : Inv ⟨cs, carry, 4⟩ := ⟨hcs, by show 4 < 16; omega, by simpa using hc⟩
      obtain ⟨i1, e1⟩ := put_u256_spec ⟨cs, carry, 4⟩ binv w (by omega)
      rw [← hw, fstep cs carry high low hl] at i1 e1
      obtain ⟨cs', carry', e, i, bb⟩ := ih hrest s _ (low % 2 ^ 32) (by omega) i1.1
      refine ⟨cs', carry', by rw [step, e], i, ?_⟩
      rw [bb, e1, ← hw]
      simp [bytesI, Item.bytes, List.append_assoc, word]


/-! ## Static values as items -/

mutual
/-- The leaves of a value, in the order the generator's ops visit them. -/
def items (A : Nat → Nat) : TV → List Item
  | .uint n x => [if n > 16 then .word 2 [x % 2 ^ 128, x / 2 ^ 128] x else .word 1 [x] x]
  | .int n x => [if n > 16 then .word 2 [(x % 2 ^ 256).toNat % 2 ^ 128, (x % 2 ^ 256).toNat / 2 ^ 128] (x % 2 ^ 256).toNat
      else .word 3 [feltI x] (x % 2 ^ 256).toNat]
  | .bool b => [.word 1 [if b then 1 else 0] (if b then 1 else 0)]
  | .addr _ a => [.word 5 [a] (A a)]
  | .fbytes _ x => [.word 2 [x % 2 ^ 128, x / 2 ^ 128] x]
  | .bytes _ => []
  | .arr _ _ => []
  | .farr k _ vs => .len k :: itemss A vs
  | .tup vs => itemss A vs
def itemss (A : Nat → Nat) : List TV → List Item
  | [] => []
  | v :: vs => items A v ++ itemss A vs
end

mutual
/-- A type the generator gives ops to is static. -/
theorem fast_static : ∀ (t : Ty) (os : List Nat), Gen.fastOps t = some os → isDyn t = false
  | .uint _, _, _ => rfl
  | .int _, _, _ => rfl
  | .bool, _, _ => rfl
  | .addr _, _, _ => rfl
  | .fbytes _, _, _ => rfl
  | .bytes, _, h => by simp [Gen.fastOps] at h
  | .arr _, _, h => by simp [Gen.fastOps] at h
  | .farr k t, os, h => by
    unfold Gen.fastOps at h
    split at h
    · simp at h
    · split at h
      · rename_i os' e; simp only [isDyn]; exact fast_static t os' e
      · simp at h
  | .tup ts, os, h => by simp only [Gen.fastOps] at h; simp only [isDyn]; exact fast_statics ts os h
theorem fast_statics : ∀ (ts : List Ty) (os : List Nat), Gen.fastOpss ts = some os → anyDyn ts = false
  | [], _, _ => rfl
  | t :: ts, os, h => by
    unfold Gen.fastOpss at h
    split at h
    · rename_i a b e1 e2
      simp only [anyDyn, fast_static t a e1, fast_statics ts b e2, Bool.or_self]
    · simp at h
end

theorem heads_static (al : Nat → Nat → Nat) (hl off : Nat) : ∀ vs : List TV, anyDyn (TV.tys vs) = false →
    Spec.heads al hl off vs = vs.flatMap (Spec.enc al)
  | [], _ => rfl
  | v :: vs, h => by
    simp only [TV.tys, anyDyn, Bool.or_eq_false_iff] at h
    simp only [Spec.heads, h.1, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
    rw [heads_static al hl off vs h.2]

theorem fastOpss_rep (t : Ty) (os : List Nat) (h : Gen.fastOps t = some os) :
    ∀ k, Gen.fastOpss (List.replicate k t) = some (List.replicate k os).flatten
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, Gen.fastOpss, h, fastOpss_rep t os h k, List.flatten_cons]

theorem itemsOk_append (A : Nat → Nat) (a b : List Item) (ha : ItemsOk A a) (hb : ItemsOk A b) :
    ItemsOk A (a ++ b) := by
  intro it hi; rcases List.mem_append.mp hi with h | h; exact ha it h; exact hb it h

theorem P_lt : P < 2 ^ 256 := by unfold P; omega

mutual
/-- For a value whose type gets fast ops, the items give exactly the
generator's ops, the Serde felts and the ABI encoding. -/
theorem items_ok (A : Nat → Nat) (hA : ∀ a, a < P → A a < 2 ^ 256) : ∀ v : TV, WF v → ∀ os,
    Gen.fastOps v.ty = some os →
    opsI (items A v) = os ∧ feltsI (items A v) = ser v ∧
      bytesI (items A v) = Spec.enc (fun _ a => A a) v ∧ ItemsOk A (items A v)
  | .uint n x, hw, os, h => by
    simp only [WF] at hw
    simp only [TV.ty, Gen.fastOps, Option.some.injEq] at h
    subst h
    by_cases big : n > 16
    · have : x < 2 ^ 256 := Nat.lt_of_lt_of_le hw.2.2
        (by rw [show (2 : Nat) ^ 256 = 256 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) hw.2.1)
      refine ⟨by simp [items, opsI, Item.ops, big], by simp [items, feltsI, Item.felts, ser, big],
        by simp [items, bytesI, Item.bytes, Spec.enc, big], ?_⟩
      intro it hi; simp [items, big] at hi; subst hi; unfold Item.Ok; right; left; exact ⟨rfl, rfl, this⟩
    · have : x < 2 ^ 128 := Nat.lt_of_lt_of_le hw.2.2
        (by rw [show (2 : Nat) ^ 128 = 256 ^ 16 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨by simp [items, opsI, Item.ops, big], by simp [items, feltsI, Item.felts, ser, big],
        by simp [items, bytesI, Item.bytes, Spec.enc, big], ?_⟩
      intro it hi; simp [items, big] at hi; subst hi; unfold Item.Ok; left; exact ⟨rfl, rfl, this⟩
  | .int n x, hw, os, h => by
    simp only [WF] at hw
    simp only [TV.ty, Gen.fastOps, Option.some.injEq] at h
    subst h
    by_cases big : n > 16
    · refine ⟨by simp [items, opsI, Item.ops, big], by simp [items, feltsI, Item.felts, ser, big],
        by simp [items, bytesI, Item.bytes, Spec.enc, big], ?_⟩
      intro it hi; simp [items, big] at hi; subst hi; unfold Item.Ok; right; left
      exact ⟨rfl, rfl, by omega⟩
    · have q : 2 ^ (8 * n - 1) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
      have q' : ((2 ^ (8 * n - 1) : Nat) : Int) ≤ ((2 ^ 127 : Nat) : Int) := Int.ofNat_le.mpr q
      rw [Int.natCast_pow 2 127] at q'
      refine ⟨by simp [items, opsI, Item.ops, big], by simp [items, feltsI, Item.felts, ser, big],
        by simp [items, bytesI, Item.bytes, Spec.enc, big], ?_⟩
      intro it hi; simp [items, big] at hi; subst hi; unfold Item.Ok; right; right; left
      exact ⟨rfl, x, by omega, by omega, rfl, rfl⟩
  | .bool b, _, os, h => by
    simp only [TV.ty, Gen.fastOps, Option.some.injEq] at h
    subst h
    refine ⟨by simp [items, opsI, Item.ops], by simp [items, feltsI, Item.felts, ser],
      by simp [items, bytesI, Item.bytes, Spec.enc], ?_⟩
    intro it hi; simp [items] at hi; subst hi; unfold Item.Ok; left
    exact ⟨rfl, rfl, by split <;> decide⟩
  | .addr m a, hw, os, h => by
    simp only [WF] at hw
    simp only [TV.ty, Gen.fastOps, Option.some.injEq] at h
    subst h
    refine ⟨by simp [items, opsI, Item.ops], by simp [items, feltsI, Item.felts, ser],
      by simp [items, bytesI, Item.bytes, Spec.enc], ?_⟩
    intro it hi; simp [items] at hi; subst hi; unfold Item.Ok; right; right; right
    exact ⟨rfl, a, rfl, rfl, hA a hw⟩
  | .fbytes n x, hw, os, h => by
    simp only [WF] at hw
    simp only [TV.ty, Gen.fastOps] at h
    split at h
    · rename_i n32
      subst n32
      simp only [Option.some.injEq] at h
      subst h
      have : x < 2 ^ 256 := by have := hw.2.2; simpa using this
      refine ⟨by simp [items, opsI, Item.ops], by simp [items, feltsI, Item.felts, ser],
        by simp [items, bytesI, Item.bytes, Spec.enc], ?_⟩
      intro it hi; simp [items] at hi; subst hi; unfold Item.Ok; right; left; exact ⟨rfl, rfl, this⟩
    · simp at h
  | .bytes _, _, _, h => by simp [TV.ty, Gen.fastOps] at h
  | .arr _ _, _, _, h => by simp [TV.ty, Gen.fastOps] at h
  | .farr k t vs, hw, os, h => by
    simp only [WF] at hw
    obtain ⟨ws, ht, hk, _⟩ := hw
    simp only [TV.ty] at h
    unfold Gen.fastOps at h
    split at h
    · simp at h
    · rename_i kk
      split at h
      · rename_i os' e
        simp only [Option.some.injEq] at h
        subst h
        have hs : Gen.fastOpss (TV.tys vs) = some (List.replicate k os').flatten := by
          rw [tys_const vs t ht, hk]; exact fastOpss_rep t os' e k
        obtain ⟨a, b, c, d⟩ := itemss_ok A hA vs ws _ hs
        have sd := fast_statics _ _ hs
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [items, opsI, List.flatMap_cons, Item.ops] at a ⊢; rw [a]
        · simp only [items, feltsI, List.flatMap_cons, Item.felts] at b ⊢; rw [b]; simp [ser]
        · simp only [items, bytesI, List.flatMap_cons, Item.bytes] at c ⊢
          rw [c, Spec.enc, heads_static _ _ _ vs sd, tails_nil _ vs sd]; simp
        · intro it hi
          simp only [items, List.mem_cons] at hi
          rcases hi with hi | hi
          · subst hi; unfold Item.Ok; omega
          · exact d it hi
      · simp at h
  | .tup vs, hw, os, h => by
    simp only [WF] at hw
    simp only [TV.ty, Gen.fastOps] at h
    obtain ⟨a, b, c, d⟩ := itemss_ok A hA vs hw _ h
    have sd := fast_statics _ _ h
    refine ⟨by simpa [items] using a, by simpa [items, ser] using b, ?_, by simpa [items] using d⟩
    simp only [items, c, Spec.enc, heads_static _ _ _ vs sd, tails_nil _ vs sd, List.append_nil]
theorem itemss_ok (A : Nat → Nat) (hA : ∀ a, a < P → A a < 2 ^ 256) : ∀ vs : List TV, WFs vs → ∀ os,
    Gen.fastOpss (TV.tys vs) = some os →
    opsI (itemss A vs) = os ∧ feltsI (itemss A vs) = sers vs ∧
      bytesI (itemss A vs) = vs.flatMap (Spec.enc (fun _ a => A a)) ∧ ItemsOk A (itemss A vs)
  | [], _, os, h => by
    simp only [TV.tys, Gen.fastOpss, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, fun _ h => by simp [itemss] at h⟩
  | v :: vs, hw, os, h => by
    simp only [WFs] at hw
    simp only [TV.tys] at h
    unfold Gen.fastOpss at h
    split at h
    · rename_i a b e1 e2
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨a1, b1, c1, d1⟩ := items_ok A hA v hw.1 a e1
      obtain ⟨a2, b2, c2, d2⟩ := itemss_ok A hA vs hw.2 b e2
      refine ⟨?_, ?_, ?_, itemsOk_append A _ _ d1 d2⟩
      · simp only [itemss, opsI, List.flatMap_append] at a1 a2 ⊢; rw [a1, a2]
      · simp only [itemss, feltsI, List.flatMap_append] at b1 b2 ⊢; rw [b1, b2]; rfl
      · simp only [itemss, bytesI, List.flatMap_append] at c1 c2 ⊢; rw [c1, c2]; rfl
    · simp at h
end

/-! ## Counting words and felts -/

theorem count_items (A : Nat → Nat) : ∀ its : List Item, ItemsOk A its →
    Gen.count (opsI its) = (wordsI its, (feltsI its).length)
  | [], _ => by simp [opsI, Gen.count, wordsI, feltsI]
  | it :: its, h => by
    have ih := count_items A its (fun x hx => h x (by simp [hx]))
    have hit := h it (by simp)
    simp only [opsI, feltsI, wordsI] at ih ⊢
    cases it with
    | len k =>
      simp only [List.flatMap_cons, Item.ops, List.cons_append, List.nil_append, Gen.count, ih, Item.felts,
        List.map_cons, Item.isWord, List.sum_cons, List.length_append, List.length_singleton, List.length_cons]
      simp
    | word op fs w =>
      simp only [Item.Ok] at hit
      rcases hit with ⟨o, f, _⟩ | ⟨o, f, _⟩ | ⟨o, x, _, _, f, _⟩ | ⟨o, a, f, _⟩ <;> subst o f <;>
        simp only [List.flatMap_cons, Item.ops, List.cons_append, List.nil_append, Gen.count, ih, Item.felts,
          List.map_cons, Item.isWord, List.sum_cons, List.length_append, List.length_singleton, List.length_cons,
          List.length_nil, Prod.mk.injEq] <;> simp <;> omega

theorem bytesI_len (its : List Item) : (bytesI its).length = 32 * wordsI its := by
  induction its with
  | nil => simp [bytesI, wordsI]
  | cons it its ih =>
    simp only [bytesI, wordsI, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; cases it <;> simp [Item.bytes, Item.isWord, word_len] <;> omega

theorem words_le (its : List Item) : wordsI its ≤ (opsI its).length := by
  induction its with
  | nil => simp [opsI, wordsI]
  | cons it its ih =>
    simp only [opsI, wordsI, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    cases it <;> simp only [Item.ops, Item.isWord, List.length_cons, List.length_nil] <;> omega

/-! ## The fast calldata is the codec's calldata -/

/-- For every static argument tuple the generator sends down the fast path
(`fast_desc` gives ops), `fast_calldata` with the generator's head and ops
returns the Solidity ABI calldata: the selector, then `Spec.enc` of the
arguments, in the `[len, u128 chunks]` wire format. Addresses are mapped by
the contract's `alias_of` (`A`). -/
theorem fast_calldata_eq (A : Nat → Nat) (hA : ∀ a, a < P → A a < 2 ^ 256) (sel : Nat) (hsel : sel < 2 ^ 32)
    (vs : List TV) (hw : WFs vs) (ins words felts : Nat)
    (hd : Gen.fastDesc (TV.tys vs) = some (ins, words, felts)) :
    Rt.fast_calldata A (Gen.head sel words felts) ins (sers vs) =
      some (wire (bytesBE 4 sel ++ Spec.enc (fun _ a => A a) (.tup vs))) := by
  unfold Gen.fastDesc at hd
  split at hd
  · rename_i ops hops
    split at hd
    · simp at hd
    · rename_i small
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hwd, hf⟩ := hd
      obtain ⟨a, b, c, d⟩ := itemss_ok A hA vs hw ops hops
      have sd := fast_statics _ _ hops
      have cnt := count_items A _ d
      rw [a] at cnt
      rw [cnt] at hwd hf
      simp only at hwd hf
      subst hi hwd hf
      have wl := words_le (itemss A vs)
      rw [a] at wl
      have hb := bytesI_len (itemss A vs)
      have henc : Spec.enc (fun _ a => A a) (.tup vs) = bytesI (itemss A vs) := by
        rw [c, Spec.enc, heads_static _ _ _ vs sd, tails_nil _ vs sd, List.append_nil]
      have h1 : Gen.head sel (wordsI (itemss A vs)) (feltsI (itemss A vs)).length % 2 ^ 32 = sel := by
        unfold Gen.head; omega
      have h2 : Gen.head sel (wordsI (itemss A vs)) (feltsI (itemss A vs)).length / 2 ^ 32 % 2 ^ 32 =
          4 + 32 * wordsI (itemss A vs) := by unfold Gen.head; omega
      have h3 : Gen.head sel (wordsI (itemss A vs)) (feltsI (itemss A vs)).length / 2 ^ 32 / 2 ^ 32 =
          (sers vs).length := by unfold Gen.head; rw [b]; omega
      unfold Rt.fast_calldata
      simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte]
      obtain ⟨cs', carry', e, i, bb⟩ := floop_items A (itemss A vs) d [] [] sel hsel (by simp)
      rw [b, List.append_nil] at e
      rw [packOps_eq, ← a, e]
      simp only [↓reduceIte]
      have fe := finish_eq _ i
      have bl := bytes_length ⟨cs', carry', 4⟩
      rw [bb] at fe bl
      simp only [Buf.bytes, List.flatMap_nil, List.nil_append, List.length_append, bytesBE_length, hb] at fe bl
      have fin : Rt.finish ⟨cs', carry', 4⟩ = [16 * cs'.length + 4] ++ cs' ++ [carry' * 2 ^ 96] := by
        simp [Rt.finish, MemoryProof.pow2_128_eq 96 (by decide)]
      rw [henc, ← fe, fin, show 4 + 32 * wordsI (itemss A vs) = 16 * cs'.length + 4 by omega]
  · simp at hd

/-! ## The fast decoder -/

/-- Addresses in results are 160-bit. -/
def Item.small : Item → Prop
  | .word 5 _ w => w < 2 ^ 160
  | _ => True

theorem chunksOf_word (w : Nat) (hw : w < 2 ^ 256) (rest : List Nat) :
    chunksOf (word w ++ rest) = w / 2 ^ 128 :: w % 2 ^ 128 :: chunksOf rest := by
  have s := bytesBE_split 16 16 w
  rw [show (16 : Nat) + 16 = 32 from rfl] at s
  rw [word, s, List.append_assoc, chunksOf_chunk, chunksOf_chunk]
  rw [show (256 : Nat) ^ 16 = 2 ^ 128 by decide]
  congr 1; omega

theorem dfloop_items : ∀ its : List Item, ItemsOk id its → (∀ it ∈ its, it.small) → ∀ (rest o : List Nat),
    Rt.dfloop (pk (opsI its)) (chunksOf (bytesI its ++ rest)) o = o ++ feltsI its
  | [], _, _, rest, o => by rw [Rt.dfloop]; simp [pk, opsI, feltsI]
  | it :: its, hok, hs, rest, o => by
    have ih := dfloop_items its (fun x hx => hok x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
    have hit := hok it (by simp)
    have hsm := hs it (by simp)
    simp only [opsI, feltsI, bytesI] at ih ⊢
    cases it with
    | len k =>
      simp only [Item.Ok] at hit
      simp only [List.flatMap_cons, Item.ops, Item.felts, Item.bytes, List.nil_append, List.cons_append, pk]
      rw [Rt.dfloop, dif_neg (by omega)]
      have a : (7 + 16 * (k % 16 + 16 * (k / 16 + 16 * pk (List.flatMap Item.ops its)))) % 16 = 7 := by omega
      have b : (7 + 16 * (k % 16 + 16 * (k / 16 + 16 * pk (List.flatMap Item.ops its)))) / 16 % 256 = k := by omega
      have c : (7 + 16 * (k % 16 + 16 * (k / 16 + 16 * pk (List.flatMap Item.ops its)))) / 16 / 256 =
          pk (List.flatMap Item.ops its) := by omega
      simp only [a, b, c, ↓reduceIte]
      rw [ih]; simp
    | word op fs w =>
      simp only [Item.Ok] at hit
      simp only [List.flatMap_cons, Item.ops, Item.felts, Item.bytes, List.cons_append, List.nil_append, pk,
        List.append_assoc]
      have hw : w < 2 ^ 256 := by
        rcases hit with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, x, _, _, _, h⟩ | ⟨_, a, _, h, h'⟩
        · omega
        · omega
        · subst h; omega
        · simpa [h] using h'
      rw [chunksOf_word w hw, Rt.dfloop, dif_neg (by rcases hit with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)]
      rcases hit with ⟨o', f, h⟩ | ⟨o', f, h⟩ | ⟨o', x, lo, hi, f, h⟩ | ⟨o', a, f, h, _⟩ <;> subst o' f
      · simp only [show (1 + 16 * pk (List.flatMap Item.ops its)) % 16 = 1 by omega,
          show (1 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega,
          Rt.pop0, ↓reduceIte, show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 5 by decide,
          show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, ih]
        simp [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
      · simp only [show (2 + 16 * pk (List.flatMap Item.ops its)) % 16 = 2 by omega,
          show (2 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega,
          Rt.pop0, ↓reduceIte, show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 5 by decide,
          show (2 : Nat) ≠ 3 by decide, ih]
        simp
      · subst h
        simp only [show (3 + 16 * pk (List.flatMap Item.ops its)) % 16 = 3 by omega,
          show (3 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega,
          Rt.pop0, ↓reduceIte, show (3 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 5 by decide,
          show (3 : Nat) ≠ 2 by decide, ih]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
          List.cons.injEq, and_true]
        unfold feltI P
        by_cases hx : 0 ≤ x
        · have a1 : (x % 2 ^ 256).toNat / 2 ^ 128 = 0 := by omega
          simp only [a1, ne_eq, not_true_eq_false, ↓reduceIte, hx]; omega
        · have a1 : ((x % 2 ^ 256).toNat / 2 ^ 128 = 0) = False := eq_false (by omega)
          simp only [a1, ne_eq, not_false_eq_true, ↓reduceIte, hx]; omega
      · simp only [id] at h
        subst h
        simp only [Item.small] at hsm
        simp only [show (5 + 16 * pk (List.flatMap Item.ops its)) % 16 = 5 by omega,
          show (5 + 16 * pk (List.flatMap Item.ops its)) / 16 = pk (List.flatMap Item.ops its) by omega,
          Rt.pop0, ↓reduceIte, show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 2 by decide, ih]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
          List.cons.injEq, and_true]
        simp only [id_eq] at *
        have e1 : w / 2 ^ 128 % 2 ^ 32 = w / 2 ^ 128 := Nat.mod_eq_of_lt (by omega)
        have e2 : w % 2 ^ 128 + w / 2 ^ 128 * 2 ^ 128 = w := by omega
        rw [e1, e2, Nat.mod_eq_of_lt (show w < P by unfold P; omega)]

mutual
theorem items_small : ∀ v : TV, OutAddr v → ∀ it ∈ items id v, it.small
  | .uint n x, _, it, hi => by simp [items] at hi; split at hi <;> (subst hi; trivial)
  | .int n x, _, it, hi => by simp [items] at hi; split at hi <;> (subst hi; trivial)
  | .bool _, _, it, hi => by simp [items] at hi; subst hi; trivial
  | .addr _ a, ho, it, hi => by simp [items] at hi; subst hi; simpa [Item.small, OutAddr] using ho
  | .fbytes _ _, _, it, hi => by simp [items] at hi; subst hi; trivial
  | .bytes _, _, it, hi => by simp [items] at hi
  | .arr _ _, _, it, hi => by simp [items] at hi
  | .farr k _ vs, ho, it, hi => by
    simp only [items, List.mem_cons] at hi
    rcases hi with hi | hi
    · subst hi; trivial
    · exact itemss_small vs (by simpa [OutAddr] using ho) it hi
  | .tup vs, ho, it, hi => itemss_small vs (by simpa [OutAddr] using ho) it (by simpa [items] using hi)
theorem itemss_small : ∀ vs : List TV, OutAddrs vs → ∀ it ∈ itemss id vs, it.small
  | [], _, it, hi => by simp [itemss] at hi
  | v :: vs, ho, it, hi => by
    simp only [OutAddrs] at ho
    simp only [itemss, List.mem_append] at hi
    rcases hi with hi | hi
    · exact items_small v ho.1 it hi
    · exact itemss_small vs ho.2 it hi
end

/-- On return data solc encoded for a static result tuple the generator sends
down the fast path, `fast_decode` returns exactly the results' Serde felts,
as the codec's `typed_result` does (`typed_result_eq`). -/
theorem fast_decode_eq (vs : List TV) (hw : WFs vs) (ho : OutAddrs vs) (ins words felts : Nat)
    (hd : Gen.fastDesc (TV.tys vs) = some (ins, words, felts)) (rest : List Nat) :
    Rt.fast_decode (chunksOf (Spec.enc idAl (.tup vs) ++ rest)) ins = sers vs := by
  unfold Gen.fastDesc at hd
  split at hd
  · rename_i ops hops
    split at hd
    · simp at hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, _, _⟩ := hd
      subst hi
      have hA : ∀ a, a < P → id a < 2 ^ 256 := fun a h => Nat.lt_trans h P_lt
      obtain ⟨a, b, c, d⟩ := itemss_ok id hA vs hw ops hops
      have sd := fast_statics _ _ hops
      have henc : Spec.enc idAl (.tup vs) = bytesI (itemss id vs) := by
        rw [c, Spec.enc, heads_static _ _ _ vs sd, tails_nil _ vs sd, List.append_nil]; rfl
      unfold Rt.fast_decode
      rw [henc, packOps_eq, ← a, dfloop_items _ d (itemss_small vs ho) rest [], b, List.nil_append]
  · simp at hd

/-- Both typed paths agree on calldata: on a static signature the fast path
gives exactly what the codec gives. -/
theorem fast_eq_codec (A : Nat → Nat) (hA : ∀ a, A a < 2 ^ 256) (sel : Nat) (hsel : sel < 2 ^ 32)
    (vs : List TV) (hw : WFs vs) (ins words felts : Nat)
    (hd : Gen.fastDesc (TV.tys vs) = some (ins, words, felts))
    (hl : (Spec.enc (fun _ a => A a) (.tup vs)).length < 2 ^ 32) :
    Rt.fast_calldata A (Gen.head sel words felts) ins (sers vs) =
      Rt.typed_calldata (fun _ a => A a) sel (tupleDesc (TV.tys vs)) (sers vs) := by
  rw [fast_calldata_eq A (fun a _ => hA a) sel hsel vs hw ins words felts hd,
    typed_calldata_eq (fun _ a => A a) (fun _ a => hA a) sel hsel vs hw hl]


/-! ## Packed descriptors: typed.rs `tuple_desc`, rt::abi `unpack` -/

namespace Gen

/-- The `leb` closure of `tuple_desc`: 7 bits per byte, high bit = more. -/
def lebBytes (v : Nat) : List Nat :=
  if h : v < 128 then [v] else (v % 128 + 128) :: lebBytes (v / 128)
termination_by v
decreasing_by omega

/-- `leb(d.len())` then `leb(v)` for each descriptor value. -/
def lebAll (d : List Nat) : List Nat := lebBytes d.length ++ d.flatMap lebBytes

/-- One felt from up to 31 bytes, byte i at bits 8i (`be[31 - i] = b`). -/
def packFelt : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * packFelt bs

/-- `bytes.chunks(31)` -/
def chunks31 (bs : List Nat) : List (List Nat) :=
  if h : bs = [] then [] else bs.take 31 :: chunks31 (bs.drop 31)
termination_by bs.length
decreasing_by simp only [List.length_drop]; have : bs.length ≠ 0 := by simpa using h
              omega

/-- `tuple_desc`: the descriptor felts the generator emits. -/
def tuple_desc (d : List Nat) : List Nat := (chunks31 (lebAll d)).map packFelt

end Gen

namespace Rt

/-- The byte loop of `unpack`: 31 times, `v.low & 0xff` then `v / 256`. -/
def bytes31 : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => v % 256 :: bytes31 k (v / 256)

/-- `leb(ref s)`; `none` is the 'hd: bad descriptor' panic. -/
def lebLoop : List Nat → Nat → Nat → Option (Nat × List Nat)
  | [], _, _ => none
  | b :: s, v, m =>
    let v := v + b % 128 * m
    if b < 128 then some (v, s) else lebLoop s v (m * 128)

/-- The `while k < count` loop of `unpack`. -/
def lebN : Nat → List Nat → Option (List Nat)
  | 0, _ => some []
  | k + 1, s => match lebLoop s 0 1 with
    | some (v, s) => (lebN k s).map (v :: ·)
    | none => none

/-- `unpack(p)` -/
def unpack (p : List Nat) : Option (List Nat) :=
  let bytes := p.flatMap (bytes31 31)
  match lebLoop bytes 0 1 with
  | some (count, s) => lebN count s
  | none => none

end Rt

theorem lebBytes_bytes8 (v : Nat) : Bytes8 (Gen.lebBytes v) := by
  rw [Gen.lebBytes]
  split
  · intro x hx; simp at hx; omega
  · rename_i h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx
    · omega
    · have : v / 128 < v := by omega
      exact lebBytes_bytes8 (v / 128) x hx
termination_by v

theorem lebLoop_eq (s : List Nat) (x v m : Nat) : Rt.lebLoop (Gen.lebBytes x ++ s) v m = some (v + x * m, s) := by
  rw [Gen.lebBytes]
  split
  · rename_i h
    simp [Rt.lebLoop, h, Nat.mod_eq_of_lt h]
  · rename_i h
    simp only [List.cons_append, Rt.lebLoop, show ¬ (x % 128 + 128 < 128) by omega, ↓reduceIte,
      show (x % 128 + 128) % 128 = x % 128 by omega]
    have : x / 128 < x := by omega
    rw [lebLoop_eq s (x / 128)]
    congr 2
    have e : x = x % 128 + 128 * (x / 128) := (Nat.mod_add_div x 128).symm
    conv => rhs; rw [e]
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm 128 (x / 128), Nat.mul_assoc, Nat.mul_comm 128 m]
termination_by x

theorem lebN_eq : ∀ (d s : List Nat), Rt.lebN d.length (d.flatMap Gen.lebBytes ++ s) = some d
  | [], _ => rfl
  | x :: d, s => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, Rt.lebN, lebLoop_eq, Nat.zero_add,
      Nat.mul_one, lebN_eq d s, Option.map_some]

theorem bytes31_pack : ∀ (k : Nat) (c : List Nat), c.length ≤ k → Bytes8 c →
    Rt.bytes31 k (Gen.packFelt c) = c ++ List.replicate (k - c.length) 0
  | 0, c, h, _ => by
    have : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | k + 1, [], _, _ => by
    simp only [Gen.packFelt, Rt.bytes31, List.length_nil, Nat.sub_zero, List.replicate_succ, List.nil_append,
      Nat.zero_mod, Nat.zero_div, List.cons.injEq, true_and]
    have := bytes31_pack k [] (by simp) (by intro x hx; simp at hx)
    simpa [Gen.packFelt] using this
  | k + 1, b :: c, h, hb => by
    have b8 : b < 256 := hb b (by simp)
    have c8 : Bytes8 c := fun x hx => hb x (by simp [hx])
    simp only [Gen.packFelt, Rt.bytes31, List.length_cons, List.cons_append, List.cons.injEq]
    refine ⟨by omega, ?_⟩
    rw [show (b + 256 * Gen.packFelt c) / 256 = Gen.packFelt c by omega, bytes31_pack k c (by simp at h; omega) c8]
    congr 2
    omega

theorem chunks_bytes (bs : List Nat) (hb : Bytes8 bs) :
    ∃ z, ((Gen.chunks31 bs).map Gen.packFelt).flatMap (Rt.bytes31 31) = bs ++ List.replicate z 0 := by
  rw [Gen.chunks31]
  by_cases h : bs = []
  · subst h; exact ⟨0, rfl⟩
  · rw [dif_neg h]
    have hne : 0 < bs.length := by cases bs with | nil => exact absurd rfl h | cons _ _ => simp
    obtain ⟨z, ez⟩ := chunks_bytes (bs.drop 31) (bytes8_drop _ hb _)
    simp only [List.map_cons, List.flatMap_cons, ez]
    rw [bytes31_pack 31 (bs.take 31) (by rw [List.length_take]; omega) (bytes8_take _ hb _)]
    by_cases big : 31 ≤ bs.length
    · refine ⟨z, ?_⟩
      rw [show 31 - (bs.take 31).length = 0 by rw [List.length_take]; omega, List.replicate_zero, List.append_nil,
        ← List.append_assoc, List.take_append_drop]
    · have : bs.drop 31 = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at ez ⊢
      refine ⟨31 - bs.length + z, ?_⟩
      rw [List.take_of_length_le (by omega), List.nil_append, List.append_assoc, List.replicate_append_replicate]
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

theorem lebAll_bytes8 (d : List Nat) : Bytes8 (Gen.lebAll d) := by
  intro x hx
  simp only [Gen.lebAll, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨v, _, hv⟩
  · exact lebBytes_bytes8 _ x hx
  · exact lebBytes_bytes8 v x hv

/-- HdAbi's `unpack` recovers exactly the descriptor values `tuple_desc`
packed: LEB128, 31 bytes per felt, byte i at bits 8i. -/
theorem unpack_pack (d : List Nat) : Rt.unpack (Gen.tuple_desc d) = some d := by
  unfold Rt.unpack Gen.tuple_desc
  obtain ⟨z, ez⟩ := chunks_bytes (Gen.lebAll d) (lebAll_bytes8 d)
  simp only at ez ⊢
  rw [ez]
  simp only [Gen.lebAll, List.append_assoc, lebLoop_eq, Nat.zero_add, Nat.mul_one]
  exact lebN_eq d _

end Hyperdrive.AbiProof
