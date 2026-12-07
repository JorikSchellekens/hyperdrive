import Hyperdrive.AbiCodec

/-!
# Typed ABI, part 3: the decoder (rt::abi `decode`, `decode_tuple`, `get_*`)

A typed entry point returns the Serde felts of its Solidity results:
`rt::abi::decode` walks the result descriptor and reads the EVM return data
(`Bytes`, read with `bytes::load_word` and `bytes::chunk_at`). This file
transcribes the readers and the decoder and proves (`decode_ok`,
`typed_result_eq`) that on the Solidity ABI encoding of any well-formed
result value it produces exactly that value's Serde felts. An address
result is the 160-bit address itself (`EthAddress`); results are encoded as
solc encodes them (`Spec.enc` with the identity address map).

Reads go through MemoryProof's `Rt.load` and `Rt.chunkAt` over the chunks
of the return data (`bytes::load_word`, `bytes::chunk_at` are the same
code), so `MemoryProof.load_eq` and `chunkAt_digit` apply. corelib's
`ByteArray` is modelled by its bytes: `append_word(w, k)` appends the k
big-endian bytes of w, and its Serde form is `baSer` (AbiBuf.lean).
-/

namespace Hyperdrive.AbiProof

open Hyperdrive.CreateProof (bytesBE bytesBE_length beVal bytesBE_val)

/-- The chunk function of return data `R` (`bytes::chunk`: 0 past the end). -/
def cOf (R : List Nat) : Nat → Nat := fun k => (chunksOf R).getD k 0

namespace Rt

/-- `get_u256(r, off)` = `bytes::load_word`. -/
def getU256 (R : List Nat) (off : Nat) : Nat := MemoryProof.Rt.load (cOf R) off

def getU32 (R : List Nat) (off : Nat) : Option Nat :=
  let w : Nat := getU256 R off
  if w < 2 ^ 32 then some w else none

/-- `get_i128`: the low half as a felt, minus 2^128 if the high half is not
zero, converted to i128. -/
def getI128 (R : List Nat) (off : Nat) : Option Int :=
  let w : Nat := getU256 R off
  let lo : Nat := w % 2 ^ 128
  if w / 2 ^ 128 = 0 then (if lo < 2 ^ 127 then some (lo : Int) else none)
  else (if 2 ^ 127 ≤ lo then some ((lo : Int) - 2 ^ 128) else none)

/-- `get_bytes_n`: the N leading bytes of the word. -/
def getBytesN (w n : Nat) : Nat :=
  let s := 8 * (32 - n)
  if s ≥ 128 then w / 2 ^ 128 / MemoryProof.Rt.pow2_128 (s - 128) else w / MemoryProof.Rt.pow2_128 s

/-- The loop of `get_byte_array`: whole 16-byte windows, then the rest. -/
def gba (c : Nat → Nat) (start n i : Nat) (acc : List Nat) : List Nat :=
  if i + 16 ≤ n then gba c start n (i + 16) (acc ++ bytesBE 16 (MemoryProof.Rt.chunkAt c (start + i)))
  else
    let rest := n - i
    if rest > 0 then acc ++ bytesBE rest (MemoryProof.Rt.chunkAt c (start + i) / MemoryProof.Rt.pow2_128 (8 * (16 - rest)))
    else acc
termination_by n - i

/-- `get_byte_array(r, p)`: the bytes of the ByteArray it builds. -/
def getByteArray (R : List Nat) (p : Nat) : Option (List Nat) :=
  (getU32 R p).map (fun n => gba (cOf R) (p + 32) n 0 [])

mutual
/-- `decode(r, d, i, p, ref o)`: the felts appended to o. -/
def decode : Nat → List Nat → List Nat → Nat → Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | f + 1, R, d, i, p =>
    let t := tag d i
    let w := getU256 R p
    if t = 0 ∨ t = 1 then
      if tag d (i + 1) > 16 then some [w % 2 ^ 128, w / 2 ^ 128]
      else if t = 0 then some [w % 2 ^ 128]
      else (getI128 R p).map (fun v => [feltI v])
    else if t = 2 then some [if w ≠ 0 then 1 else 0]
    else if t = 3 ∨ t > 8 then some [w % 2 ^ 160]
    else if t = 4 then
      let n := tag d (i + 1)
      if n = 32 then some [w % 2 ^ 128, w / 2 ^ 128] else some [getBytesN w n]
    else if t = 5 then (getByteArray R p).map baSer
    else if t = 6 then
      match getU32 R p with
      | some n => (dloop f R d (p + 32) 0 (fields f d i n)).map (fun o => n :: o)
      | none => none
    else if t = 7 then
      let k := tag d (i + 1)
      (dloop f R d p 0 (fields f d i k)).map (fun o => k :: o)
    else dloop f R d p 0 (fields f d i 0)
termination_by f _ _ _ _ => (f, 0, 0)
/-- `decode_tuple(r, d, fs, base, ref o)` from head offset `off`. -/
def dloop (f : Nat) (R d : List Nat) (base off : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | j :: fs =>
    let x := if is_dyn f d j then
        (match getU32 R (base + off) with
         | some q => decode f R d j (base + q)
         | none => none)
      else decode f R d j (base + off)
    match x with
    | some x => (dloop f R d base (off + head_size f d j) fs).map (fun o => x ++ o)
    | none => none
termination_by fs => (f, 1, fs.length)
end

/-- `typed_result(r, outs)`: decode the result tuple at byte 0. -/
def typed_result (R outs : List Nat) : Option (List Nat) := decode outs.length R outs 0 0

end Rt


/-! ## Reading words and bytes of return data -/

theorem chunksOf_lt : ∀ (n : Nat) (R : List Nat), R.length = n → Bytes8 R → ∀ c ∈ chunksOf R, c < 2 ^ 128 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R hl h c hc
    rw [chunksOf] at hc
    split at hc
    · simp at hc
    · rename_i e
      simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc
        have L8 : Bytes8 (R.take 16 ++ List.replicate (16 - (R.take 16).length) 0) := by
          intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with hx | hx
          · exact bytes8_take R h 16 x hx
          · omega
        have := beVal_lt _ L8
        have l16 : (R.take 16 ++ List.replicate (16 - (R.take 16).length) 0).length = 16 := by simp; omega
        rw [l16] at this; rw [two128]; exact this
      · have hn : R.length ≠ 0 := by simpa using e
        exact ih (R.drop 16).length (by simp; omega) (R.drop 16) rfl (bytes8_drop R h 16) c hc

theorem cOf_chunked (R : List Nat) (h : Bytes8 R) : MemoryProof.Chunked (cOf R) := by
  intro k
  unfold cOf
  simp only [List.getD_eq_getElem?_getD]
  cases e : (chunksOf R)[k]? with
  | none => simp
  | some c => simpa using chunksOf_lt _ R rfl h c (List.mem_of_getElem? e)

theorem byteOf_cOf (R : List Nat) (h : Bytes8 R) : MemoryProof.byteOf (cOf R) = fun a => R.getD a 0 := by
  funext a; exact chunks_byteOf _ R rfl h a

theorem be_take (M : List Nat) : ∀ n, n ≤ M.length → MemoryProof.be (fun j => M.getD j 0) 0 n = beVal (M.take n) := by
  intro n
  induction n with
  | zero => simp [MemoryProof.be, beVal]
  | succ n ih =>
    intro hn
    have e : M.take (n + 1) = M.take n ++ [M[n]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [MemoryProof.be, ih (by omega), e, beVal_append]
    simp [beVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < M.length by omega)]

theorem getD_drop' (R : List Nat) (p j : Nat) : R.getD (p + j) 0 = (R.drop p).getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The bytes at p, read big-endian. -/
theorem be_at (R : List Nat) (p : Nat) (L rest : List Nat) (h : R.drop p = L ++ rest) :
    MemoryProof.be (fun a => R.getD a 0) p L.length = beVal L := by
  have e := MemoryProof.be_shift (fun a => R.getD a 0) p 0 L.length
  simp only [Nat.add_zero] at e
  rw [e]
  have : (fun j => R.getD (p + j) 0) = fun j => (L ++ rest).getD j 0 := by funext j; rw [getD_drop', h]
  rw [this, be_take _ _ (by simp), List.take_left' rfl]

/-- `get_u256` at a word of the return data reads that word. -/
theorem getU256_word (R : List Nat) (hR : Bytes8 R) (p w : Nat) (rest : List Nat) (hw : w < 2 ^ 256)
    (h : R.drop p = word w ++ rest) : Rt.getU256 R p = w := by
  unfold Rt.getU256
  rw [MemoryProof.load_eq _ (cOf_chunked R hR), MemoryProof.Spec.mload, byteOf_cOf R hR]
  have := be_at R p (word w) rest h
  rw [word_len] at this
  rw [this, word, bytesBE_val]
  exact Nat.mod_eq_of_lt (by simpa using hw)

theorem drop_add (R : List Nat) (p : Nat) (L M : List Nat) (h : R.drop p = L ++ M) : R.drop (p + L.length) = M := by
  rw [← List.drop_drop, h, List.drop_left]

theorem bytesBE_map (k x : Nat) : bytesBE k x = (List.range k).map (fun j => x / 256 ^ (k - 1 - j) % 256) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CreateProof.bytesBE, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp, List.mem_range] at hj ⊢
    congr 3; omega

theorem gba_eq (c : Nat → Nat) (hc : MemoryProof.Chunked c) (start n : Nat) :
    ∀ i, i ≤ n → Rt.gba c start n i ((List.range i).map (fun j => MemoryProof.byteOf c (start + j))) =
      (List.range n).map (fun j => MemoryProof.byteOf c (start + j)) := by
  intro i
  induction h : n - i using Nat.strongRecOn generalizing i with
  | ind m ih =>
    intro hi
    rw [Rt.gba]
    split
    · rename_i big
      have r := ih (n - (i + 16)) (by omega) (i + 16) rfl big
      rw [← r]
      congr 1
      rw [List.range_add, List.map_append, bytesBE_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      simp only [Function.comp]
      have := MemoryProof.chunkAt_digit c hc (start + i) j hj
      unfold MemoryProof.digit at this
      rw [show 16 - 1 - j = 15 - j by omega, this, Nat.add_assoc]
    · rename_i small
      dsimp only
      split
      · rename_i pos
        have e : n = i + (n - i) := by omega
        conv => rhs; rw [e]
        rw [List.range_add, List.map_append, bytesBE_map, List.map_map, pow2_8 _ (by omega)]
        congr 1
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp only [Function.comp]
        have := MemoryProof.chunkAt_digit c hc (start + i) j (by omega)
        unfold MemoryProof.digit at this
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16 - (n - i) + (n - i - 1 - j) = 15 - j by omega, this,
          Nat.add_assoc]
      · rename_i z
        rw [show n = i by omega]


/-! ## The decoder reads back the Serde felts -/

/-- Results: an address is the 160-bit address itself. -/
def idAl : Nat → Nat → Nat := fun _ a => a

mutual
/-- Every address in a result value is a 160-bit EVM address. -/
def OutAddr : TV → Prop
  | .addr _ a => a < 2 ^ 160
  | .arr _ vs => OutAddrs vs
  | .farr _ _ vs => OutAddrs vs
  | .tup vs => OutAddrs vs
  | _ => True
def OutAddrs : List TV → Prop
  | [] => True
  | v :: vs => OutAddr v ∧ OutAddrs vs
end

theorem word_cat (x n : Nat) (h1 : 1 ≤ n) (hn : n < 32) (hx : x < 256 ^ n) :
    bytesBE n x ++ List.replicate (32 - n) 0 = word (x * 256 ^ (32 - n)) := by
  have c := bytesBE_cat n (32 - n) x 0 (p256 _)
  rw [Nat.add_zero, show n + (32 - n) = 32 by omega, bytesBE_zero] at c
  rw [word, c]

theorem getBytesN_eq (x n : Nat) (h1 : 1 ≤ n) (hn : n < 32) :
    Rt.getBytesN (x * 256 ^ (32 - n)) n = x := by
  unfold Rt.getBytesN
  simp only
  have hp : 0 < 256 ^ (32 - n) := p256 _
  split
  · rename_i big
    rw [show 8 * (32 - n) - 128 = 8 * (16 - n) by omega, pow2_8 _ (by omega), Nat.div_div_eq_div_mul, two128,
      ← Nat.pow_add, show 16 + (16 - n) = 32 - n by omega, Nat.mul_div_cancel _ hp]
  · rename_i small
    rw [MemoryProof.pow2_128_eq _ (by omega), Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, Nat.mul_div_cancel _ hp]

mutual
theorem decode_ok : ∀ v : TV, WF v → OutAddr v →
    ∀ (f : Nat) (d : List Nat) (i : Nat) (r : List Nat) (R : List Nat) (p : Nat) (rest : List Nat),
    d.drop i = desc v.ty ++ r → (desc v.ty).length ≤ f → Bytes8 R → R.length < 2 ^ 32 →
    R.drop p = Spec.enc idAl v ++ rest → p + (Spec.enc idAl v).length ≤ R.length →
    Rt.decode f R d i p = some (ser v)
  | .uint n x, hw, _, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 0 n r (by simpa [TV.ty, desc] using h)
    have hx : x < 2 ^ 256 := by
      calc x < 256 ^ n := hw.2.2
        _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) hw.2.1
        _ = 2 ^ 256 := by decide
    have g := getU256_word R hR p x rest hx (by simpa [Spec.enc] using hp)
    rw [Rt.decode]
    simp only [t0, t1, g, true_or, ↓reduceIte, ser]
    split
    · rfl
    · have : x < 2 ^ 128 := by
        calc x < 256 ^ n := hw.2.2
          _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 128 := by decide
      simp [Nat.mod_eq_of_lt this]
  | .int n x, hw, _, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 1 n r (by simpa [TV.ty, desc] using h)
    have hW : (x % 2 ^ 256).toNat < 2 ^ 256 := by omega
    have g := getU256_word R hR p _ rest hW (by simpa [Spec.enc] using hp)
    rw [Rt.decode]
    simp only [t0, t1, g, or_true, ↓reduceIte, ser, show (1 : Nat) ≠ 0 by decide]
    split
    · rfl
    · have q : 2 ^ (8 * n - 1) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
      have q' : ((2 ^ (8 * n - 1) : Nat) : Int) ≤ ((2 ^ 127 : Nat) : Int) := Int.ofNat_le.mpr q
      rw [Int.natCast_pow 2 127] at q'
      unfold Rt.getI128
      simp only [g]
      by_cases neg : x < 0
      · have a : ¬ (x % 2 ^ 256).toNat / 2 ^ 128 = 0 := by omega
        have b : 2 ^ 127 ≤ (x % 2 ^ 256).toNat % 2 ^ 128 := by omega
        simp only [a, b, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
        congr 1; omega
      · have a : (x % 2 ^ 256).toNat / 2 ^ 128 = 0 := by omega
        have b : (x % 2 ^ 256).toNat % 2 ^ 128 < 2 ^ 127 := by omega
        simp only [a, b, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
        congr 1; omega
  | .bool v, _, _, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    have t0 := tag1 d i 2 r (by simpa [TV.ty, desc] using h)
    have g := getU256_word R hR p (if v then 1 else 0) rest (by split <;> decide) (by simpa [Spec.enc] using hp)
    rw [Rt.decode]
    simp only [t0, g, ↓reduceIte, ser, show ¬ ((2 : Nat) = 0 ∨ (2 : Nat) = 1) by decide]
    cases v <;> rfl
  | .addr m a, _, ho, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [OutAddr] at ho
    have t0 := tag1 d i _ r (by simpa [TV.ty, desc] using h)
    have g := getU256_word R hR p a rest (by omega) (by simpa [Spec.enc, idAl] using hp)
    rw [Rt.decode]
    by_cases m0 : m = 0
    · subst m0
      simp only [t0, g, ↓reduceIte, ser, show ¬ ((3 : Nat) = 0 ∨ (3 : Nat) = 1) by decide,
        show (3 : Nat) ≠ 2 by decide, true_or, Nat.mod_eq_of_lt ho]
    · simp only [t0, g, m0, ↓reduceIte, ser, show ¬ (8 + m = 0 ∨ 8 + m = 1) by omega, show 8 + m ≠ 2 by omega,
        show 8 + m > 8 by omega, or_true, Nat.mod_eq_of_lt ho]
  | .fbytes n x, hw, _, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 4 n r (by simpa [TV.ty, desc] using h)
    rw [Rt.decode]
    simp only [t0, t1, ↓reduceIte, ser, show ¬ ((4 : Nat) = 0 ∨ (4 : Nat) = 1) by decide,
      show (4 : Nat) ≠ 2 by decide, show ¬ ((4 : Nat) = 3 ∨ (4 : Nat) > 8) by decide]
    by_cases n32 : n = 32
    · subst n32
      have g := getU256_word R hR p x rest (by have := hw.2.2; simpa using this) (by simpa [Spec.enc] using hp)
      simp [g]
    · have hx : x * 256 ^ (32 - n) < 2 ^ 256 := by
        calc x * 256 ^ (32 - n) < 256 ^ n * 256 ^ (32 - n) := Nat.mul_lt_mul_of_pos_right hw.2.2 (p256 _)
          _ = 2 ^ 256 := by rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
      have g := getU256_word R hR p _ rest hx (by
        simp only [Spec.enc, n32, ↓reduceIte] at hp
        rw [word_cat x n hw.1 (by omega) hw.2.2] at hp; exact hp)
      simp [g, n32, getBytesN_eq x n hw.1 (by omega)]
  | .bytes bs, hw, _, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    have t0 := tag1 d i 5 r (by simpa [TV.ty, desc] using h)
    have hp' : R.drop p = word bs.length ++ (bs ++ (List.replicate (padLen bs.length) 0 ++ rest)) := by
      simpa [Spec.enc] using hp
    have g := getU256_word R hR p bs.length _ (by omega) hp'
    have hb := drop_add R p _ _ hp'
    rw [word_len] at hb
    rw [Rt.decode]
    simp only [t0, ↓reduceIte, ser, show ¬ ((5 : Nat) = 0 ∨ (5 : Nat) = 1) by decide,
      show (5 : Nat) ≠ 2 by decide, show ¬ ((5 : Nat) = 3 ∨ (5 : Nat) > 8) by decide, show (5 : Nat) ≠ 4 by decide]
    unfold Rt.getByteArray Rt.getU32
    simp only [g, hw.2, ↓reduceIte, Option.map_some, Option.some.injEq]
    have e := gba_eq (cOf R) (cOf_chunked R hR) (p + 32) bs.length 0 (by omega)
    simp only [List.range_zero, List.map_nil] at e
    rw [e, byteOf_cOf R hR]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_drop', hb]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
  | .arr t vs, hw, ho, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    simp only [OutAddr] at ho
    obtain ⟨ws, ht, hn⟩ := hw
    obtain ⟨t0, h1⟩ := arr_at d i t r (by simpa [TV.ty] using h)
    have hf' : (desc t).length ≤ f := by simp [TV.ty, desc] at hf; omega
    have hp' : R.drop p = word vs.length ++
        (Spec.heads idAl (sumHead (TV.tys vs)) 0 vs ++ (Spec.tails idAl vs ++ rest)) := by
      simpa [Spec.enc] using hp
    have g := getU256_word R hR p vs.length _ (by omega) hp'
    have hb := drop_add R p _ _ hp'
    rw [word_len] at hb
    rw [Rt.decode]
    simp only [t0, ↓reduceIte, ser, show ¬ ((6 : Nat) = 0 ∨ (6 : Nat) = 1) by decide,
      show (6 : Nat) ≠ 2 by decide, show ¬ ((6 : Nat) = 3 ∨ (6 : Nat) > 8) by decide, show (6 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 5 by decide]
    unfold Rt.getU32
    simp only [g, hn, ↓reduceIte]
    rw [fields_arr f d i vs.length t r (by simpa [TV.ty] using h)]
    have hpts := pts_rep d f (i + 1) t r h1 hf' vs ht
    have hh := heads_len idAl vs ws (sumHead (TV.tys vs)) 0
    have hl : (Spec.enc idAl (.arr t vs)).length = 32 + sumHead (TV.tys vs) + (Spec.tails idAl vs).length := by
      simp [Spec.enc, word_len, hh]; omega
    rw [dloop_ok vs ws ho f d _ R (p + 32) 0 (sumHead (TV.tys vs)) 0 (Spec.tails idAl vs ++ rest) rest hpts hR hRl
      (by simpa using hb) (by rw [← hh]; have := drop_add R (p + 32) _ _ hb; simpa using this)
      (by omega) (by omega) (Nat.le_refl _)]
    rfl
  | .farr k t vs, hw, ho, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    simp only [OutAddr] at ho
    obtain ⟨ws, ht, hk, hk32⟩ := hw
    obtain ⟨t0, t1, h1⟩ := farr_at d i k t r (by simpa [TV.ty] using h)
    have hf' : (desc t).length ≤ f := by simp [TV.ty, desc] at hf; omega
    have hp' : R.drop p = Spec.heads idAl (sumHead (TV.tys vs)) 0 vs ++ (Spec.tails idAl vs ++ rest) := by
      simpa [Spec.enc] using hp
    rw [Rt.decode]
    simp only [t0, t1, ↓reduceIte, ser, show ¬ ((7 : Nat) = 0 ∨ (7 : Nat) = 1) by decide,
      show (7 : Nat) ≠ 2 by decide, show ¬ ((7 : Nat) = 3 ∨ (7 : Nat) > 8) by decide, show (7 : Nat) ≠ 4 by decide,
      show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide]
    rw [fields_farr f d i k k t r (by simpa [TV.ty] using h)]
    have hpts := pts_rep d f (i + 2) t r h1 hf' vs ht
    rw [hk] at hpts
    have hh := heads_len idAl vs ws (sumHead (TV.tys vs)) 0
    have hl : (Spec.enc idAl (.farr k t vs)).length = sumHead (TV.tys vs) + (Spec.tails idAl vs).length := by
      simp [Spec.enc, hh]
    rw [dloop_ok vs ws ho f d _ R p 0 (sumHead (TV.tys vs)) 0 (Spec.tails idAl vs ++ rest) rest hpts hR hRl
      (by simpa using hp') (by rw [← hh]; have := drop_add R p _ _ hp'; simpa using this)
      (by omega) (by omega) (Nat.le_refl _)]
    rfl
  | .tup vs, hw, ho, f + 1, d, i, r, R, p, rest, h, hf, hR, hRl, hp, hpl => by
    simp only [WF] at hw
    simp only [OutAddr] at ho
    obtain ⟨t0, _, h1⟩ := tup_at d i (TV.tys vs) r (by simpa [TV.ty] using h)
    have hf' : (descs (TV.tys vs)).length ≤ f := by simp [TV.ty, desc] at hf; omega
    have hp' : R.drop p = Spec.heads idAl (sumHead (TV.tys vs)) 0 vs ++ (Spec.tails idAl vs ++ rest) := by
      simpa [Spec.enc] using hp
    rw [Rt.decode]
    simp only [t0, ↓reduceIte, ser, show ¬ ((8 : Nat) = 0 ∨ (8 : Nat) = 1) by decide,
      show (8 : Nat) ≠ 2 by decide, show ¬ ((8 : Nat) = 3 ∨ (8 : Nat) > 8) by decide, show (8 : Nat) ≠ 4 by decide,
      show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide]
    rw [fields_tup f d i 0 (TV.tys vs) r (by simpa [TV.ty] using h) hf']
    have hpts := pts_offs d f vs (i + 2) r h1 hf'
    have hh := heads_len idAl vs hw (sumHead (TV.tys vs)) 0
    have hl : (Spec.enc idAl (.tup vs)).length = sumHead (TV.tys vs) + (Spec.tails idAl vs).length := by
      simp [Spec.enc, hh]
    exact dloop_ok vs hw ho f d _ R p 0 (sumHead (TV.tys vs)) 0 (Spec.tails idAl vs ++ rest) rest hpts hR hRl
      (by simpa using hp') (by rw [← hh]; have := drop_add R p _ _ hp'; simpa using this)
      (by omega) (by omega) (Nat.le_refl _)
  | v, _, _, 0, _, _, _, _, _, _, _, hf, _, _, _, _ => by have := desc_pos v.ty; omega
theorem dloop_ok : ∀ vs : List TV, WFs vs → OutAddrs vs →
    ∀ (f : Nat) (d fs R : List Nat) (base off hl o : Nat) (X Y : List Nat),
    Pts d f fs vs → Bytes8 R → R.length < 2 ^ 32 →
    R.drop (base + off) = Spec.heads idAl hl o vs ++ X →
    R.drop (base + hl + o) = Spec.tails idAl vs ++ Y →
    base + off + (Spec.heads idAl hl o vs).length ≤ R.length →
    base + hl + o + (Spec.tails idAl vs).length ≤ R.length →
    sumHead (TV.tys vs) ≤ hl →
    Rt.dloop f R d base off fs = some (sers vs)
  | [], _, _, f, d, [], R, base, off, hl, o, X, Y, _, _, _, _, _, _, _, _ => by simp [Rt.dloop, sers]
  | v :: vs, hw, ho, f, d, j :: fs, R, base, off, hl, o, X, Y, ⟨⟨r, h⟩, hf, hpts⟩, hR, hRl, hH, hT, bH, bT, hs => by
    simp only [WFs] at hw
    simp only [OutAddrs] at ho
    simp only [TV.tys, sumHead] at hs
    rw [Rt.dloop, is_dyn_eq _ f d j r h hf, head_size_eq _ f d j r h hf]
    by_cases dy : isDyn v.ty
    · have hdy : headSize v.ty = 32 := by cases v <;> simp_all [TV.ty, isDyn, headSize]
      simp only [Spec.heads, dy, ↓reduceIte, List.append_assoc, List.length_append, word_len] at hH bH
      simp only [Spec.tails, dy, ↓reduceIte, List.append_assoc, List.length_append] at hT bT
      have g := getU256_word R hR (base + off) (hl + o) _ (by omega) hH
      have x := decode_ok v hw.1 ho.1 f d j r R (base + (hl + o)) (Spec.tails idAl vs ++ Y) h hf hR hRl
        (by rw [← Nat.add_assoc]; exact hT) (by omega)
      have hH' := drop_add R _ _ _ hH
      rw [word_len] at hH'
      have hT' := drop_add R _ _ _ hT
      have rest := dloop_ok vs hw.2 ho.2 f d fs R base (off + 32) hl (o + (Spec.enc idAl v).length) X Y hpts hR hRl
        (by rw [← Nat.add_assoc]; exact hH') (by rw [← Nat.add_assoc]; exact hT') (by omega) (by omega) (by omega)
      unfold Rt.getU32
      simp only [dy, ↓reduceIte, g, show hl + o < 2 ^ 32 by omega, x, hdy, rest, Option.map_some, sers]
    · have sl := enc_static_len idAl v hw.1 (by simpa using dy)
      simp only [Spec.heads, dy, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.length_append] at hH bH
      simp only [Spec.tails, dy, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hT bT
      have x := decode_ok v hw.1 ho.1 f d j r R (base + off) _ h hf hR hRl hH (by omega)
      have hH' := drop_add R _ _ _ hH
      have rest := dloop_ok vs hw.2 ho.2 f d fs R base (off + headSize v.ty) hl o X Y hpts hR hRl
        (by rw [← Nat.add_assoc, ← sl]; exact hH') hT (by omega) bT (by omega)
      simp only [dy, Bool.false_eq_true, ↓reduceIte, x, rest, Option.map_some, sers]
  | [], _, _, _, _, _ :: _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _ => by simp [Pts] at hp
  | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _ => by simp [Pts] at hp
end

/-- A typed entry point returns exactly the Serde felts of the Solidity
results, read from the return data solc's encoder wrote (`Spec.enc`, with
addresses as 160-bit `EthAddress`es), for every supported result type. -/
theorem typed_result_eq (vs : List TV) (hw : WFs vs) (ho : OutAddrs vs) (R rest : List Nat) (hR : Bytes8 R)
    (hRl : R.length < 2 ^ 32) (h : R = Spec.enc idAl (.tup vs) ++ rest) :
    Rt.typed_result R (tupleDesc (TV.tys vs)) = some (sers vs) := by
  unfold Rt.typed_result
  have := decode_ok (.tup vs) hw ho (tupleDesc (TV.tys vs)).length (tupleDesc (TV.tys vs)) 0 [] R 0 rest
    (by simp [tupleDesc, TV.ty]) (by simp [tupleDesc, TV.ty]) hR hRl (by simpa using h)
    (by rw [h]; simp)
  simpa [ser] using this

end Hyperdrive.AbiProof
