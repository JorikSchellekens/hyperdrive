import Hyperdrive.AbiBuf

/-!
# Typed ABI, part 2: type descriptors and the encoder (rt::abi `encode`)

A typed entry point hands the shared codec (class HdAbi) its raw Serde
arguments and a type descriptor of its parameter tuple
(crates/hd-lower/src/typed.rs `Ty::desc`). `rt::abi::encode` walks the
descriptor by index (`tag`, `skip`, `fields`, `is_dyn`, `head_size`) and
writes the EVM ABI encoding of the value it reads from the Serde felts.

This file
- defines the Solidity ABI types and typed values (`Ty`, `TV`), the
  descriptor the Rust generator emits for a type (`desc`, transcribed from
  `Ty::desc`), the Solidity ABI encoding (`Spec.enc`, the "Formal
  Specification of the Encoding": static values inline in the head,
  dynamic ones as an offset word in the head and their encoding in the
  tail) and the Cairo Serde form of each value (`ser`, corelib's derived
  Serde: u256 as [low, high], i8..i128 as a signed felt, Array<T> as
  [len, elements...], ByteArray as its struct);
- transcribes the Cairo descriptor walkers and `encode`/`encode_tuple`
  with an explicit fuel bound (Cairo's recursion depth; any fuel at least
  the descriptor's length suffices), and
- proves (`encode_eq`) that for every well-formed typed value, encode
  consumes exactly its Serde felts and appends exactly `Spec.enc`.

Address arguments are mapped by `al mode a`, the alias the contract sees
for Starknet address a in its address mode (rt::alias::alias_of_mode,
AbiFast.lean proves it is the build's `alias_of`).
-/

namespace Hyperdrive.AbiProof

open Hyperdrive.CreateProof (bytesBE bytesBE_length beVal)

/-- The Starknet prime. -/
def P : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-! ## Types and values -/

/-- A Solidity ABI type. Widths are in bytes (`uint (N / 8)`); `addr m` is
an address in address mode m (0..3). -/
inductive Ty where
  | uint (n : Nat)
  | int (n : Nat)
  | bool
  | addr (m : Nat)
  | fbytes (n : Nat)
  | bytes
  | arr (t : Ty)
  | farr (k : Nat) (t : Ty)
  | tup (ts : List Ty)

/-- A typed value: Starknet side (a felt address, a byte string, ...). -/
inductive TV where
  | uint (n x : Nat)
  | int (n : Nat) (x : Int)
  | bool (b : Bool)
  | addr (m a : Nat)
  | fbytes (n x : Nat)
  | bytes (bs : List Nat)
  | arr (t : Ty) (vs : List TV)
  | farr (k : Nat) (t : Ty) (vs : List TV)
  | tup (vs : List TV)

mutual
def TV.ty : TV → Ty
  | .uint n _ => .uint n
  | .int n _ => .int n
  | .bool _ => .bool
  | .addr m _ => .addr m
  | .fbytes n _ => .fbytes n
  | .bytes _ => .bytes
  | .arr t _ => .arr t
  | .farr k t _ => .farr k t
  | .tup vs => .tup (TV.tys vs)
def TV.tys : List TV → List Ty
  | [] => []
  | v :: vs => v.ty :: TV.tys vs
end

/-! `Ty::desc` (crates/hd-lower/src/typed.rs): the preorder descriptor. -/
mutual
def desc : Ty → List Nat
  | .uint n => [0, n]
  | .int n => [1, n]
  | .bool => [2]
  | .addr m => [if m = 0 then 3 else 8 + m]
  | .fbytes n => [4, n]
  | .bytes => [5]
  | .arr t => 6 :: desc t
  | .farr k t => 7 :: k :: desc t
  | .tup ts => 8 :: ts.length :: descs ts
def descs : List Ty → List Nat
  | [] => []
  | t :: ts => desc t ++ descs ts
end

/-! ## The Solidity ABI -/

mutual
/-- Dynamic types: bytes, string, T[], and T[k] or tuples containing one. -/
def isDyn : Ty → Bool
  | .bytes => true
  | .arr _ => true
  | .farr _ t => isDyn t
  | .tup ts => anyDyn ts
  | _ => false
def anyDyn : List Ty → Bool
  | [] => false
  | t :: ts => isDyn t || anyDyn ts
end

mutual
/-- Bytes a value of the type takes in the head of a tuple. -/
def headSize : Ty → Nat
  | .farr k t => if isDyn t then 32 else k * headSize t
  | .tup ts => if anyDyn ts then 32 else sumHead ts
  | _ => 32
def sumHead : List Ty → Nat
  | [] => 0
  | t :: ts => headSize t + sumHead ts
end

def word (x : Nat) : List Nat := bytesBE 32 x

def padLen (n : Nat) : Nat := (32 - n % 32) % 32

namespace Spec

mutual
/-- enc(v), the Solidity ABI encoding. `al m a` is the address word of
Starknet address a in address mode m. -/
def enc (al : Nat → Nat → Nat) : TV → List Nat
  | .uint _ x => word x
  | .int _ x => word (x % 2 ^ 256).toNat
  | .bool b => word (if b then 1 else 0)
  | .addr m a => word (al m a)
  | .fbytes n x => if n = 32 then word x else bytesBE n x ++ List.replicate (32 - n) 0
  | .bytes bs => word bs.length ++ bs ++ List.replicate (padLen bs.length) 0
  | .arr _ vs => word vs.length ++ (heads al (sumHead (TV.tys vs)) 0 vs ++ tails al vs)
  | .farr _ _ vs => heads al (sumHead (TV.tys vs)) 0 vs ++ tails al vs
  | .tup vs => heads al (sumHead (TV.tys vs)) 0 vs ++ tails al vs
/-- head(X(1)) ... head(X(k)): a static value itself, a dynamic one the
offset of its tail (heads length `hl` plus the tails before it, `off`). -/
def heads (al : Nat → Nat → Nat) (hl off : Nat) : List TV → List Nat
  | [] => []
  | v :: vs =>
    if isDyn v.ty then word (hl + off) ++ heads al hl (off + (enc al v).length) vs
    else enc al v ++ heads al hl off vs
/-- tail(X(1)) ... tail(X(k)): the encodings of the dynamic values. -/
def tails (al : Nat → Nat → Nat) : List TV → List Nat
  | [] => []
  | v :: vs => (if isDyn v.ty then enc al v else []) ++ tails al vs
end

end Spec

/-- A signed integer as a felt (`i128.into()`). -/
def feltI (x : Int) : Nat := if 0 ≤ x then x.toNat else (P + x).toNat

mutual
/-- The Cairo Serde felts of a value. -/
def ser : TV → List Nat
  | .uint n x => if n > 16 then [x % 2 ^ 128, x / 2 ^ 128] else [x]
  | .int n x => if n > 16 then [(x % 2 ^ 256).toNat % 2 ^ 128, (x % 2 ^ 256).toNat / 2 ^ 128] else [feltI x]
  | .bool b => [if b then 1 else 0]
  | .addr _ a => [a]
  | .fbytes n x => if n = 32 then [x % 2 ^ 128, x / 2 ^ 128] else [x]
  | .bytes bs => baSer bs
  | .arr _ vs => vs.length :: sers vs
  | .farr k _ vs => k :: sers vs
  | .tup vs => sers vs
def sers : List TV → List Nat
  | [] => []
  | v :: vs => ser v ++ sers vs
end

mutual
/-- Well-formed values: in range for their type; array elements of the
array's element type. -/
def WF : TV → Prop
  | .uint n x => 1 ≤ n ∧ n ≤ 32 ∧ x < 256 ^ n
  | .int n x => 1 ≤ n ∧ n ≤ 32 ∧ -((2 ^ (8 * n - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (8 * n - 1) : Nat) : Int)
  | .bool _ => True
  | .addr _ a => a < P
  | .fbytes n x => 1 ≤ n ∧ n ≤ 32 ∧ x < 256 ^ n
  | .bytes bs => Bytes8 bs ∧ bs.length < 2 ^ 32
  | .arr t vs => WFs vs ∧ (∀ v ∈ vs, v.ty = t) ∧ vs.length < 2 ^ 32
  | .farr k t vs => WFs vs ∧ (∀ v ∈ vs, v.ty = t) ∧ vs.length = k ∧ k < 2 ^ 32
  | .tup vs => WFs vs
def WFs : List TV → Prop
  | [] => True
  | v :: vs => WF v ∧ WFs vs
end

/-! ## The descriptor walkers (rt::abi), transcribed -/

namespace Rt

/-- `tag(d, i)` -/
def tag (d : List Nat) (i : Nat) : Nat := d.getD i 0

/-- `j = g(j)`, m times (a `while k < m` loop). -/
def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0, j => j
  | m + 1, j => iter g m (g j)

/-- The values of j along that loop. -/
def walk (g : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, j => j :: walk g m (g j)

/-- `skip(d, i)`: the index just after the type at i. -/
def skip : Nat → List Nat → Nat → Nat
  | 0, _, i => i
  | f + 1, d, i =>
    let t := tag d i
    if t = 0 ∨ t = 1 ∨ t = 4 then i + 2
    else if t = 6 then skip f d (i + 1)
    else if t = 7 then skip f d (i + 2)
    else if t = 8 then iter (skip f d) (tag d (i + 1)) (i + 2)
    else i + 1

/-- `fields(d, i, n)`: a tuple's field indices, or n copies of the element type. -/
def fields (f : Nat) (d : List Nat) (i n : Nat) : List Nat :=
  let t := tag d i
  if t = 8 then walk (skip f d) (tag d (i + 1)) (i + 2)
  else List.replicate n (if t = 6 then i + 1 else i + 2)

/-- `is_dyn(d, i)` -/
def is_dyn : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, d, i =>
    let t := tag d i
    if t = 5 ∨ t = 6 then true
    else if t = 7 then is_dyn f d (i + 2)
    else if t = 8 then (fields f d i 0).any (fun j => is_dyn f d j)
    else false

/-- `head_size(d, i)` -/
def head_size : Nat → List Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, d, i =>
    if is_dyn (f + 1) d i then 32 else
    let t := tag d i
    if t = 7 then tag d (i + 1) * head_size f d (i + 2)
    else if t = 8 then ((fields f d i 0).map (fun j => head_size f d j)).sum
    else 32

end Rt

/-! ## The walkers agree with the types -/

theorem getD_drop (d : List Nat) (i j : Nat) : (d.drop i).getD j 0 = d.getD (i + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem tag_at (d : List Nat) (i : Nat) (l r : List Nat) (h : d.drop i = l ++ r) (j : Nat) (hj : j < l.length) :
    Rt.tag d (i + j) = l.getD j 0 := by
  unfold Rt.tag
  rw [← getD_drop, h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem drop_at (d : List Nat) (i : Nat) (l m r : List Nat) (h : d.drop i = l ++ m ++ r) :
    d.drop (i + l.length) = m ++ r := by
  rw [← List.drop_drop, h, List.append_assoc, List.drop_left]

mutual
theorem desc_pos : ∀ t : Ty, 0 < (desc t).length
  | .uint _ | .int _ | .bool | .addr _ | .fbytes _ | .bytes | .arr _ | .farr _ _ | .tup _ => by simp [desc]
end

/-- Offsets of consecutive types. -/
def offs (j : Nat) : List Ty → List Nat
  | [] => []
  | t :: ts => j :: offs (j + (desc t).length) ts

theorem tag0 (d : List Nat) (i : Nat) (t : Ty) (r : List Nat) (h : d.drop i = desc t ++ r) :
    Rt.tag d i = (desc t).getD 0 0 := by
  have := tag_at d i (desc t) r h 0 (desc_pos t); simpa using this

mutual
theorem skip_eq : ∀ (t : Ty) (f : Nat) (d : List Nat) (i : Nat) (r : List Nat),
    d.drop i = desc t ++ r → (desc t).length ≤ f → Rt.skip f d i = i + (desc t).length
  | .uint n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.skip, desc] at this ⊢; simp [this]
  | .int n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.skip, desc] at this ⊢; simp [this]
  | .bool, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.skip, desc] at this ⊢; simp [this]
  | .fbytes n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.skip, desc] at this ⊢; simp [this]
  | .bytes, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.skip, desc] at this ⊢; simp [this]
  | .addr m, f + 1, d, i, r, h, _ => by
    have := tag0 d i _ r h
    by_cases hm : m = 0
    · simp [Rt.skip, desc, hm] at this ⊢; simp [this]
    · simp [Rt.skip, desc, hm] at this ⊢; simp only [this]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  | .arr t, f + 1, d, i, r, h, hf => by
    have tg := tag0 d i _ r h; simp [desc] at tg
    have h1 : d.drop (i + 1) = desc t ++ r := by
      have := drop_at d i [6] (desc t) r (by simpa [desc] using h); simpa using this
    have := skip_eq t f d (i + 1) r h1 (by simp [desc] at hf; omega)
    simp [Rt.skip, tg, this, desc]; omega
  | .farr k t, f + 1, d, i, r, h, hf => by
    have tg := tag0 d i _ r h; simp [desc] at tg
    have h1 : d.drop (i + 2) = desc t ++ r := by
      have := drop_at d i [7, k] (desc t) r (by simpa [desc] using h); simpa using this
    have := skip_eq t f d (i + 2) r h1 (by simp [desc] at hf; omega)
    simp [Rt.skip, tg, this, desc]; omega
  | .tup ts, f + 1, d, i, r, h, hf => by
    have tg := tag0 d i _ r h; simp [desc] at tg
    have tm : Rt.tag d (i + 1) = ts.length := by
      have := tag_at d i _ r h 1 (by simp [desc]); simpa [desc] using this
    have h1 : d.drop (i + 2) = descs ts ++ r := by
      have := drop_at d i [8, ts.length] (descs ts) r (by simpa [desc] using h); simpa using this
    have := skips_eq ts f d (i + 2) r h1 (by simp [desc] at hf; omega)
    simp [Rt.skip, tg, tm, this, desc]; omega
theorem skips_eq : ∀ (ts : List Ty) (f : Nat) (d : List Nat) (j : Nat) (r : List Nat),
    d.drop j = descs ts ++ r → (descs ts).length ≤ f →
    Rt.iter (Rt.skip f d) ts.length j = j + (descs ts).length ∧
    Rt.walk (Rt.skip f d) ts.length j = offs j ts
  | [], f, d, j, r, h, hf => by simp [Rt.iter, Rt.walk, offs, descs]
  | t :: ts, f, d, j, r, h, hf => by
    have h0 : d.drop j = desc t ++ (descs ts ++ r) := by simpa [descs] using h
    have e := skip_eq t f d j _ h0 (by simp [descs] at hf; omega)
    have h1 : d.drop (j + (desc t).length) = descs ts ++ r := drop_at d j _ _ r (by simpa [descs] using h)
    obtain ⟨a, b⟩ := skips_eq ts f d _ r h1 (by simp [descs] at hf; omega)
    simp only [List.length_cons, Rt.iter, Rt.walk, offs, e, a, b, descs, List.length_append]
    constructor <;> first | omega | rfl | trivial
end

theorem tup_at (d : List Nat) (i : Nat) (ts : List Ty) (r : List Nat) (h : d.drop i = desc (.tup ts) ++ r) :
    Rt.tag d i = 8 ∧ Rt.tag d (i + 1) = ts.length ∧ d.drop (i + 2) = descs ts ++ r := by
  refine ⟨by have := tag0 d i _ r h; simpa [desc] using this,
    by have := tag_at d i _ r h 1 (by simp [desc]); simpa [desc] using this, ?_⟩
  have := drop_at d i [8, ts.length] (descs ts) r (by simpa [desc] using h); simpa using this

theorem arr_at (d : List Nat) (i : Nat) (t : Ty) (r : List Nat) (h : d.drop i = desc (.arr t) ++ r) :
    Rt.tag d i = 6 ∧ d.drop (i + 1) = desc t ++ r := by
  refine ⟨by have := tag0 d i _ r h; simpa [desc] using this, ?_⟩
  have := drop_at d i [6] (desc t) r (by simpa [desc] using h); simpa using this

theorem farr_at (d : List Nat) (i : Nat) (k : Nat) (t : Ty) (r : List Nat) (h : d.drop i = desc (.farr k t) ++ r) :
    Rt.tag d i = 7 ∧ Rt.tag d (i + 1) = k ∧ d.drop (i + 2) = desc t ++ r := by
  refine ⟨by have := tag0 d i _ r h; simpa [desc] using this,
    by have := tag_at d i _ r h 1 (by simp [desc]); simpa [desc] using this, ?_⟩
  have := drop_at d i [7, k] (desc t) r (by simpa [desc] using h); simpa using this

theorem fields_tup (f : Nat) (d : List Nat) (i n : Nat) (ts : List Ty) (r : List Nat)
    (h : d.drop i = desc (.tup ts) ++ r) (hf : (descs ts).length ≤ f) :
    Rt.fields f d i n = offs (i + 2) ts := by
  obtain ⟨a, b, c⟩ := tup_at d i ts r h
  unfold Rt.fields
  simp only [a, b, ↓reduceIte]
  exact (skips_eq ts f d (i + 2) r c hf).2

theorem fields_arr (f : Nat) (d : List Nat) (i n : Nat) (t : Ty) (r : List Nat)
    (h : d.drop i = desc (.arr t) ++ r) : Rt.fields f d i n = List.replicate n (i + 1) := by
  obtain ⟨a, _⟩ := arr_at d i t r h
  simp [Rt.fields, a]

theorem fields_farr (f : Nat) (d : List Nat) (i n k : Nat) (t : Ty) (r : List Nat)
    (h : d.drop i = desc (.farr k t) ++ r) : Rt.fields f d i n = List.replicate n (i + 2) := by
  obtain ⟨a, _⟩ := farr_at d i k t r h
  simp [Rt.fields, a]

theorem descs_le (ts : List Ty) (t : Ty) (h : t ∈ ts) : (desc t).length ≤ (descs ts).length := by
  induction ts with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [descs, List.length_append]
    rcases h with h | h
    · subst h; omega
    · have := ih h; omega

mutual
theorem is_dyn_eq : ∀ (t : Ty) (f : Nat) (d : List Nat) (i : Nat) (r : List Nat),
    d.drop i = desc t ++ r → (desc t).length ≤ f → Rt.is_dyn f d i = isDyn t
  | .uint n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.is_dyn, desc, isDyn] at this ⊢; simp [this]
  | .int n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.is_dyn, desc, isDyn] at this ⊢; simp [this]
  | .bool, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.is_dyn, desc, isDyn] at this ⊢; simp [this]
  | .fbytes n, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.is_dyn, desc, isDyn] at this ⊢; simp [this]
  | .bytes, f + 1, d, i, r, h, _ => by have := tag0 d i _ r h; simp [Rt.is_dyn, desc, isDyn] at this ⊢; simp [this]
  | .addr m, f + 1, d, i, r, h, _ => by
    have := tag0 d i _ r h
    by_cases hm : m = 0
    · simp [Rt.is_dyn, desc, hm, isDyn] at this ⊢; simp [this]
    · simp [Rt.is_dyn, desc, hm, isDyn] at this ⊢; simp only [this]; split <;> (try split) <;> (try split) <;> omega
  | .arr t, f + 1, d, i, r, h, _ => by
    obtain ⟨a, _⟩ := arr_at d i t r h; simp [Rt.is_dyn, a, isDyn]
  | .farr k t, f + 1, d, i, r, h, hf => by
    obtain ⟨a, _, c⟩ := farr_at d i k t r h
    have := is_dyn_eq t f d (i + 2) r c (by simp [desc] at hf; omega)
    simp [Rt.is_dyn, a, isDyn, this]
  | .tup ts, f + 1, d, i, r, h, hf => by
    obtain ⟨a, _, c⟩ := tup_at d i ts r h
    have hf' : (descs ts).length ≤ f := by simp [desc] at hf; omega
    rw [Rt.is_dyn]
    simp only [a, show ¬ ((8 : Nat) = 5 ∨ (8 : Nat) = 6) by decide, show ¬ ((8 : Nat) = 7) by decide, ↓reduceIte]
    rw [fields_tup f d i 0 ts r h hf', isDyn, anyDyn_eq ts f d (i + 2) r c hf']
theorem anyDyn_eq : ∀ (ts : List Ty) (f : Nat) (d : List Nat) (j : Nat) (r : List Nat),
    d.drop j = descs ts ++ r → (descs ts).length ≤ f → (offs j ts).any (fun x => Rt.is_dyn f d x) = anyDyn ts
  | [], _, _, _, _, _, _ => by simp [offs, anyDyn]
  | t :: ts, f, d, j, r, h, hf => by
    have h0 : d.drop j = desc t ++ (descs ts ++ r) := by simpa [descs] using h
    have h1 : d.drop (j + (desc t).length) = descs ts ++ r := drop_at d j _ _ r (by simpa [descs] using h)
    have hl : (desc t).length ≤ f := by simp [descs] at hf; omega
    have hl' : (descs ts).length ≤ f := by simp [descs] at hf; omega
    simp only [offs, List.any_cons, anyDyn, is_dyn_eq t f d j _ h0 hl, anyDyn_eq ts f d _ r h1 hl']
end

mutual
theorem head_size_eq : ∀ (t : Ty) (f : Nat) (d : List Nat) (i : Nat) (r : List Nat),
    d.drop i = desc t ++ r → (desc t).length ≤ f → Rt.head_size f d i = headSize t
  | .uint n, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; have := tag0 d i _ r h; simp [desc, isDyn, headSize] at this ⊢; simp [this]
  | .int n, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; have := tag0 d i _ r h; simp [desc, isDyn, headSize] at this ⊢; simp [this]
  | .bool, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; have := tag0 d i _ r h; simp [desc, isDyn, headSize] at this ⊢; simp [this]
  | .fbytes n, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; have := tag0 d i _ r h; simp [desc, isDyn, headSize] at this ⊢; simp [this]
  | .bytes, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; simp [isDyn, headSize]
  | .addr m, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; have := tag0 d i _ r h
    by_cases hm : m = 0
    · simp [desc, hm, isDyn, headSize] at this ⊢; simp [this]
    · simp [desc, hm, isDyn, headSize] at this ⊢; simp only [this]; split <;> (try split) <;> omega
  | .arr t, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]; simp [isDyn, headSize]
  | .farr k t, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]
    obtain ⟨a, b, c⟩ := farr_at d i k t r h
    have hf' : (desc t).length ≤ f := by simp [desc] at hf; omega
    by_cases dy : isDyn t
    · simp [isDyn, headSize, dy]
    · simp only [isDyn, dy, Bool.false_eq_true, ↓reduceIte, headSize, a, b]
      rw [head_size_eq t f d (i + 2) r c hf']
  | .tup ts, f + 1, d, i, r, h, hf => by
    rw [Rt.head_size, is_dyn_eq _ _ d i r h hf]
    obtain ⟨a, _, c⟩ := tup_at d i ts r h
    have hf' : (descs ts).length ≤ f := by simp [desc] at hf; omega
    by_cases dy : anyDyn ts
    · simp [isDyn, headSize, dy]
    · simp only [isDyn, dy, Bool.false_eq_true, ↓reduceIte, headSize, a, show (8 : Nat) ≠ 7 by decide]
      rw [fields_tup f d i 0 ts r h hf', sumHead_eq ts f d (i + 2) r c hf']
theorem sumHead_eq : ∀ (ts : List Ty) (f : Nat) (d : List Nat) (j : Nat) (r : List Nat),
    d.drop j = descs ts ++ r → (descs ts).length ≤ f → ((offs j ts).map (fun x => Rt.head_size f d x)).sum = sumHead ts
  | [], _, _, _, _, _, _ => by simp [offs, sumHead]
  | t :: ts, f, d, j, r, h, hf => by
    have h0 : d.drop j = desc t ++ (descs ts ++ r) := by simpa [descs] using h
    have h1 : d.drop (j + (desc t).length) = descs ts ++ r := drop_at d j _ _ r (by simpa [descs] using h)
    have hl : (desc t).length ≤ f := by simp [descs] at hf; omega
    have hl' : (descs ts).length ≤ f := by simp [descs] at hf; omega
    simp only [offs, List.map_cons, List.sum_cons, sumHead, head_size_eq t f d j _ h0 hl, sumHead_eq ts f d _ r h1 hl']
end

/-! ## The encoder (rt::abi `encode`, `encode_tuple`), transcribed -/

namespace Rt

/-- `next(ref s)`: pop a felt (panics, `none`, when s is empty). -/
def next (s : List Nat) : Option (Nat × List Nat) :=
  match s with
  | [] => none
  | x :: s => some (x, s)

/-- A felt converted to u128 / u32 (`try_into().expect(..)`). -/
def nextU128 (s : List Nat) : Option (Nat × List Nat) :=
  match next s with
  | some (x, s) => if x < 2 ^ 128 then some (x, s) else none
  | none => none

def nextU32 (s : List Nat) : Option (Nat × List Nat) :=
  match next s with
  | some (x, s) => if x < 2 ^ 32 then some (x, s) else none
  | none => none

/-- `next_u256`: low, then high. -/
def nextU256 (s : List Nat) : Option (Nat × List Nat) :=
  match nextU128 s with
  | some (lo, s) => match nextU128 s with
    | some (hi, s) => some (hi * 2 ^ 128 + lo, s)
    | none => none
  | none => none

/-- A felt converted to i128: the felt read as a signed number in (-P/2, P/2)
must lie in [-2^127, 2^127). -/
def nextI128 (s : List Nat) : Option (Int × List Nat) :=
  match next s with
  | some (x, s) =>
    if x < 2 ^ 127 then some ((x : Int), s)
    else if P - 2 ^ 127 ≤ x ∧ x < P then some ((x : Int) - P, s) else none
  | none => none

/-- n felts, each below `bound`. -/
def takeN (bound : Nat) : Nat → List Nat → Option (List Nat × List Nat)
  | 0, s => some ([], s)
  | n + 1, s => match next s with
    | some (x, s) => if x < bound then
        (match takeN bound n s with
         | some (xs, s) => some (x :: xs, s)
         | none => none)
      else none
    | none => none

/-- `Serde::<ByteArray>::deserialize` (corelib's derived struct Serde:
`data: Array<bytes31>` as [n, words...], `pending_word`, `pending_word_len`),
as the bytes of the ByteArray: each word's 31 bytes, then `pending_word_len`
bytes of the pending word. -/
def deserBA (s : List Nat) : Option (List Nat × List Nat) :=
  match nextU32 s with
  | some (n, s) => match takeN (2 ^ 248) n s with
    | some (ws, s) => match next s with
      | some (pw, s) => match nextU32 s with
        | some (pl, s) => if pl ≤ 30 then some (ws.flatMap (bytesBE 31) ++ bytesBE pl pw, s) else none
        | none => none
      | none => none
    | none => none
  | none => none

mutual
/-- `encode(ref b, d, i, ref s)`. `al m a` is `alias_of_mode(a, m)`. -/
def encode (al : Nat → Nat → Nat) : Nat → Buf → List Nat → Nat → List Nat → Option (Buf × List Nat)
  | 0, _, _, _, _ => none
  | f + 1, b, d, i, s =>
    let t := tag d i
    if t = 0 ∨ t = 1 then
      let n := tag d (i + 1)
      if n > 16 then (nextU256 s).map (fun p => (put_u256 b p.1, p.2))
      else if t = 0 then (nextU128 s).map (fun p => (put_u256 b p.1, p.2))
      else (nextI128 s).map (fun p => (put_i128 b p.1, p.2))
    else if t = 2 then (next s).map (fun p => (put_bool b (p.1 != 0), p.2))
    else if t = 3 ∨ t > 8 then
      let mode := if t = 3 then 0 else t - 8
      (next s).map (fun p => (put_u256 b (al mode p.1), p.2))
    else if t = 4 then
      let n := tag d (i + 1)
      if n = 32 then (nextU256 s).map (fun p => (put_u256 b p.1, p.2))
      else (next s).map (fun p => (put_bytes_n b p.1 n, p.2))
    else if t = 5 then (deserBA s).map (fun p => (put_byte_array b p.1, p.2))
    else if t = 6 then
      match nextU32 s with
      | some (n, s) =>
        let fs := fields f d i n
        (loop al f ((fs.map (fun j => head_size f d j)).sum) (put_u256 b n) buf d fs s).map
          (fun r => (append r.1 r.2.1, r.2.2))
      | none => none
    else if t = 7 then
      let k := tag d (i + 1)
      match nextU32 s with
      | some (n, s) =>
        if n = k then
          let fs := fields f d i k
          (loop al f ((fs.map (fun j => head_size f d j)).sum) b buf d fs s).map
            (fun r => (append r.1 r.2.1, r.2.2))
        else none
      | none => none
    else
      let fs := fields f d i 0
      (loop al f ((fs.map (fun j => head_size f d j)).sum) b buf d fs s).map
        (fun r => (append r.1 r.2.1, r.2.2))
termination_by f _ _ _ _ => (f, 0, 0)
/-- The loop of `encode_tuple`: heads into b, tails into `tail`. -/
def loop (al : Nat → Nat → Nat) (f : Nat) (head : Nat) (b tail : Buf) (d : List Nat) :
    List Nat → List Nat → Option (Buf × Buf × List Nat)
  | [], s => some (b, tail, s)
  | j :: fs, s =>
    if is_dyn f d j then
      let b := put_offset b head tail
      match encode al f buf d j s with
      | some (x, s) => loop al f head b (append tail x) d fs s
      | none => none
    else
      match encode al f b d j s with
      | some (b, s) => loop al f head b tail d fs s
      | none => none
termination_by fs _ => (f, 1, fs.length)
end

end Rt

/-! ## Reading Serde felts -/

theorem nextU128_ok (x : Nat) (s : List Nat) (h : x < 2 ^ 128) : Rt.nextU128 (x :: s) = some (x, s) := by
  simp [Rt.nextU128, Rt.next, h]

theorem nextU32_ok (x : Nat) (s : List Nat) (h : x < 2 ^ 32) : Rt.nextU32 (x :: s) = some (x, s) := by
  simp [Rt.nextU32, Rt.next, h]

theorem nextU256_ok (w : Nat) (s : List Nat) (h : w < 2 ^ 256) :
    Rt.nextU256 ([w % 2 ^ 128, w / 2 ^ 128] ++ s) = some (w, s) := by
  have h1 : w % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have h2 : w / 2 ^ 128 < 2 ^ 128 := by omega
  simp only [List.cons_append, List.nil_append, Rt.nextU256, nextU128_ok _ _ h1, nextU128_ok _ _ h2]
  congr 2; omega

theorem nextI128_ok (x : Int) (s : List Nat) (lo : -(2 ^ 127) ≤ x) (hi : x < 2 ^ 127) :
    Rt.nextI128 (feltI x :: s) = some (x, s) := by
  unfold Rt.nextI128 feltI Rt.next
  simp only
  split
  · rename_i pos
    have : x.toNat < 2 ^ 127 := by omega
    simp [this]; omega
  · rename_i neg
    have a : ¬ (P + x).toNat < 2 ^ 127 := by unfold P; omega
    have b : P - 2 ^ 127 ≤ (P + x).toNat ∧ (P + x).toNat < P := by unfold P; omega
    simp only [a, b, ↓reduceIte, and_self, Option.some.injEq, Prod.mk.injEq, and_true]
    unfold P; omega

theorem takeN_ok (bound : Nat) (ws s : List Nat) (h : ∀ w ∈ ws, w < bound) :
    Rt.takeN bound ws.length (ws ++ s) = some (ws, s) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (by simp)
    simp [Rt.takeN, Rt.next, hw, ih (fun x hx => h x (by simp [hx]))]

theorem deserBA_ok (bs s : List Nat) (h : Bytes8 bs) (hl : bs.length < 2 ^ 32) :
    Rt.deserBA (baSer bs ++ s) = some (bs, s) := by
  obtain ⟨wl, wf, wb⟩ := baWords_spec _ bs rfl h
  have pl : (baPending bs).length = bs.length % 31 := by simp [baPending]; omega
  have pb : Bytes8 (baPending bs) := bytes8_drop bs h _
  have wb' : ∀ w ∈ baWords bs, w < 2 ^ 248 := fun w hw => by
    have := wb w hw; rw [show (2 : Nat) ^ 248 = 256 ^ 31 by decide]; exact this
  unfold Rt.deserBA baSer
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [nextU32_ok _ _ (by omega), ← wl]
  dsimp only
  rw [takeN_ok _ _ _ wb']
  simp only [Rt.next, List.cons_append, List.nil_append]
  rw [nextU32_ok _ _ (by omega)]
  dsimp only
  simp only [pl, show bs.length % 31 ≤ 30 by omega, ↓reduceIte, wf, Option.some.injEq, Prod.mk.injEq, and_true]
  rw [← pl, bytesBE_beVal _ pb]
  exact List.take_append_drop _ _

/-! ## Lengths of the encoding -/

theorem word_len (x : Nat) : (word x).length = 32 := bytesBE_length _ _

theorem tys_const (vs : List TV) (t : Ty) (h : ∀ v ∈ vs, v.ty = t) : TV.tys vs = List.replicate vs.length t := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [TV.tys, List.length_cons, List.replicate_succ, h v (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumHead_rep (n : Nat) (t : Ty) : sumHead (List.replicate n t) = n * headSize t := by
  induction n with
  | zero => simp [sumHead]
  | succ n ih => simp only [List.replicate_succ, sumHead, ih, Nat.succ_mul]; omega

theorem anyDyn_rep (n : Nat) (t : Ty) (h : isDyn t = false) : anyDyn (List.replicate n t) = false := by
  induction n with
  | zero => simp [anyDyn]
  | succ n ih => simp [List.replicate_succ, anyDyn, ih, h]

theorem tails_nil (al : Nat → Nat → Nat) (vs : List TV) (h : anyDyn (TV.tys vs) = false) : Spec.tails al vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [TV.tys, anyDyn, Bool.or_eq_false_iff] at h
    simp [Spec.tails, h.1, ih h.2]

mutual
theorem enc_static_len (al : Nat → Nat → Nat) : ∀ v : TV, WF v → isDyn v.ty = false →
    (Spec.enc al v).length = headSize v.ty
  | .uint _ _, _, _ => by simp [Spec.enc, word_len, TV.ty, headSize]
  | .int _ _, _, _ => by simp [Spec.enc, word_len, TV.ty, headSize]
  | .bool _, _, _ => by simp [Spec.enc, word_len, TV.ty, headSize]
  | .addr _ _, _, _ => by simp [Spec.enc, word_len, TV.ty, headSize]
  | .fbytes n x, hw, _ => by
    simp only [WF] at hw
    simp only [Spec.enc, TV.ty, headSize]
    split
    · exact word_len _
    · simp [bytesBE_length]; omega
  | .bytes _, _, hd => by simp [TV.ty, isDyn] at hd
  | .arr _ _, _, hd => by simp [TV.ty, isDyn] at hd
  | .farr k t vs, hw, hd => by
    simp only [WF] at hw
    obtain ⟨ws, ht, hk, _⟩ := hw
    simp only [TV.ty, isDyn] at hd
    have e := tys_const vs t ht
    simp only [Spec.enc, TV.ty, headSize, hd, Bool.false_eq_true, ↓reduceIte, List.length_append,
      heads_len al vs ws, tails_nil al vs (by rw [e]; exact anyDyn_rep _ _ hd), e, sumHead_rep, hk]
    simp
  | .tup vs, hw, hd => by
    simp only [WF] at hw
    simp only [TV.ty, isDyn] at hd
    simp [Spec.enc, TV.ty, headSize, hd, heads_len al vs hw, tails_nil al vs hd]
theorem heads_len (al : Nat → Nat → Nat) : ∀ vs : List TV, WFs vs → ∀ hl off,
    (Spec.heads al hl off vs).length = sumHead (TV.tys vs)
  | [], _, _, _ => by simp [Spec.heads, TV.tys, sumHead]
  | v :: vs, hw, hl, off => by
    simp only [WFs] at hw
    simp only [Spec.heads, TV.tys, sumHead]
    split
    · rename_i hd
      simp only [List.length_append, word_len, heads_len al vs hw.2]
      have : headSize v.ty = 32 := by
        cases v <;> simp_all [TV.ty, isDyn, headSize]
      omega
    · rename_i hd
      simp only [List.length_append, heads_len al vs hw.2, enc_static_len al v hw.1 (by simpa using hd)]
end

/-! ## The encoder writes the Solidity ABI encoding -/

/-- Field index list `fs` points at the types of `vs`, each within the fuel. -/
def Pts (d : List Nat) (f : Nat) : List Nat → List TV → Prop
  | [], [] => True
  | j :: fs, v :: vs => (∃ r, d.drop j = desc v.ty ++ r) ∧ (desc v.ty).length ≤ f ∧ Pts d f fs vs
  | _, _ => False

theorem pts_offs (d : List Nat) (f : Nat) : ∀ (vs : List TV) (j : Nat) (r : List Nat),
    d.drop j = descs (TV.tys vs) ++ r → (descs (TV.tys vs)).length ≤ f → Pts d f (offs j (TV.tys vs)) vs
  | [], _, _, _, _ => by simp [TV.tys, offs, Pts]
  | v :: vs, j, r, h, hf => by
    simp only [TV.tys, descs, List.length_append] at h hf
    simp only [TV.tys, offs, Pts]
    refine ⟨⟨_, by simpa using h⟩, by omega, ?_⟩
    exact pts_offs d f vs _ r (drop_at d j _ _ r h) (by omega)

theorem pts_rep (d : List Nat) (f e : Nat) (t : Ty) (r : List Nat) (h : d.drop e = desc t ++ r) (hf : (desc t).length ≤ f) :
    ∀ (vs : List TV), (∀ v ∈ vs, v.ty = t) → Pts d f (List.replicate vs.length e) vs
  | [], _ => by simp [Pts]
  | v :: vs, ht => by
    simp only [List.length_cons, List.replicate_succ, Pts, ht v (by simp)]
    exact ⟨⟨r, h⟩, hf, pts_rep d f e t r h hf vs (fun x hx => ht x (by simp [hx]))⟩

theorem pts_sum (d : List Nat) (f : Nat) : ∀ (fs : List Nat) (vs : List TV), Pts d f fs vs →
    (fs.map (fun j => Rt.head_size f d j)).sum = sumHead (TV.tys vs)
  | [], [], _ => by simp [TV.tys, sumHead]
  | j :: fs, v :: vs, ⟨⟨r, h⟩, hf, hp⟩ => by
    simp only [List.map_cons, List.sum_cons, TV.tys, sumHead, head_size_eq _ f d j r h hf, pts_sum d f fs vs hp]
  | [], _ :: _, h => by simp [Pts] at h
  | _ :: _, [], h => by simp [Pts] at h

theorem tags2 (d : List Nat) (i a b : Nat) (r : List Nat) (h : d.drop i = [a, b] ++ r) :
    Rt.tag d i = a ∧ Rt.tag d (i + 1) = b := by
  have h0 := tag_at d i [a, b] r h 0 (by simp)
  have h1 := tag_at d i [a, b] r h 1 (by simp)
  simp at h0 h1; exact ⟨h0, h1⟩

theorem tag1 (d : List Nat) (i a : Nat) (r : List Nat) (h : d.drop i = [a] ++ r) : Rt.tag d i = a := by
  have h0 := tag_at d i [a] r h 0 (by simp); simpa using h0

theorem buf_inv : Inv Rt.buf := ⟨by simp [Rt.buf], by simp [Rt.buf], by simp [Rt.buf]⟩

theorem buf_bytes : Rt.buf.bytes = [] := by simp [Rt.buf, Buf.bytes, CreateProof.bytesBE]

theorem sers_cons (v : TV) (vs : List TV) (s : List Nat) : sers (v :: vs) ++ s = ser v ++ (sers vs ++ s) := by
  simp [sers]

/-- The tuple step shared by T[], T[k] and tuples: heads, then tails. -/
theorem tuple_step (al : Nat → Nat → Nat) (vs : List TV) (hw : WFs vs) (f : Nat) (d fs : List Nat) (b : Buf) (s : List Nat)
    (hb : Inv b) (hp : Pts d f fs vs)
    (hlen : (Spec.heads al (sumHead (TV.tys vs)) 0 vs ++ Spec.tails al vs).length < 2 ^ 32)
    (lp : ∀ hl off (b tail : Buf), Inv b → Inv tail → tail.bytes.length = off → sumHead (TV.tys vs) ≤ hl →
      hl + off + (Spec.tails al vs).length < 2 ^ 32 →
      ∃ b' tail', Rt.loop al f hl b tail d fs (sers vs ++ s) = some (b', tail', s) ∧ Inv b' ∧ Inv tail' ∧
        b'.bytes = b.bytes ++ Spec.heads al hl off vs ∧ tail'.bytes = tail.bytes ++ Spec.tails al vs) :
    ∃ b', (Rt.loop al f ((fs.map (fun j => Rt.head_size f d j)).sum) b Rt.buf d fs (sers vs ++ s)).map
        (fun r => (Rt.append r.1 r.2.1, r.2.2)) = some (b', s) ∧ Inv b' ∧
      b'.bytes = b.bytes ++ (Spec.heads al (sumHead (TV.tys vs)) 0 vs ++ Spec.tails al vs) := by
  rw [pts_sum d f fs vs hp]
  have hh := heads_len al vs hw (sumHead (TV.tys vs)) 0
  simp only [List.length_append, hh] at hlen
  obtain ⟨b', t', e, i1, i2, e1, e2⟩ := lp _ 0 b Rt.buf hb buf_inv (by simp [buf_bytes]) (Nat.le_refl _) (by omega)
  obtain ⟨i3, e3⟩ := append_spec b' t' i1 i2
  refine ⟨_, by rw [e]; rfl, i3, ?_⟩
  rw [e3, e1, e2, buf_bytes, List.nil_append, List.append_assoc]

mutual
theorem encode_ok (al : Nat → Nat → Nat) (hal : ∀ m a, al m a < 2 ^ 256) : ∀ v : TV, WF v →
    ∀ (f : Nat) (d : List Nat) (i : Nat) (r : List Nat) (b : Buf) (s : List Nat),
    d.drop i = desc v.ty ++ r → (desc v.ty).length ≤ f → Inv b → (Spec.enc al v).length < 2 ^ 32 →
    ∃ b', Rt.encode al f b d i (ser v ++ s) = some (b', s) ∧ Inv b' ∧ b'.bytes = b.bytes ++ Spec.enc al v
  | .uint n x, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 0 n r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    simp only [t0, t1, true_or, ↓reduceIte, ser, Spec.enc]
    by_cases big : n > 16
    · simp only [big, ↓reduceIte]
      have hx : x < 2 ^ 256 := by
        calc x < 256 ^ n := hw.2.2
          _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) hw.2.1
          _ = 2 ^ 256 := by decide
      rw [nextU256_ok _ _ hx]
      obtain ⟨i1, e1⟩ := put_u256_spec b hb x hx
      exact ⟨_, rfl, i1, e1⟩
    · simp only [big, ↓reduceIte]
      have hx : x < 2 ^ 128 := by
        calc x < 256 ^ n := hw.2.2
          _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 128 := by decide
      rw [List.cons_append, List.nil_append, nextU128_ok _ _ hx]
      obtain ⟨i1, e1⟩ := put_u256_spec b hb x (by omega)
      exact ⟨_, rfl, i1, e1⟩
  | .int n x, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 1 n r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    simp only [t0, t1, or_true, ↓reduceIte, ser, Spec.enc, show (1 : Nat) ≠ 0 by decide]
    by_cases big : n > 16
    · simp only [big, ↓reduceIte]
      have hw' : (x % 2 ^ 256).toNat < 2 ^ 256 := by omega
      rw [nextU256_ok _ _ hw']
      obtain ⟨i1, e1⟩ := put_u256_spec b hb _ hw'
      exact ⟨_, rfl, i1, e1⟩
    · simp only [big, ↓reduceIte]
      have p : 2 ^ (8 * n - 1) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
      have p' : ((2 ^ (8 * n - 1) : Nat) : Int) ≤ ((2 ^ 127 : Nat) : Int) := Int.ofNat_le.mpr p
      rw [Int.natCast_pow 2 127] at p'
      have lo : -(2 ^ 127 : Int) ≤ x := by omega
      have hi : x < (2 ^ 127 : Int) := by omega
      rw [List.cons_append, List.nil_append, nextI128_ok _ _ lo hi]
      obtain ⟨i1, e1⟩ := put_i128_spec b hb x lo hi
      exact ⟨_, rfl, i1, e1⟩
  | .bool v, _, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    have t0 := tag1 d i 2 r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    simp only [t0, ↓reduceIte, ser, Spec.enc, List.cons_append, List.nil_append, Rt.next, Option.map_some,
      show ¬ ((2 : Nat) = 0 ∨ (2 : Nat) = 1) by decide]
    obtain ⟨i1, e1⟩ := put_u256_spec b hb (if v then 1 else 0) (by split <;> decide)
    refine ⟨_, rfl, ?_⟩
    unfold Rt.put_bool
    cases v <;> simpa using ⟨i1, e1⟩
  | .addr m a, _, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    have t0 := tag1 d i _ r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    obtain ⟨i1, e1⟩ := put_u256_spec b hb (al m a) (hal m a)
    by_cases m0 : m = 0
    · subst m0
      simp only [t0, ↓reduceIte, ser, Spec.enc, List.cons_append, List.nil_append, Rt.next, Option.map_some,
        show ¬ ((3 : Nat) = 0 ∨ (3 : Nat) = 1) by decide, show (3 : Nat) ≠ 2 by decide, true_or]
      exact ⟨_, rfl, i1, e1⟩
    · simp only [t0, m0, ↓reduceIte, ser, Spec.enc, List.cons_append, List.nil_append, Rt.next, Option.map_some,
        show ¬ (8 + m = 0 ∨ 8 + m = 1) by omega, show 8 + m ≠ 2 by omega, show 8 + m ≠ 3 by omega,
        show 8 + m > 8 by omega, or_true, show 8 + m - 8 = m by omega]
      exact ⟨_, rfl, i1, e1⟩
  | .fbytes n x, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨t0, t1⟩ := tags2 d i 4 n r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    simp only [t0, t1, ↓reduceIte, ser, Spec.enc, show ¬ ((4 : Nat) = 0 ∨ (4 : Nat) = 1) by decide,
      show (4 : Nat) ≠ 2 by decide, show ¬ ((4 : Nat) = 3 ∨ (4 : Nat) > 8) by decide]
    by_cases n32 : n = 32
    · subst n32
      simp only [↓reduceIte]
      have hx : x < 2 ^ 256 := by have := hw.2.2; simpa using this
      rw [nextU256_ok _ _ hx]
      obtain ⟨i1, e1⟩ := put_u256_spec b hb x hx
      exact ⟨_, rfl, i1, e1⟩
    · simp only [n32, ↓reduceIte, List.cons_append, List.nil_append, Rt.next, Option.map_some]
      obtain ⟨i1, e1⟩ := put_bytes_n_spec b hb x n hw.1 (by omega) hw.2.2
      exact ⟨_, rfl, i1, by rw [e1, List.append_assoc]⟩
  | .bytes bs, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    have t0 := tag1 d i 5 r (by simpa [TV.ty, desc] using h)
    rw [Rt.encode]
    simp only [t0, ↓reduceIte, ser, Spec.enc, show ¬ ((5 : Nat) = 0 ∨ (5 : Nat) = 1) by decide,
      show (5 : Nat) ≠ 2 by decide, show ¬ ((5 : Nat) = 3 ∨ (5 : Nat) > 8) by decide, show (5 : Nat) ≠ 4 by decide]
    rw [deserBA_ok _ _ hw.1 hw.2]
    obtain ⟨i1, e1⟩ := put_byte_array_spec b hb bs hw.1 (by omega)
    exact ⟨_, rfl, i1, by rw [e1]; simp [word, padLen]⟩
  | .arr t vs, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨ws, ht, hn⟩ := hw
    obtain ⟨t0, h1⟩ := arr_at d i t r (by simpa [TV.ty] using h)
    have hf' : (desc t).length ≤ f := by simp [TV.ty, desc] at hf; omega
    rw [Rt.encode]
    simp only [t0, ↓reduceIte, ser, Spec.enc, show ¬ ((6 : Nat) = 0 ∨ (6 : Nat) = 1) by decide,
      show (6 : Nat) ≠ 2 by decide, show ¬ ((6 : Nat) = 3 ∨ (6 : Nat) > 8) by decide, show (6 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 5 by decide, List.cons_append, nextU32_ok _ _ hn]
    rw [fields_arr f d i vs.length t r (by simpa [TV.ty] using h)]
    obtain ⟨i1, e1⟩ := put_u256_spec b hb vs.length (by omega)
    have hp := pts_rep d f (i + 1) t r h1 hf' vs ht
    simp only [Spec.enc, List.length_append, word_len] at hl
    obtain ⟨b', e, i2, e2⟩ := tuple_step al vs ws f d _ _ s i1 hp (by simp; omega)
      (fun hl off b tail hb ht ho hs hbd => loop_ok al hal vs ws f d _ hl off b tail s hp hb ht ho hs hbd)
    exact ⟨b', e, i2, by rw [e2, e1, List.append_assoc]; rfl⟩
  | .farr k t vs, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨ws, ht, hk, hk32⟩ := hw
    obtain ⟨t0, t1, h1⟩ := farr_at d i k t r (by simpa [TV.ty] using h)
    have hf' : (desc t).length ≤ f := by simp [TV.ty, desc] at hf; omega
    rw [Rt.encode]
    simp only [t0, t1, ↓reduceIte, ser, Spec.enc, show ¬ ((7 : Nat) = 0 ∨ (7 : Nat) = 1) by decide,
      show (7 : Nat) ≠ 2 by decide, show ¬ ((7 : Nat) = 3 ∨ (7 : Nat) > 8) by decide, show (7 : Nat) ≠ 4 by decide,
      show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, List.cons_append, nextU32_ok _ _ hk32]
    rw [fields_farr f d i k k t r (by simpa [TV.ty] using h)]
    have hp := pts_rep d f (i + 2) t r h1 hf' vs ht
    rw [hk] at hp
    exact tuple_step al vs ws f d _ b s hb hp (by simpa [Spec.enc] using hl)
      (fun hl off b tail hb ht ho hs hbd => loop_ok al hal vs ws f d _ hl off b tail s hp hb ht ho hs hbd)
  | .tup vs, hw, f + 1, d, i, r, b, s, h, hf, hb, hl => by
    simp only [WF] at hw
    obtain ⟨t0, _, h1⟩ := tup_at d i (TV.tys vs) r (by simpa [TV.ty] using h)
    have hf' : (descs (TV.tys vs)).length ≤ f := by simp [TV.ty, desc] at hf; omega
    rw [Rt.encode]
    simp only [t0, ↓reduceIte, ser, Spec.enc, show ¬ ((8 : Nat) = 0 ∨ (8 : Nat) = 1) by decide,
      show (8 : Nat) ≠ 2 by decide, show ¬ ((8 : Nat) = 3 ∨ (8 : Nat) > 8) by decide, show (8 : Nat) ≠ 4 by decide,
      show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide]
    rw [fields_tup f d i 0 (TV.tys vs) r (by simpa [TV.ty] using h) hf']
    have hp := pts_offs d f vs (i + 2) r h1 hf'
    exact tuple_step al vs hw f d _ b s hb hp (by simpa [Spec.enc] using hl)
      (fun hl off b tail hb ht ho hs hbd => loop_ok al hal vs hw f d _ hl off b tail s hp hb ht ho hs hbd)
  | v, _, 0, _, _, _, _, _, _, hf, _, _ => by have := desc_pos v.ty; omega
theorem loop_ok (al : Nat → Nat → Nat) (hal : ∀ m a, al m a < 2 ^ 256) : ∀ vs : List TV, WFs vs →
    ∀ (f : Nat) (d fs : List Nat) (hl off : Nat) (b tail : Buf) (s : List Nat),
    Pts d f fs vs → Inv b → Inv tail → tail.bytes.length = off → sumHead (TV.tys vs) ≤ hl →
    hl + off + (Spec.tails al vs).length < 2 ^ 32 →
    ∃ b' tail', Rt.loop al f hl b tail d fs (sers vs ++ s) = some (b', tail', s) ∧ Inv b' ∧ Inv tail' ∧
      b'.bytes = b.bytes ++ Spec.heads al hl off vs ∧ tail'.bytes = tail.bytes ++ Spec.tails al vs
  | [], _, f, d, [], hl, off, b, tail, s, _, hb, ht, _, _, _ => by
    refine ⟨b, tail, ?_, hb, ht, by simp [Spec.heads], by simp [Spec.tails]⟩
    simp [sers, Rt.loop]
  | v :: vs, hw, f, d, j :: fs, hl, off, b, tail, s, ⟨⟨r, h⟩, hf, hp⟩, hb, ht, hoff, hsum, hbd => by
    simp only [WFs] at hw
    simp only [TV.tys, sumHead] at hsum
    rw [sers_cons, Rt.loop, is_dyn_eq _ f d j r h hf]
    by_cases dy : isDyn v.ty
    · simp only [dy, ↓reduceIte]
      simp only [Spec.tails, dy, ↓reduceIte, List.length_append] at hbd
      obtain ⟨x, ex, ix, bx⟩ := encode_ok al hal v hw.1 f d j r Rt.buf (sers vs ++ s) h hf buf_inv (by omega)
      rw [ex]
      dsimp only
      have off_eq : hl + Rt.len tail = hl + off := by rw [len_eq, hoff]
      obtain ⟨i1, e1⟩ := put_u256_spec b hb (hl + off) (by omega)
      obtain ⟨i2, e2⟩ := append_spec tail x ht ix
      have hdy : headSize v.ty = 32 := by cases v <;> simp_all [TV.ty, isDyn, headSize]
      obtain ⟨b', t', e, i3, i4, e3, e4⟩ := loop_ok al hal vs hw.2 f d fs hl (off + (Spec.enc al v).length)
        _ _ s hp i1 i2 (by rw [e2, bx, buf_bytes]; simp [hoff]) (by omega) (by omega)
      unfold Rt.put_offset
      rw [off_eq]
      refine ⟨b', t', e, i3, i4, ?_, ?_⟩
      · rw [e3, e1]; simp [Spec.heads, dy, List.append_assoc, word]
      · rw [e4, e2, bx, buf_bytes]; simp [Spec.tails, dy]
    · simp only [dy, Bool.false_eq_true, ↓reduceIte]
      have sl := enc_static_len al v hw.1 (by simpa using dy)
      obtain ⟨x, ex, ix, bx⟩ := encode_ok al hal v hw.1 f d j r b (sers vs ++ s) h hf hb (by omega)
      rw [ex]
      dsimp only
      simp only [Spec.tails, dy, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hbd
      obtain ⟨b', t', e, i3, i4, e3, e4⟩ := loop_ok al hal vs hw.2 f d fs hl off x tail s hp ix ht hoff (by omega) hbd
      refine ⟨b', t', e, i3, i4, ?_, ?_⟩
      · rw [e3, bx]; simp [Spec.heads, dy]
      · rw [e4]; simp [Spec.tails, dy]
  | [], _, _, _, _ :: _, _, _, _, _, _, hp, _, _, _, _, _ => by simp [Pts] at hp
  | _ :: _, _, _, _, [], _, _, _, _, _, hp, _, _, _, _, _ => by simp [Pts] at hp
end


/-! ## Typed entry points: calldata and constructor arguments -/

namespace Rt

/-- `typed_calldata(sel, ins, args)`: encode after the selector, every
argument felt consumed, then `finish`. Cairo's recursion depth is bounded by
the descriptor's length, the fuel given here. -/
def typed_calldata (al : Nat → Nat → Nat) (sel : Nat) (ins args : List Nat) : Option (List Nat) :=
  match encode al ins.length (call sel) ins 0 args with
  | some (b, s) => if s.length = 0 then some (finish b) else none
  | none => none

/-- `typed_ctor_args(ins, args)`: the same without a selector. -/
def typed_ctor_args (al : Nat → Nat → Nat) (ins args : List Nat) : Option (List Nat) :=
  match encode al ins.length buf ins 0 args with
  | some (b, s) => if s.length = 0 then some (finish b) else none
  | none => none

end Rt

/-- The parameter tuple's descriptor, as `tuple_desc` writes it before packing. -/
def tupleDesc (ts : List Ty) : List Nat := desc (.tup ts)

/-- A typed entry point hands solc's dispatcher exactly the EVM calldata of
its arguments: `[len, chunks...]` of the 4-byte selector followed by the
Solidity ABI encoding of the parameter tuple, for every well-formed argument
tuple of every supported type (uintN, intN, bool, address in each address
mode, bytesN, bytes, string, T[], T[k], tuples and structs, nested). -/
theorem typed_calldata_eq (al : Nat → Nat → Nat) (hal : ∀ m a, al m a < 2 ^ 256)
    (sel : Nat) (hsel : sel < 2 ^ 32) (vs : List TV) (hw : WFs vs)
    (hl : (Spec.enc al (.tup vs)).length < 2 ^ 32) :
    Rt.typed_calldata al sel (tupleDesc (TV.tys vs)) (sers vs) =
      some (wire (bytesBE 4 sel ++ Spec.enc al (.tup vs))) := by
  have hc : Inv (Rt.call sel) := ⟨by simp [Rt.call], by simp [Rt.call], by simp [Rt.call]; omega⟩
  obtain ⟨b, e, i, eb⟩ := encode_ok al hal (.tup vs) hw (tupleDesc (TV.tys vs)).length (tupleDesc (TV.tys vs)) 0 []
    (Rt.call sel) [] (by simp [tupleDesc, TV.ty]) (by simp [tupleDesc, TV.ty]) hc hl
  unfold Rt.typed_calldata
  simp only [ser] at e
  rw [List.append_nil] at e
  rw [e]
  simp only [List.length_nil, ↓reduceIte, finish_eq b i, eb]
  rfl

/-- The typed constructor passes the Solidity constructor exactly the ABI
encoding of its arguments. -/
theorem typed_ctor_args_eq (al : Nat → Nat → Nat) (hal : ∀ m a, al m a < 2 ^ 256)
    (vs : List TV) (hw : WFs vs) (hl : (Spec.enc al (.tup vs)).length < 2 ^ 32) :
    Rt.typed_ctor_args al (tupleDesc (TV.tys vs)) (sers vs) = some (wire (Spec.enc al (.tup vs))) := by
  obtain ⟨b, e, i, eb⟩ := encode_ok al hal (.tup vs) hw (tupleDesc (TV.tys vs)).length (tupleDesc (TV.tys vs)) 0 []
    Rt.buf [] (by simp [tupleDesc, TV.ty]) (by simp [tupleDesc, TV.ty]) buf_inv hl
  unfold Rt.typed_ctor_args
  simp only [ser] at e
  rw [List.append_nil] at e
  rw [e]
  simp only [List.length_nil, ↓reduceIte, finish_eq b i, eb, buf_bytes, List.nil_append]

end Hyperdrive.AbiProof
