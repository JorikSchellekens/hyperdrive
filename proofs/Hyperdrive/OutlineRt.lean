import Hyperdrive.Outline
import Hyperdrive.Env

/-!
# The runtime invariants of outlining, for the transcribed builtins

`OutlineProof.outline_correct` assumes (A-OUTLINE-RT, `Hyps`) that every
builtin keeps rt's frame invariants (`Mono CtxInv Grows QH`: u128 chunks,
memory zero from msize on, msize a multiple of 32 below 2^32 and never
shrinking, calldata, code, static flag, value and code owner unchanged,
`return` with a canonical byte string), returns 256-bit words (`OracleB`)
and leaves the keccak cache alone except `keccak256` (`hBlind`).

This file transcribes the frame builtins of rt/ctx.cairo on the outline
model's frame (`Ctx`), composed from Memory.lean's and Env.lean's
transcriptions of rt/memory.cairo and rt/bytes.cairo, and proves the three
invariants for each (`table_good`):

  mload, mstore, mstore8, msize, mcopy, memoryguard, callvalue,
  calldataload, calldatasize, calldatacopy, returndatasize,
  returndatacopy, codesize, codecopy, extcodecopy, keccak256, return,
  revert, stop, invalid.

Failures are modelled as the runtime has them: `off32` on an offset of 2^31
or more panics (out of gas), `expand`'s u32 arithmetic can overflow (a
panic) for lengths near 2^31, returndatacopy past the end is `invalid`.

`HypsRt` replaces the invariant hypotheses for these builtins by "the
builtin is its transcription" (`hT`) and keeps them for every other
builtin; `hyps_rt` derives `Hyps`, and `outline_correct_rt` is
`outline_correct` under `HypsRt`.

Values read from the u128 chunk dictionary and the u32 and u256 frame fields
are read through their Cairo types (x % 2^128, % 2^32, % 2^256): equal to the
plain read under the invariant, and what makes the 256-bit bound hold in
every state, as Cairo's types make it hold.
-/

namespace Hyperdrive.OutlineRtProof

open Hyperdrive Hyperdrive.LibCallProof Hyperdrive.OutlineProof Hyperdrive.MemoryProof

section
variable {W α : Type}

/-! ## The transcription -/

/-- The chunks of a `Bytes` value as u128 entries, 0 past the end. -/
def bc (b : Bytes) (j : Nat) : Nat := b.chunks.getD j 0 % 2 ^ 128

/-- Memory chunks read through their type (`Felt252Dict<u128>`). -/
def mc (c : Nat → Nat) (j : Nat) : Nat := c j % 2 ^ 128

/-- `memory::copy_from_bytes(ref ctx.mem, dst, src, src_off, len)`, with its `expand`. -/
def copyIn (st : Ctx W) (sc : Nat → Nat) (srcLen dst srcOff len : Nat) : Ctx W :=
  { st with mem := Rt.copy sc srcLen dst srcOff len st.mem, size := expandSize st.size dst len }

/-- A builtin: its result on arguments and a frame (`none`: not this builtin's arguments). -/
abbrev Bi (W : Type) := List Word → Ctx W → Option (Res (Ctx W) Halt)

/-- The panic data of `off32` failing (out of gas) and of a u32 overflow in `expand`. -/
structure Panics where
  oog : Felts
  ovf : Felts

def oogH (P : Panics) (st : Ctx W) : Res (Ctx W) Halt := .halt st (.panic P.oog)
def ovfH (P : Panics) (st : Ctx W) : Res (Ctx W) Halt := .halt st (.panic P.ovf)

/-- `mload(p)`: `memory::load(ref ctx.mem, off32(p))` (p + 32 + 31 fits a u32). -/
def mloadR (P : Panics) : Bi W := fun vs st => match vs with
  | [p] => some (if p < 2 ^ 31 then .val { st with size := expandSize st.size p 32 } [Rt.load (mc st.mem) p]
      else oogH P st)
  | _ => none

/-- `mstore(p, v)`: `memory::store(ref ctx.mem, off32(p), v)`. -/
def mstoreR (P : Panics) : Bi W := fun vs st => match vs with
  | [p, v] => some (if p < 2 ^ 31 then .val { st with mem := Rt.store st.mem p v, size := expandSize st.size p 32 } []
      else oogH P st)
  | _ => none

/-- `mstore8(p, v)`: `memory::store_byte(ref ctx.mem, off32(p), v.low & 0xff)`. -/
def mstore8R (P : Panics) : Bi W := fun vs st => match vs with
  | [p, v] => some (if p < 2 ^ 31 then
      .val { st with mem := Rt.storeByte st.mem p (v % 256), size := expandSize st.size p 1 } []
      else oogH P st)
  | _ => none

/-- `msize()`: the u32 `ctx.mem.size`. -/
def msizeR : Bi W := fun vs st => match vs with
  | [] => some (.val st [st.size % 2 ^ 32])
  | _ => none

/-- `copy_from_bytes(dst, src, src_off, len)` on the frame: its `expand`
overflows, or the copy. -/
def copyX (P : Panics) (st : Ctx W) (sc : Nat → Nat) (srcLen dst srcOff len : Nat) : Res (Ctx W) Halt :=
  if expandOk st.size dst len then .val (copyIn st sc srcLen dst srcOff len) [] else ovfH P st

/-- `mcopy(t, f, s)`: `len = off32(s)`; nothing if 0; else
`copy_within(off32(t), off32(f), len)`: `expand(src, len)`, `read` (which
expands again), then `copy_from_bytes(dst, data, 0, len)`. -/
def mcopyR (P : Panics) : Bi W := fun vs st => match vs with
  | [t, f, s] => some (if s < 2 ^ 31 then (if s = 0 then .val st [] else
      if t < 2 ^ 31 ∧ f < 2 ^ 31 then
        (if expandOk st.size f s then
          copyX P { st with size := expandSize (expandSize st.size f s) f s }
            (fun j => (Rt.read st.mem f s).getD j 0) s t 0 s
         else ovfH P st)
      else oogH P st) else oogH P st)
  | _ => none

/-- `memoryguard(x) = x`. -/
def memoryguardR : Bi W := fun vs st => match vs with
  | [x] => some (.val st [x])
  | _ => none

/-- `callvalue()`: the u256 `ctx.f.value`. -/
def callvalueR : Bi W := fun vs st => match vs with
  | [] => some (.val st [st.f.value % 2 ^ 256])
  | _ => none

/-- `calldataload(p)`: `bytes::load(@ctx.f.calldata, p)`. -/
def calldataloadR : Bi W := fun vs st => match vs with
  | [p] => some (.val st [EnvProof.Rt.load (bc st.f.calldata) st.f.calldata.len p])
  | _ => none

/-- The u32 length of a byte string of the frame. -/
def lenR (sel : Frame → Bytes) : Bi W := fun vs st => match vs with
  | [] => some (.val st [(sel st.f).len % 2 ^ 32])
  | _ => none

/-- `calldatacopy` and `codecopy`: `len = off32(s)`; nothing if 0; else
`copy_from_bytes(off32(t), src, clamp(f, src.len), len)`. -/
def copyR (P : Panics) (sel : Frame → Bytes) : Bi W := fun vs st => match vs with
  | [t, f, s] => some (if s < 2 ^ 31 then (if s = 0 then .val st [] else
      if t < 2 ^ 31 then copyX P st (bc (sel st.f)) (sel st.f).len t (EnvProof.Rt.clamp f (sel st.f).len) s
      else oogH P st) else oogH P st)
  | _ => none

/-- `extcodecopy(a, t, f, s)`: s zero bytes at t (`copy_from_bytes` from `bytes::empty()`). -/
def extcodecopyR (P : Panics) : Bi W := fun vs st => match vs with
  | [_, t, _, s] => some (if s < 2 ^ 31 then (if s = 0 then .val st [] else
      if t < 2 ^ 31 then copyX P st (bc Bytes.empty) 0 t 0 s
      else oogH P st) else oogH P st)
  | _ => none

/-- `returndatacopy(t, f, s)`: `invalid()` if f + s (mod 2^256) wraps or
passes the end of returndata; else as calldatacopy, from `off32(f)`. -/
def returndatacopyR (P : Panics) : Bi W := fun vs st => match vs with
  | [t, f, s] => some (
      if (f + s) % 2 ^ 256 < f ∨ (f + s) % 2 ^ 256 > st.f.returndata.len % 2 ^ 32 then .halt st .invalid else
      if s < 2 ^ 31 then (if s = 0 then .val st [] else
        if t < 2 ^ 31 ∧ f < 2 ^ 31 then copyX P st (bc st.f.returndata) st.f.returndata.len t f s
        else oogH P st) else oogH P st)
  | _ => none

/-- `keccak256(p, n)`: `memory::read(off32(p), off32(n))` (its `expand` may
overflow), then the cache (`OutlineProof.keccakRes`). -/
def keccakR (K : Kec α) (P : Panics) : Bi W := fun vs st => match vs with
  | [p, n] => some (if p < 2 ^ 31 ∧ n < 2 ^ 31 then
      (if expandOk st.size p n then keccakRes K st p n else ovfH P st) else oogH P st)
  | _ => none

/-- `return(p, s)` and `revert(p, s)` (`ctx::read`): `len = off32(s)`; the
empty string if 0; else `memory::read(off32(p), len)`, which expands memory. -/
def haltR (P : Panics) (mk : Bytes → Halt) : Bi W := fun vs st => match vs with
  | [p, s] => some (if s < 2 ^ 31 then (if s = 0 then .halt st (mk Bytes.empty) else
      if p < 2 ^ 31 then
        (if expandOk st.size p s then .halt { st with size := expandSize st.size p s } (mk ⟨s, Rt.read st.mem p s⟩)
         else ovfH P st)
      else oogH P st) else oogH P st)
  | _ => none

/-- `stop()` and `invalid()`. -/
def haltNR (h : Halt) : Bi W := fun vs st => match vs with
  | [] => some (.halt st h)
  | _ => none

/-- The transcribed builtins, by Yul name. -/
def table (K : Kec α) (P : Panics) : List (Name × Bi W) :=
  [("mload", mloadR P), ("mstore", mstoreR P), ("mstore8", mstore8R P), ("msize", msizeR),
   ("mcopy", mcopyR P), ("memoryguard", memoryguardR), ("callvalue", callvalueR),
   ("calldataload", calldataloadR), ("calldatasize", lenR Frame.calldata),
   ("calldatacopy", copyR P Frame.calldata), ("returndatasize", lenR Frame.returndata),
   ("returndatacopy", returndatacopyR P), ("codesize", lenR Frame.code),
   ("codecopy", copyR P Frame.code), ("extcodecopy", extcodecopyR P), ("keccak256", keccakR K P),
   ("return", haltR P .ret), ("revert", haltR P .revert), ("stop", haltNR .stop),
   ("invalid", haltNR .invalid)]

/-! ## The invariants, for one builtin -/

/-- A builtin keeps the frame invariant (from 256-bit arguments), returns
256-bit words, and leaves the keccak cache alone unless it is `keccak256`
on offsets below 2^31 whose `expand` does not overflow, as `keccakRes`. -/
structure Good (K : Kec α) (f : Name) (g : Bi W) : Prop where
  mono : ∀ vs st r, WsB vs → g vs st = some r → CtxInv st → Grows st (resSt r) ∧ ResQ QH r
  bnd : ∀ vs st r, WsB vs → g vs st = some r → ResB r
  blind : ∀ vs st r, g vs st = some r →
    ((resSt r).kc = st.kc ∧ ∀ k, g vs { st with kc := k } = some (Res.setKc r k)) ∨
    (∃ off len, f = "keccak256" ∧ vs = [off, len] ∧ off < 2 ^ 31 ∧ len < 2 ^ 31 ∧ expandOk st.size off len ∧
      r = keccakRes K st off len ∧ ∀ st' : Ctx W, st'.size = st.size → g vs st' = some (keccakRes K st' off len))

/-! ### Memory lemmas -/

theorem mc_chunked (c : Nat → Nat) : Chunked (mc c) := fun j => Nat.mod_lt _ (by decide)

theorem bc_chunked (b : Bytes) : Chunked (bc b) := fun j => Nat.mod_lt _ (by decide)

theorem lt_mul_of (a b s t : Nat) (ha : a < s) (hb : b < t) : a * t + b < s * t := by
  have : (a + 1) * t ≤ s * t := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem load_lt (c : Nat → Nat) (hc : Chunked c) (o : Nat) : Rt.load c o < 2 ^ 256 := by
  rw [load_eq c hc]
  have := EnvProof.be_lt (byteOf c) (fun j => Nat.mod_lt _ (by decide)) o 32
  exact Nat.lt_of_lt_of_le this (by decide)

theorem envload_lt (b : Bytes) (p : Nat) : EnvProof.Rt.load (bc b) b.len p < 2 ^ 256 := by
  unfold EnvProof.Rt.load EnvProof.Rt.loadWord
  split
  · apply load_lt
    intro k; unfold BoundaryProof.chunk; split
    · exact bc_chunked b k
    · exact Nat.two_pow_pos 128
  · exact Nat.two_pow_pos 256

theorem store_chunked (c : Nat → Nat) (hc : Chunked c) (off v : Nat) (hv : v < 2 ^ 256) :
    Chunked (Rt.store c off v) := by
  intro j
  have h128 : v / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hv)
  have l128 : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos 128)
  unfold Rt.store
  dsimp only
  split
  · dsimp only
    split
    · exact h128
    · split
      · exact l128
      · exact hc j
  · rename_i hr
    dsimp only
    have r1 : 8 * (off % 16) < 128 := by omega
    have r2 : 8 * (16 - off % 16) < 128 := by omega
    rw [pow2_128_eq _ r1, pow2_128_eq _ r2]
    have st : 2 ^ (8 * (off % 16)) * 2 ^ (8 * (16 - off % 16)) = 2 ^ 128 := by
      rw [← Nat.pow_add]; congr 1; omega
    generalize 2 ^ (8 * (off % 16)) = s at *
    generalize 2 ^ (8 * (16 - off % 16)) = t at *
    have s0 : 0 < s := by
      apply Nat.pos_of_ne_zero; rintro rfl; simp at st
    have t0 : 0 < t := by
      apply Nat.pos_of_ne_zero; rintro rfl; simp at st
    have dv : ∀ x, x < 2 ^ 128 → x / t < s := fun x hx => Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, st]; exact hx)
    have dv' : ∀ x, x < 2 ^ 128 → x / s < t := fun x hx => Nat.div_lt_of_lt_mul (by rw [st]; exact hx)
    split
    · have := lt_mul_of _ _ _ _ (dv _ (hc (off / 16))) (dv' _ h128); rw [st] at this; exact this
    · split
      · have := lt_mul_of _ _ _ _ (Nat.mod_lt (v / 2 ^ 128) s0) (dv' _ l128); rw [st] at this; exact this
      · split
        · have := lt_mul_of _ _ _ _ (Nat.mod_lt (v % 2 ^ 128) s0) (Nat.mod_lt (c (off / 16 + 2)) t0)
          rw [st] at this; exact this
        · exact hc j

/-- `expand` without overflow keeps msize a multiple of 32 below 2^32,
never shrinks it, and covers [o, o + l). -/
theorem expand_ok (size o l : Nat) (h32 : size % 32 = 0) (hlt : size < 2 ^ 32) (ho : expandOk size o l) :
    size ≤ expandSize size o l ∧ expandSize size o l % 32 = 0 ∧ expandSize size o l < 2 ^ 32 ∧
      (0 < l → o + l ≤ expandSize size o l) := by
  unfold expandSize
  unfold expandOk at ho
  split
  · omega
  · split <;> omega

theorem expandOk_small (size o l : Nat) (ho : o < 2 ^ 31) (hl : l ≤ 32) : expandOk size o l :=
  Or.inr ⟨by omega, Or.inr (by omega)⟩

theorem grows_of {st st' : Ctx W} (h : CtxInv st) (hf : st'.f = st.f) (hm : MemInv st'.mem st'.size)
    (hle : st.size ≤ st'.size) : Grows st st' :=
  ⟨⟨hm, hf ▸ h.2⟩, hle, by rw [hf], by rw [hf], by rw [hf], by rw [hf], by rw [hf]⟩

theorem expand_grows (st : Ctx W) (h : CtxInv st) (o l : Nat) (ho : expandOk st.size o l) :
    Grows st { st with size := expandSize st.size o l } := by
  have ⟨⟨hc, hz, h32, hlt⟩, _⟩ := h
  obtain ⟨e1, e2, e3, _⟩ := expand_ok st.size o l h32 hlt ho
  exact grows_of h rfl ⟨hc, fun a ha => hz a (by simp only at ha; omega), e2, e3⟩ e1

/-- Bytes past a canonical byte string's length are zero. -/
theorem canon_zero (b : Bytes) (hb : b.Canon) (i : Nat) (hi : b.len ≤ i) : Rt.sbyte (bc b) i = 0 := by
  obtain ⟨_, hn, hc, hm⟩ := hb
  unfold Rt.sbyte bc
  by_cases hk : i / 16 < nChunks b.len
  · have n0 : b.len % 16 ≠ 0 := by unfold nChunks at hk; omega
    have ke : i / 16 = nChunks b.len - 1 := by unfold nChunks at hk ⊢; omega
    have hi16 : b.len % 16 ≤ i % 16 := by unfold nChunks at hk; omega
    have hlt : b.chunks.getD (i / 16) 0 < 2 ^ 128 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hc _ (List.getElem_mem _)
    rw [Nat.mod_eq_of_lt hlt, ke]
    have hd := hm n0
    rw [← Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)]
    exact mask_lo _ _ _ (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

theorem copyIn_grows (st : Ctx W) (h : CtxInv st) (sc : Nat → Nat) (hsc : Chunked sc) (srcLen dst srcOff len : Nat)
    (hz : ∀ d, srcLen ≤ srcOff + d → Rt.sbyte sc (srcOff + d) = 0) (hx : expandOk st.size dst len) :
    Grows st (copyIn st sc srcLen dst srcOff len) := by
  have ⟨⟨hc, hzm, h32, hlt⟩, _⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := expand_ok st.size dst len h32 hlt hx
  refine grows_of h rfl ⟨copy_chunked sc hsc _ _ _ _ _ hc, ?_, e2, e3⟩ e1
  intro a ha
  simp only [copyIn] at ha ⊢
  rw [copy_eq sc srcLen dst srcOff len st.mem hsc hz a]
  unfold copied
  rw [if_neg (by by_cases l0 : 0 < len <;> omega)]
  exact hzm a (by omega)

/-- The bytes `memory::read` returns are canonical. -/
theorem read_canon (mem : Nat → Nat) (hc : Chunked mem) (o l : Nat) (hl : l < 2 ^ 32) :
    (⟨l, Rt.read mem o l⟩ : Bytes).Canon := by
  obtain ⟨hn, _, _⟩ := read_spec mem o l
  have ch := (read_eq mem hc o l).2.2
  have z := (read_eq mem hc o l).2.1
  refine ⟨hl, by simpa [nChunks] using hn, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := ch i
    simp only at this
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  · intro n0
    simp only at n0 ⊢
    have hlast : ∀ p, l % 16 ≤ p → p < 16 →
        (Rt.read mem o l).getD (nChunks l - 1) 0 / 256 ^ (15 - p) % 256 = 0 := by
      intro p h1 h2
      have := z (16 * (l / 16) + p) (by omega)
      unfold Rt.sbyte at this
      simp only at this
      rwa [show (16 * (l / 16) + p) / 16 = nChunks l - 1 by unfold nChunks; omega,
        show (16 * (l / 16) + p) % 16 = p by omega] at this
    generalize (Rt.read mem o l).getD (nChunks l - 1) 0 = x at hlast
    have key : ∀ m, m ≤ 16 - l % 16 → x % 256 ^ m = 0 := by
      intro m
      induction m with
      | zero => intro; rw [Nat.pow_zero, Nat.mod_one]
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlast (15 - m) (by omega) (by omega)
        rw [show 15 - (15 - m) = m by omega] at h2
        rw [Nat.pow_succ, Nat.mod_mul, h1, Nat.zero_add, h2, Nat.mul_zero]
    exact key _ (Nat.le_refl _)

/-- Results that leave the frame as it is keep the invariant. -/
theorem refl_val (st : Ctx W) (h : CtxInv st) (vs : List Word) :
    Grows st (resSt (.val st vs : Res (Ctx W) Halt)) ∧ ResQ QH (.val st vs : Res (Ctx W) Halt) :=
  ⟨grows_refl st h, trivial⟩

theorem refl_halt (st : Ctx W) (h : CtxInv st) (hh : Halt) (hn : ∀ b, hh ≠ .ret b) :
    Grows st (resSt (.halt st hh : Res (Ctx W) Halt)) ∧ ResQ QH (.halt st hh : Res (Ctx W) Halt) :=
  ⟨grows_refl st h, fun b e => absurd e (hn b)⟩

/-! ### Each builtin -/

/-- Closes the goals of the frame-unchanged leaves. -/
macro "leaf" : tactic => `(tactic| first
  | exact refl_val _ (by assumption) _
  | exact refl_halt _ (by assumption) _ (fun _ e => nomatch e)
  | (unfold oogH; exact refl_halt _ (by assumption) _ (fun _ e => nomatch e))
  | (unfold ovfH; exact refl_halt _ (by assumption) _ (fun _ e => nomatch e)))

/-- Closes the bound goals. -/
macro "bleaf" : tactic => `(tactic| first
  | exact trivial
  | (intro w hw; simp at hw)
  | (unfold oogH; exact trivial)
  | (unfold ovfH; exact trivial)
  | (unfold copyX; split <;> first | (intro w hw; simp at hw) | (unfold ovfH; exact trivial)))

theorem good_mload (K : Kec α) (P : Panics) : Good (W := W) K "mload" (mloadR P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold mloadR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · rename_i hp; exact ⟨expand_grows st hi _ _ (expandOk_small _ _ _ hp (by decide)), trivial⟩
      · leaf
    · cases h
  · intro vs st r _ h
    unfold mloadR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact load_lt _ (mc_chunked _) _
      · bleaf
    · cases h
  · intro vs st r h
    unfold mloadR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split <;> exact ⟨rfl, fun k => by simp [mloadR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_mstore (K : Kec α) (P : Panics) : Good (W := W) K "mstore" (mstoreR P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold mstoreR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · rename_i p v hp
        refine ⟨?_, trivial⟩
        have ⟨⟨hc, hz, h32, hlt⟩, _⟩ := hi
        obtain ⟨e1, e2, e3, e4⟩ := expand_ok st.size p 32 h32 hlt (expandOk_small _ _ _ hp (by decide))
        have hv' : v < 2 ^ 256 := hv v (by simp)
        refine grows_of hi rfl ⟨store_chunked _ hc _ _ hv', ?_, e2, e3⟩ e1
        intro a ha
        simp only [resSt] at ha ⊢
        rw [store_eq _ _ _ hv', Spec.mstore, if_neg (by omega)]
        exact hz a (by omega)
      · leaf
    · cases h
  · intro vs st r _ h
    unfold mstoreR at h; split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> bleaf
    · cases h
  · intro vs st r h
    unfold mstoreR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split <;> exact ⟨rfl, fun k => by simp [mstoreR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_mstore8 (K : Kec α) (P : Panics) : Good (W := W) K "mstore8" (mstore8R P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold mstore8R at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · rename_i p v hp
        refine ⟨?_, trivial⟩
        have ⟨⟨hc, hz, h32, hlt⟩, _⟩ := hi
        obtain ⟨e1, e2, e3, e4⟩ := expand_ok st.size p 1 h32 hlt (expandOk_small _ _ _ hp (by decide))
        have hv' : v % 256 < 256 := Nat.mod_lt _ (by decide)
        refine grows_of hi rfl ⟨storeByte_chunked _ hc _ _ hv', ?_, e2, e3⟩ e1
        intro a ha
        simp only [resSt] at ha ⊢
        rw [storeByte_eq _ _ _ hv', if_neg (by omega)]
        exact hz a (by omega)
      · leaf
    · cases h
  · intro vs st r _ h
    unfold mstore8R at h; split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> bleaf
    · cases h
  · intro vs st r h
    unfold mstore8R at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split <;> exact ⟨rfl, fun k => by simp [mstore8R, *, Res.setKc, oogH]⟩
    · cases h


/-- One-word results that leave the frame unchanged. -/
theorem good_val (K : Kec α) (f : Name) (g : Bi W) (n : Nat) (v : List Word → Ctx W → Nat)
    (hg : ∀ vs st, g vs st = if vs.length = n then some (.val st [v vs st]) else none)
    (hv : ∀ vs st, WsB vs → vs.length = n → v vs st < 2 ^ 256)
    (hk : ∀ vs st k, v vs { st with kc := k } = v vs st) : Good K f g := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    rw [hg] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact refl_val st hi _
    · cases h
  · intro vs st r hw h
    rw [hg] at h; split at h
    · rename_i hl
      simp only [Option.some.injEq] at h; subst h
      intro w hw'; simp only [List.mem_singleton] at hw'; subst hw'; exact hv vs st hw hl
    · cases h
  · intro vs st r h
    rw [hg] at h; split at h
    · rename_i hl
      simp only [Option.some.injEq] at h; subst h
      left
      refine ⟨rfl, fun k => ?_⟩
      rw [hg, if_pos hl, hk]; rfl
    · cases h

theorem good_msize (K : Kec α) : Good (W := W) K "msize" msizeR :=
  good_val K _ _ 0 (fun _ st => st.size % 2 ^ 32)
    (fun vs st => by cases vs <;> simp [msizeR])
    (fun _ st _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) (fun _ _ _ => rfl)

theorem good_memoryguard (K : Kec α) : Good (W := W) K "memoryguard" memoryguardR :=
  good_val K _ _ 1 (fun vs _ => vs.headD 0)
    (fun vs st => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [memoryguardR])
    (fun vs _ hw hl => by
      rcases vs with _ | ⟨x, _ | _⟩ <;> simp at hl
      exact hw x (by simp)) (fun _ _ _ => rfl)

theorem good_callvalue (K : Kec α) : Good (W := W) K "callvalue" callvalueR :=
  good_val K _ _ 0 (fun _ st => st.f.value % 2 ^ 256)
    (fun vs st => by cases vs <;> simp [callvalueR])
    (fun _ _ _ _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)

theorem good_calldataload (K : Kec α) : Good (W := W) K "calldataload" calldataloadR :=
  good_val K _ _ 1 (fun vs st => EnvProof.Rt.load (bc st.f.calldata) st.f.calldata.len (vs.headD 0))
    (fun vs st => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [calldataloadR])
    (fun _ _ _ _ => envload_lt _ _) (fun _ _ _ => rfl)

theorem good_len (K : Kec α) (f : Name) (sel : Frame → Bytes) : Good (W := W) K f (lenR sel) :=
  good_val K _ _ 0 (fun _ st => (sel st.f).len % 2 ^ 32)
    (fun vs st => by cases vs <;> simp [lenR])
    (fun _ _ _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) (fun _ _ _ => rfl)

/-- `copy_from_bytes` from a frame: the frame invariant, and the cache untouched. -/
theorem copyX_mono (P : Panics) (st : Ctx W) (hi : CtxInv st) (sc : Nat → Nat) (hsc : Chunked sc)
    (srcLen dst srcOff len : Nat) (hz : ∀ d, srcLen ≤ srcOff + d → Rt.sbyte sc (srcOff + d) = 0) :
    Grows st (resSt (copyX P st sc srcLen dst srcOff len)) ∧ ResQ QH (copyX P st sc srcLen dst srcOff len) := by
  unfold copyX
  split
  · rename_i hx; exact ⟨copyIn_grows st hi sc hsc _ _ _ _ hz hx, trivial⟩
  · leaf

theorem copyX_bnd (P : Panics) (st : Ctx W) (sc : Nat → Nat) (srcLen dst srcOff len : Nat) :
    ResB (copyX P st sc srcLen dst srcOff len) := by
  unfold copyX; split
  · intro w hw; simp at hw
  · exact trivial

theorem copyX_kc (P : Panics) (st : Ctx W) (sc : Nat → Nat) (srcLen dst srcOff len : Nat) :
    (resSt (copyX P st sc srcLen dst srcOff len)).kc = st.kc ∧
      ∀ k, copyX P { st with kc := k } sc srcLen dst srcOff len = Res.setKc (copyX P st sc srcLen dst srcOff len) k := by
  unfold copyX
  split <;> exact ⟨rfl, fun k => rfl⟩

theorem good_copy (K : Kec α) (P : Panics) (f : Name) (sel : Frame → Bytes) (hs : ∀ fr, FrameInv fr → (sel fr).Canon) :
    Good (W := W) K f (copyR P sel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold copyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · leaf
        · split
          · exact copyX_mono P st hi _ (bc_chunked _) _ _ _ _
              (fun d hd => canon_zero _ (hs _ hi.2) _ hd)
          · leaf
      · leaf
    · cases h
  · intro vs st r _ h
    unfold copyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · bleaf
        · split
          · exact copyX_bnd ..
          · bleaf
      · bleaf
    · cases h
  · intro vs st r h
    unfold copyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split
      · split
        · exact ⟨rfl, fun k => by simp [copyR, *, Res.setKc]⟩
        · split
          · rename_i hsl hs0 ht
            refine ⟨(copyX_kc ..).1, fun k => ?_⟩
            simp only [copyR, if_pos hsl, if_neg hs0, if_pos ht]
            rw [← (copyX_kc ..).2]
          · exact ⟨rfl, fun k => by simp [copyR, *, Res.setKc, oogH]⟩
      · exact ⟨rfl, fun k => by simp [copyR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_extcodecopy (K : Kec α) (P : Panics) : Good (W := W) K "extcodecopy" (extcodecopyR P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold extcodecopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · leaf
        · split
          · exact copyX_mono P st hi _ (bc_chunked _) _ _ _ _
              (fun d hd => canon_zero _ Bytes.empty_canon _ hd)
          · leaf
      · leaf
    · cases h
  · intro vs st r _ h
    unfold extcodecopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · bleaf
        · split
          · exact copyX_bnd ..
          · bleaf
      · bleaf
    · cases h
  · intro vs st r h
    unfold extcodecopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split
      · split
        · exact ⟨rfl, fun k => by simp [extcodecopyR, *, Res.setKc]⟩
        · split
          · rename_i hsl hs0 ht
            refine ⟨(copyX_kc ..).1, fun k => ?_⟩
            simp only [extcodecopyR, if_pos hsl, if_neg hs0, if_pos ht]
            rw [← (copyX_kc ..).2]
          · exact ⟨rfl, fun k => by simp [extcodecopyR, *, Res.setKc, oogH]⟩
      · exact ⟨rfl, fun k => by simp [extcodecopyR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_returndatacopy (K : Kec α) (P : Panics) : Good (W := W) K "returndatacopy" (returndatacopyR P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold returndatacopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · leaf
      · split
        · split
          · leaf
          · split
            · exact copyX_mono P st hi _ (bc_chunked _) _ _ _ _
                (fun d hd => canon_zero _ hi.2.2.1 _ hd)
            · leaf
        · leaf
    · cases h
  · intro vs st r _ h
    unfold returndatacopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · bleaf
      · split
        · split
          · bleaf
          · split
            · exact copyX_bnd ..
            · bleaf
        · bleaf
    · cases h
  · intro vs st r h
    unfold returndatacopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split
      · rename_i he
        exact ⟨rfl, fun k => by simp only [returndatacopyR, if_pos he]; rfl⟩
      · rename_i he
        split
        · rename_i hsl
          split
          · rename_i hs0
            exact ⟨rfl, fun k => by simp only [returndatacopyR, if_neg he, if_pos hsl, if_pos hs0]; rfl⟩
          · rename_i hs0
            split
            · rename_i ht
              refine ⟨(copyX_kc ..).1, fun k => ?_⟩
              simp only [returndatacopyR, if_neg he, if_pos hsl, if_neg hs0, if_pos ht]
              rw [← (copyX_kc ..).2]
            · rename_i ht
              exact ⟨rfl, fun k => by simp only [returndatacopyR, if_neg he, if_pos hsl, if_neg hs0, if_neg ht]; rfl⟩
        · rename_i hsl
          exact ⟨rfl, fun k => by simp only [returndatacopyR, if_neg he, if_neg hsl]; rfl⟩
    · cases h

theorem good_mcopy (K : Kec α) (P : Panics) : Good (W := W) K "mcopy" (mcopyR P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold mcopyR at h; split at h
    · rename_i t f s
      simp only [Option.some.injEq] at h; subst h
      split
      · split
        · leaf
        · split
          · split
            · rename_i hs hs0 hto hx
              have hc := hi.1.1
              have g1 := expand_grows st hi f s hx
              have hx2 : expandOk (expandSize st.size f s) f s := by
                have := (expand_ok st.size f s hi.1.2.2.1 hi.1.2.2.2 hx).2.2.2 (Nat.pos_of_ne_zero hs0)
                unfold expandOk at hx ⊢
                omega
              have g2 := expand_grows _ g1.1 f s hx2
              have g12 := grows_trans _ _ _ g1 g2
              have m := copyX_mono P { st with size := expandSize (expandSize st.size f s) f s } g12.1
                (fun j => (Rt.read st.mem f s).getD j 0) (read_eq st.mem hc f s).2.2 s t 0 s
                (fun d hd => (read_eq st.mem hc f s).2.1 _ (by omega))
              exact ⟨grows_trans _ _ _ g12 m.1, m.2⟩
            · leaf
          · leaf
      · leaf
    · cases h
  · intro vs st r _ h
    unfold mcopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · bleaf
        · split
          · split
            · exact copyX_bnd ..
            · bleaf
          · bleaf
      · bleaf
    · cases h
  · intro vs st r h
    unfold mcopyR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split
      · split
        · exact ⟨rfl, fun k => by simp [mcopyR, *, Res.setKc]⟩
        · split
          · split
            · rename_i hs hs0 hto hx
              refine ⟨(copyX_kc ..).1, fun k => ?_⟩
              simp only [mcopyR, if_pos hs, if_neg hs0, if_pos hto]
              rw [if_pos hx]
              rw [← (copyX_kc ..).2]
            · exact ⟨rfl, fun k => by simp [mcopyR, *, Res.setKc, ovfH]⟩
          · exact ⟨rfl, fun k => by simp [mcopyR, *, Res.setKc, oogH]⟩
      · exact ⟨rfl, fun k => by simp [mcopyR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_keccak (K : Kec α) (P : Panics) (hg : ∀ s o l, K.grow s o l = expandSize s o l) :
    Good (W := W) K "keccak256" (keccakR K P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold keccakR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · rename_i p n _ hx
          refine ⟨?_, trivial⟩
          have g := expand_grows st hi p n hx
          exact grows_of hi rfl (by simpa only [keccakRes, resSt, hg] using g.1.1) (by simp only [keccakRes, resSt, hg]; exact g.2.1)
        · leaf
      · leaf
    · cases h
  · intro vs st r _ h
    unfold keccakR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · intro w hw; simp only [keccakRes, List.mem_singleton] at hw; subst hw; exact Nat.mod_lt _ (by decide)
        · bleaf
      · bleaf
    · cases h
  · intro vs st r h
    unfold keccakR at h; split at h
    · rename_i p n
      simp only [Option.some.injEq] at h; subst h
      split
      · split
        · rename_i hpn hx
          exact Or.inr ⟨p, n, rfl, rfl, hpn.1, hpn.2, hx, rfl, fun st' hs => by
            simp only [keccakR, if_pos hpn, hs, if_pos hx]⟩
        · exact Or.inl ⟨rfl, fun k => by simp [keccakR, *, Res.setKc, ovfH]⟩
      · exact Or.inl ⟨rfl, fun k => by simp [keccakR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_halt (K : Kec α) (P : Panics) (f : Name) (mk : Bytes → Halt) (hq : ∀ b, b.Canon → QH (mk b)) :
    Good (W := W) K f (haltR P mk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r hv h hi
    unfold haltR at h; split at h
    · rename_i p s
      simp only [Option.some.injEq] at h; subst h
      split
      · split
        · exact ⟨grows_refl st hi, hq _ Bytes.empty_canon⟩
        · split
          · split
            · rename_i hs _ _ hx
              exact ⟨expand_grows st hi p s hx, hq _ (read_canon st.mem hi.1.1 p s (Nat.lt_trans hs (by decide)))⟩
            · leaf
          · leaf
      · leaf
    · cases h
  · intro vs st r _ h
    unfold haltR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      split
      · split
        · bleaf
        · split
          · split <;> bleaf
          · bleaf
      · bleaf
    · cases h
  · intro vs st r h
    unfold haltR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      left
      split
      · split
        · exact ⟨rfl, fun k => by simp [haltR, *, Res.setKc]⟩
        · split
          · split
            · exact ⟨rfl, fun k => by simp [haltR, *, Res.setKc]⟩
            · exact ⟨rfl, fun k => by simp [haltR, *, Res.setKc, ovfH]⟩
          · exact ⟨rfl, fun k => by simp [haltR, *, Res.setKc, oogH]⟩
      · exact ⟨rfl, fun k => by simp [haltR, *, Res.setKc, oogH]⟩
    · cases h

theorem good_haltN (K : Kec α) (f : Name) (hh : Halt) (hq : QH hh) : Good (W := W) K f (haltNR hh) := by
  refine ⟨?_, ?_, ?_⟩
  · intro vs st r _ h hi
    unfold haltNR at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨grows_refl st hi, hq⟩
    · cases h
  · intro vs st r _ h
    unfold haltNR at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact trivial
    · cases h
  · intro vs st r h
    unfold haltNR at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      exact Or.inl ⟨rfl, fun k => by simp [haltNR, Res.setKc]⟩
    · cases h

/-- **Every transcribed builtin keeps the invariants** (with K's `grow`
the read's `expand`). -/
theorem table_good (K : Kec α) (P : Panics) (hg : ∀ s o l, K.grow s o l = expandSize s o l) :
    ∀ f g, (f, g) ∈ table (W := W) K P → Good K f g := by
  intro f g h
  simp only [table, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact good_mload K P
  · exact good_mstore K P
  · exact good_mstore8 K P
  · exact good_msize K
  · exact good_mcopy K P
  · exact good_memoryguard K
  · exact good_callvalue K
  · exact good_calldataload K
  · exact good_len K _ _
  · exact good_copy K P _ _ (fun fr h => h.1)
  · exact good_len K _ _
  · exact good_returndatacopy K P
  · exact good_len K _ _
  · exact good_copy K P _ _ (fun fr h => h.2.2.1)
  · exact good_extcodecopy K P
  · exact good_keccak K P hg
  · exact good_halt K P _ _ (fun b hb c e => by cases e; exact hb)
  · exact good_halt K P _ _ (fun b _ c e => nomatch e)
  · exact good_haltN K _ _ (fun c e => nomatch e)
  · exact good_haltN K _ _ (fun c e => nomatch e)

/-! ### From blindness to the cache simulation -/

/-- A result whose frame satisfies the invariant and whose cache is the
starting frame's is related to itself with another sound cache. -/
theorem rr_setKc (K : Kec α) {st st' : Ctx W} (hr : Rk K st st') (r : Res (Ctx W) Halt)
    (hinv : CtxInv (resSt r)) (hk : (resSt r).kc = st.kc) :
    RR (Rk K) (fun s h s' h' => Rk K s s' ∧ h = h') r (Res.setKc r st'.kc) := by
  cases r with
  | val s vs =>
    simp only [resSt] at hk hinv
    refine ⟨⟨hinv, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
    rw [hk]; exact hr.2.2.1
  | halt s h =>
    simp only [resSt] at hk hinv
    refine ⟨⟨hinv, same_kc s _, ?_, hr.2.2.2⟩, rfl⟩
    rw [hk]; exact hr.2.2.1

/-- **A good builtin is blind to sound caches** (OutlineProof.builtin_sim,
per builtin): from frames that differ only in sound caches it gives
related results. -/
theorem good_sim (K : Kec α) (hHk : Function.Injective K.Hk) {f : Name} {g : Bi W} (hg : Good K f g)
    (vs : List Word) (st st' : Ctx W) (r : Res (Ctx W) Halt) (hv : WsB vs) (hr : Rk K st st')
    (h : g vs st = some r) :
    ∃ r', g vs st' = some r' ∧ RR (Rk K) (fun s h s' h' => Rk K s s' ∧ h = h') r r' := by
  have hinv := (hg.mono vs st r hv h hr.1).1.1
  rcases hg.blind vs st r h with ⟨hk, hall⟩ | ⟨off, len, _, rfl, ho, hl, hx, rfl, hst⟩
  · refine ⟨Res.setKc r st'.kc, ?_, rr_setKc K hr r hinv hk⟩
    rw [same_eq hr.2.1]; exact hall _
  · refine ⟨keccakRes K st' off len, hst st' hr.2.1.2.1.symm, ?_⟩
    obtain ⟨m1, s1, w1⟩ := hr.2.1.1, hr.2.1.2.1, hr.2.1.2.2
    have e1 := KeccakProof.cache_eq K.Hk K.Kk hHk st.kc hr.2.2.1 (K.inp st.mem off len)
    have e2 := KeccakProof.cache_eq K.Hk K.Kk hHk st'.kc hr.2.2.2 (K.inp st'.mem off len)
    simp only [keccakRes, resSt] at hinv ⊢
    rw [← m1] at e2 ⊢
    rw [← s1]
    refine ⟨⟨hinv, ⟨rfl, rfl, w1.1, w1.2⟩, e1.2, e2.2⟩, ?_⟩
    rw [e1.1, e2.1]

end

/-! ## Outlining under the narrowed hypotheses -/

section main
variable {E W α : Type} (K : Kec α) (M : Model E W) (P : Panics)

/-- The names of the transcribed builtins. -/
def names : List Name := (table (W := W) K P).map Prod.fst

/-- The hypotheses of `outline_correct` with A-OUTLINE-RT narrowed: the
transcribed builtins are their transcriptions (`hT`, on 256-bit arguments;
differentially tested against the Cairo runtime), and only the builtins
outside `table` are assumed to keep the invariants. -/
structure HypsRt (e : E) : Prop where
  hHk : Function.Injective K.Hk
  /-- keccak256's memory read grows msize as `expand` does. -/
  hGrow : ∀ s o l, K.grow s o l = expandSize s o l
  hT : ∀ f g, (f, g) ∈ table (W := W) K P → ∀ vs st r, M.B e f vs st r ↔ (WsB vs ∧ g vs st = some r)
  /-- A-OUTLINE-RT, for the builtins without a transcription. -/
  hBM : ∀ f vs st r, f ∉ names (W := W) K P → CtxInv st → M.B e f vs st r → Grows st (resSt r) ∧ ResQ QH r
  hBB : ∀ f vs st r, f ∉ names (W := W) K P → WsB vs → M.B e f vs st r → ResB r
  hBlind : ∀ f vs st r, f ∉ names (W := W) K P → M.B e f vs st r →
    (resSt r).kc = st.kc ∧ ∀ k, M.B e f vs { st with kc := k } (Res.setKc r k)
  hfs : ∀ f fd, M.fs f = some fd → FunOK fd
  hid : ∀ c f k id, M.stub c f = some (k, id) → ∃ fd, M.fs f = some fd ∧ M.ids k id = some fd
  hout : ∀ c f k id, M.stub c f = some (k, id) → M.outIdx (M.hashOf k) = some k

variable {K M P}

theorem mem_names {f : Name} (h : f ∈ names (W := W) K P) : ∃ g, (f, g) ∈ table (W := W) K P := by
  unfold names at h
  obtain ⟨⟨f', g⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨g, hm⟩

/-- `HypsRt` gives `Hyps`: the narrowed A-OUTLINE-RT suffices. -/
theorem hyps_rt {e : E} (H : HypsRt K M P e) : Hyps K M e := by
  have good := table_good (W := W) K P H.hGrow
  refine ⟨H.hHk, ?_, ?_, ?_, H.hfs, H.hid, H.hout⟩
  · intro f vs st r hi hb
    by_cases hf : f ∈ names (W := W) K P
    · obtain ⟨g, hg⟩ := mem_names hf
      obtain ⟨hw, h⟩ := (H.hT f g hg vs st r).mp hb
      exact (good f g hg).mono vs st r hw h hi
    · exact H.hBM f vs st r hf hi hb
  · intro f vs st r hw hb
    by_cases hf : f ∈ names (W := W) K P
    · obtain ⟨g, hg⟩ := mem_names hf
      obtain ⟨hw, h⟩ := (H.hT f g hg vs st r).mp hb
      exact (good f g hg).bnd vs st r hw h
    · exact H.hBB f vs st r hf hw hb
  · intro f vs st st' r hr hb
    by_cases hf : f ∈ names (W := W) K P
    · obtain ⟨g, hg⟩ := mem_names hf
      obtain ⟨hw, h⟩ := (H.hT f g hg vs st r).mp hb
      obtain ⟨r', h1, h2⟩ := good_sim K H.hHk (good f g hg) vs st st' r hw hr h
      exact ⟨r', (H.hT f g hg vs st' r').mpr ⟨hw, h1⟩, h2⟩
    · obtain ⟨hk, hall⟩ := H.hBlind f vs st r hf hb
      refine ⟨Res.setKc r st'.kc, ?_, rr_setKc K hr r (H.hBM f vs st r hf hr.1 hb).1.1 hk⟩
      rw [same_eq hr.2.1]; exact hall _

/-- **Outlining preserves behaviour**, under the narrowed A-OUTLINE-RT:
`OutlineProof.outline_correct` with the invariants proved for the
transcribed builtins and assumed only for the others. -/
theorem outline_correct_rt {e : E} (H : HypsRt K M P e) (n c : Nat) {y : Name → Word} {st : Ctx W} {s : Stmt}
    (hs : sOK s) (hy : EnvB y) (hst : CtxInv st) (hk : KeccakProof.Sound K.Hk K.Kk st.kc) :
    (∀ o, ExecY (ProgY (M.B e) M.fs n) y st s o →
      ∃ o', ExecY (ProgO M n e c) y st s o' ∧ OR (Rk K) (HRk K M) o o') ∧
    (∀ o', ExecY (ProgO M n e c) y st s o' →
      ∃ o, ExecY (ProgY (M.B e) M.fs n) y st s o ∧ OR (Rk K) (HRk K M) o o') :=
  outline_correct (hyps_rt H) n c hs hy hst hk

end main

end Hyperdrive.OutlineRtProof
