import Hyperdrive.Pipeline.Passes
import Hyperdrive.Pipeline.Halts
import Hyperdrive.OutlineRt

/-!
# The pass hypotheses, from the runtime transcriptions

The pipeline proofs assume properties of an abstract builtin oracle `B`:
`FoldPure` (Fold.lean), `SuccessHalts` (Halts.lean), `MemFwd.Laws`
(MemFwd.lean) and `ScratchProof.ScratchHyp` (Scratch.lean). This file
derives them, as far as the runtime is transcribed, from "the builtin is its
transcription", in the pattern of `OutlineRtProof.HypsRt`.

- `FoldPure` from `FoldRt` (each of the 17 folded builtins is its
  rt/word.cairo transcription `rtOp`, on 256-bit arguments):
  `foldPure_of_rt`. Nothing about the folded builtins is left assumed.
- `SuccessHalts` from `HaltsRt` on the frame `Ctx W` (the 20 builtins of
  `OutlineRtProof.table` are their transcriptions; a builtin without one
  halts successfully only if it is in `successHalts`):
  `successHalts_of_rt`; on byte states `successHalts_of_lift`.
- `Laws` on `Ctx W` (memory as bytes through `byteOf`, `fmem`):
  `mload_rt`, `mstore_rt`, `frame_rt`, `halt_rt`, `mguard_rt`, and
  `laws_of_rt` from `LawsRt`.
- The pipeline's states are `MSt R`: byte memory and the rest. `LSt W` is
  the runtime frame in that shape and `liftBi` runs a transcription on it
  (memory packed into u128 chunks by `chunksOf`). On it `laws_of_lift`
  (from `LawsLift`) and `scratchHyp_of_lift` (from `ScratchLift`) give
  `Laws` and `ScratchHyp` for one oracle, so `passes_correct_rt` and
  `pipeline_correct_rt` are `passes_correct` and `pipeline_correct` with
  the transcribed builtins proved rather than assumed.

What stays assumed, and why:
- Builtins without a transcription (calls, `create*`, `log*`, `sstore`,
  `datacopy`, `selfdestruct`, `pop`, `hd.slot_hash*`, ...): their part of
  each hypothesis is a field of the narrowed structure.
- `Laws.mload` says `mload` always returns a value. The runtime's `mload`
  halts (out of gas, `off32`) at offsets of 2^31 or more. On `Ctx W`,
  `laws_of_rt` takes `hNoHalt` (`mload` does not halt); on byte states
  `LiftRt` leaves that halt out of the oracle (`mload_noHalt`), so
  `laws_of_lift` needs nothing more. `mload_rt` / `mload_lift` prove the
  law that holds with the halt: a value, or a halt at an offset that is
  not covered.
- `keccak256`'s input model `K.inp` is abstract (`Kec`): `InpLocal` says it
  reads only the bytes [o, o + l), as `memory::read` does.

On the frame `Ctx W` the transcriptions are assumed in the `→` direction
(a result of `B` is the transcription's), which is all `SuccessHalts` and
`Laws` need; `HypsRt.hT` (an `↔`) gives it (`tableRt_of_hypsRt`).
`ScratchHyp.ni` asks for a matching run from a second state, so on byte
states `LiftRt` is an `↔` (with `mload`'s out-of-gas halt left out).
-/

namespace Hyperdrive.PipelineProof.Builtins

open Hyperdrive Hyperdrive.PipelineProof Hyperdrive.WordProof
open Hyperdrive.OutlineProof (WsB)

/-! ## Folding: rt/word.cairo on the 17 folded builtins -/

/-- The folded builtins of rt/word.cairo, transcribed: `wrapping_add` and
`wrapping_mul` are mod 2^256, `/` and `%` with the zero test, `b(..)` is 1
or 0, `&`, `|`, `^` are bitwise, and `sub`, `exp`, `not`, `iszero`
(`is_zero`), `shl`, `shr`, `byte` are Word.lean's line-by-line `Rt`. -/
def rtOp : Op → List Word → Option Word
  | .add, [a, b] => some ((a + b) % W)
  | .sub, [a, b] => some (Rt.wsub a b)
  | .mul, [a, b] => some (a * b % W)
  | .div, [a, b] => some (if b = 0 then 0 else a / b)
  | .mod, [a, b] => some (if b = 0 then 0 else a % b)
  | .exp, [a, b] => some (Rt.exp a b)
  | .not, [a] => some (Rt.not a)
  | .iszero, [a] => some (if Rt.is_zero a then 1 else 0)
  | .lt, [a, b] => some (if a < b then 1 else 0)
  | .gt, [a, b] => some (if a > b then 1 else 0)
  | .eq, [a, b] => some (if a = b then 1 else 0)
  | .and, [a, b] => some (a &&& b)
  | .or, [a, b] => some (a ||| b)
  | .xor, [a, b] => some (a ^^^ b)
  | .shl, [s, x] => some (Rt.shl s x)
  | .shr, [s, x] => some (Rt.shr s x)
  | .byte, [i, x] => some (Rt.byte i x)
  | _, _ => none

/-- On words, the runtime computes what `fold::eval` computes. -/
theorem rtOp_eval (op : Op) (vs : List Word) (hw : ∀ v ∈ vs, v < W) : rtOp op vs = op.eval vs := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> cases op <;> simp only [rtOp, Op.eval]
  all_goals first
    | rfl
    | (have ha : a < W := hw a (by simp)
       first
        | rw [not_eq a ha]; rfl
        | rw [is_zero_eq a ha]; by_cases h0 : a = 0 <;> simp [h0])
    | (have ha : a < W := hw a (by simp)
       have hb : b < W := hw b (by simp)
       first
        | rw [exp_eq]; rfl
        | rw [shl_eq _ _ hb, shl_spec]
        | rw [shr_eq, shr_spec]
        | rw [byte_eq, byte_spec])

/-- **The folded builtins are the runtime's** (narrowing `FoldPure`): a
call of a folded builtin has a result only on 256-bit arguments (the
runtime's `u256` parameters), and that result is the transcription's value
with the state unchanged (none of the 17 touches the frame). -/
def FoldRt {St H : Type} (B : Oracle St H) : Prop :=
  ∀ f op, Op.ofName f = some op → ∀ vs st r, B f vs st r →
    (∀ v ∈ vs, v < W) ∧ ∃ v, rtOp op vs = some v ∧ r = .val st [v]

/-- **`FoldPure` holds of the runtime.** -/
theorem foldPure_of_rt {St H : Type} {B : Oracle St H} (h : FoldRt B) : FoldPure B := by
  intro f vs v he st r hb
  unfold evalB at he
  cases ho : Op.ofName f with
  | none => rw [ho] at he; cases he
  | some op =>
    rw [ho] at he
    obtain ⟨hw, v', hv', rfl⟩ := h f op ho vs st r hb
    rw [rtOp_eval op vs hw] at hv'
    simp only [Option.bind_some] at he
    rw [he] at hv'
    cases hv'
    rfl

/-- The pass pipeline with `FoldPure` discharged by the runtime. -/
theorem passes_correct_foldRt {R H : Type} {B : Oracle (ScratchProof.MSt R) H}
    {M : MemFwd.Mem (ScratchProof.MSt R)} {big : R → Prop} (hF : FoldRt B)
    (hL : MemFwd.Laws M B) (hS : ScratchProof.ScratchHyp B big) (k : Nat) (p : Program) :
    Simulates B Eq ScratchProof.ScratchEq p (passesProg k p) :=
  passes_correct (foldPure_of_rt hF) hL hS k p

/-! ## The frame builtins of `OutlineRtProof.table` -/

section frame
open Hyperdrive.OutlineProof Hyperdrive.OutlineRtProof
variable {W α : Type} (K : Kec α) (P : Panics)

/-- The transcribed frame builtins are their transcriptions: a result of
`B` for one of them, on any arguments, is the transcription's, on 256-bit
arguments. (`HypsRt.hT` is the `↔` of this.) -/
def TableRt (B : Oracle (Ctx W) Halt) : Prop :=
  ∀ f g, (f, g) ∈ table (W := W) K P → ∀ vs st r, B f vs st r → WsB vs ∧ g vs st = some r

theorem tableRt_of_hypsRt {E : Type} {M : Model E W} {e : E} (H : HypsRt K M P e) :
    TableRt K P (M.B e) :=
  fun f g hg vs st r hb => (H.hT f g hg vs st r).mp hb

/-! ### Successful halts -/

/-- The successful halting reasons of the frame: `return` and `stop`
(`is_success_halt`; the frame model has no `selfdestruct` reason). -/
def succH : Halt → Prop
  | .ret _ => True
  | .stop => True
  | _ => False

/-- A result that is not a successful halt. -/
def NS (r : Res (Ctx W) Halt) : Prop := ∀ st' h, r = .halt st' h → ¬ succH h

/-- A builtin that never halts successfully. -/
def NSB (g : Bi W) : Prop := ∀ vs st r, g vs st = some r → NS r

theorem ns_val (s : Ctx W) (vs : List Word) : NS (.val s vs) := fun _ _ h => by cases h

theorem ns_halt (s : Ctx W) (h : Halt) (hh : ¬ succH h) : NS (.halt s h) := by
  intro _ _ e; cases e; exact hh

theorem ns_ite {c : Prop} [Decidable c] {a b : Res (Ctx W) Halt} (ha : NS a) (hb : NS b) :
    NS (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- `NSB g` for a transcription `g` (a `match` on the arguments, then
`if`s over values, panics and failing halts). -/
macro "ns_tac" : tactic => `(tactic| (
  intro vs st r he
  dsimp only at he
  split at he
  all_goals (first | (cases he; done) | (simp only [Option.some.injEq] at he; subst he; (try simp only [copyX, oogH, ovfH, keccakRes]); repeat (first | apply ns_ite | apply ns_val | (apply ns_halt; simp [succH]))))))

/-- Of the 20 transcribed builtins, only `return` and `stop` halt
successfully: the others halt with `revert`, `invalid` or a panic (out of
gas in `off32`, a u32 overflow in `expand`), or not at all. -/
theorem table_succ (f : Name) (g : Bi W) (hg : (f, g) ∈ table (W := W) K P) :
    f ∈ successHalts ∨ NSB g := by
  simp only [table, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | (left; simp [successHalts]; done)
    | (right
       first
        | unfold mloadR | unfold mstoreR | unfold mstore8R | unfold msizeR | unfold mcopyR
        | unfold memoryguardR | unfold callvalueR | unfold calldataloadR | unfold lenR | unfold copyR
        | unfold extcodecopyR | unfold returndatacopyR | unfold keccakR | unfold haltR | unfold haltNR
       ns_tac)

/-- **Successful halts, narrowed**: the transcribed builtins are their
transcriptions, and a builtin without a transcription halts successfully
only if it is `selfdestruct` (or `return`/`stop`, which are transcribed). -/
structure HaltsRt (B : Oracle (Ctx W) Halt) : Prop where
  hT : TableRt K P B
  hO : ∀ f vs st st' h, f ∉ names (W := W) K P → B f vs st (.halt st' h) → succH h → f ∈ successHalts

/-- **`SuccessHalts` holds of the runtime** on its frame. -/
theorem successHalts_of_rt {B : Oracle (Ctx W) Halt} (H : HaltsRt K P B) : SuccessHalts B succH := by
  intro f vs st st' h hb hs
  by_cases hf : f ∈ names (W := W) K P
  · obtain ⟨g, hg⟩ := mem_names hf
    obtain ⟨-, he⟩ := H.hT f g hg vs st _ hb
    rcases table_succ K P f g hg with hm | hn
    · exact hm
    · exact absurd hs (hn vs st _ he st' h rfl)
  · exact H.hO f vs st st' h hf hb hs

end frame

/-! ## Memory forwarding's laws on the runtime frame -/

section bytes
open Hyperdrive.MemoryProof

/-- Reading chunks through their u128 type does not change a byte. -/
theorem byteOf_mc (c : Nat → Nat) (a : Nat) : byteOf (OutlineRtProof.mc c) a = byteOf c a := by
  unfold byteOf OutlineRtProof.mc
  have hp : (2 : Nat) ^ 128 = 256 ^ (15 - a % 16) * 256 * 256 ^ (a % 16) := by
    rw [Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add, two128]
    congr 1; omega
  rw [hp, div_mod_keep]

/-- The byte loop of `copy_from_bytes` writes only bytes in [dst + i, dst + stop). -/
theorem slow_frame (sc : Nat → Nat) (srcLen dst srcOff stop : Nat) (a : Nat) :
    ∀ i c, ¬ (dst + i ≤ a ∧ a < dst + stop) →
      byteOf (Rt.slow sc srcLen dst srcOff stop i c) a = byteOf c a := by
  intro i c ha
  rw [Rt.slow]
  split
  · rename_i hl
    have hv : (if srcOff + i < srcLen then Rt.sbyte sc (srcOff + i) else 0) < 256 := by
      split
      · exact sbyte_lt _ _
      · decide
    rw [slow_frame sc srcLen dst srcOff stop a (i + 1) _ (by omega), storeByte_eq _ _ _ hv]
    have : a ≠ dst + i := by omega
    simp [this]
  · rfl
termination_by i => stop - i

/-- The chunk loop writes only whole chunks inside [dst + i, dst + len). -/
theorem fast_frame (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (a : Nat) :
    ∀ i c, ((dst + i) % 16 = 0 ∨ len < i + 16) → ¬ (dst + i ≤ a ∧ a < dst + len) →
      byteOf (Rt.fast sc srcLen dst srcOff len i c).2 a = byteOf c a := by
  intro i c hal ha
  rw [Rt.fast]
  split
  · rename_i hl
    have hal' : (dst + i) % 16 = 0 := by omega
    rw [fast_frame sc srcLen dst srcOff len a (i + 16) _ (Or.inl (by omega)) (by omega)]
    unfold byteOf
    have e : ¬ a / 16 = (dst + i) / 16 := by omega
    simp only [e, ↓reduceIte]
  · rfl
termination_by i => len - i

/-- **`copy_from_bytes` leaves every byte outside [dst, dst + len) as it
was**, whatever the source. -/
theorem copy_frame (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (c : Nat → Nat) (a : Nat)
    (ha : ¬ (dst ≤ a ∧ a < dst + len)) :
    byteOf (Rt.copy sc srcLen dst srcOff len c) a = byteOf c a := by
  unfold Rt.copy
  dsimp only
  generalize hh : (if (16 - dst % 16) % 16 > len then len else (16 - dst % 16) % 16) = head
  have hhl : head ≤ len := by split at hh <;> omega
  have hal : (dst + head) % 16 = 0 ∨ len < head + 16 := by split at hh <;> omega
  rw [slow_frame _ _ _ _ _ _ _ _ (by omega), fast_frame _ _ _ _ _ _ _ _ hal (by omega),
    slow_frame _ _ _ _ _ _ _ _ (by omega)]

theorem slow_unfold (sc : Nat → Nat) (srcLen dst srcOff stop i : Nat) (c : Nat → Nat) :
    Rt.slow sc srcLen dst srcOff stop i c = if i < stop then
      Rt.slow sc srcLen dst srcOff stop (i + 1)
        (Rt.storeByte c (dst + i) (if srcOff + i < srcLen then Rt.sbyte sc (srcOff + i) else 0))
    else c := by
  rw [Rt.slow]

theorem fast_unfold (sc : Nat → Nat) (srcLen dst srcOff len i : Nat) (c : Nat → Nat) :
    Rt.fast sc srcLen dst srcOff len i c = if i + 16 ≤ len then
      Rt.fast sc srcLen dst srcOff len (i + 16)
        (fun j => if j = (dst + i) / 16 then (if srcOff + i < srcLen then Rt.chunkAt sc (srcOff + i) else 0) else c j)
    else (i, c) := by
  rw [Rt.fast]

/-- The byte loop writes [dst + i, dst + stop) independently of memory. -/
theorem slow_rel (sc : Nat → Nat) (srcLen dst srcOff stop : Nat) :
    ∀ i c c' (Q : Nat → Prop), (∀ a, Q a → byteOf c a = byteOf c' a) →
      ∀ a, (Q a ∨ (dst + i ≤ a ∧ a < dst + stop)) →
        byteOf (Rt.slow sc srcLen dst srcOff stop i c) a = byteOf (Rt.slow sc srcLen dst srcOff stop i c') a := by
  intro i c c' Q hQ a ha
  rw [slow_unfold _ _ _ _ _ _ c, slow_unfold _ _ _ _ _ _ c']
  split
  · rename_i hl
    have hv : (if srcOff + i < srcLen then Rt.sbyte sc (srcOff + i) else 0) < 256 := by
      split
      · exact sbyte_lt _ _
      · decide
    refine slow_rel sc srcLen dst srcOff stop (i + 1) _ _ (fun a => Q a ∨ a = dst + i) ?_ a ?_
    · intro a' ha'
      rw [storeByte_eq _ _ _ hv, storeByte_eq _ _ _ hv]
      by_cases e : a' = dst + i
      · simp [e]
      · simp only [e, ↓reduceIte]
        rcases ha' with h | h
        · exact hQ a' h
        · exact absurd h e
    · rcases ha with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : a = dst + i
        · exact Or.inl (Or.inr e)
        · exact Or.inr ⟨by omega, h.2⟩
  · rcases ha with h | h
    · exact hQ a h
    · omega
termination_by i => stop - i

theorem fast_fst (sc : Nat → Nat) (srcLen dst srcOff len : Nat) :
    ∀ i c c', (Rt.fast sc srcLen dst srcOff len i c).1 = (Rt.fast sc srcLen dst srcOff len i c').1 := by
  intro i c c'
  rw [fast_unfold _ _ _ _ _ _ c, fast_unfold _ _ _ _ _ _ c']
  split
  · exact fast_fst sc srcLen dst srcOff len (i + 16) _ _
  · rfl
termination_by i => len - i

/-- The chunk loop writes [dst + i, dst + (its end)) independently of memory. -/
theorem fast_rel (sc : Nat → Nat) (srcLen dst srcOff len : Nat) :
    ∀ i c c' (Q : Nat → Prop), ((dst + i) % 16 = 0 ∨ len < i + 16) → (∀ a, Q a → byteOf c a = byteOf c' a) →
      ∀ a, (Q a ∨ (dst + i ≤ a ∧ a < dst + (Rt.fast sc srcLen dst srcOff len i c).1)) →
        byteOf (Rt.fast sc srcLen dst srcOff len i c).2 a = byteOf (Rt.fast sc srcLen dst srcOff len i c').2 a := by
  intro i c c' Q hal hQ a ha
  rw [fast_unfold] at ha
  rw [fast_unfold _ _ _ _ _ _ c, fast_unfold _ _ _ _ _ _ c']
  split
  · rename_i hl
    simp only [hl, ↓reduceIte] at ha
    have hal' : (dst + i) % 16 = 0 := by omega
    refine fast_rel sc srcLen dst srcOff len (i + 16) _ _ (fun a => Q a ∨ a / 16 = (dst + i) / 16)
      (Or.inl (by omega)) ?_ a ?_
    · intro a' ha'
      unfold byteOf
      by_cases e : a' / 16 = (dst + i) / 16
      · simp [e]
      · simp only [e, ↓reduceIte]
        rcases ha' with h | h
        · exact hQ a' h
        · exact absurd h e
    · rcases ha with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : a < dst + i + 16
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr ⟨by omega, h.2⟩
  · rename_i hl
    simp only [hl, ↓reduceIte] at ha
    rcases ha with h | h
    · exact hQ a h
    · omega
termination_by i => len - i

/-- **`copy_from_bytes` writes [dst, dst + len) independently of the
destination memory.** -/
theorem copy_rel (sc : Nat → Nat) (srcLen dst srcOff len : Nat) (c c' : Nat → Nat) (a : Nat)
    (ha : dst ≤ a ∧ a < dst + len) :
    byteOf (Rt.copy sc srcLen dst srcOff len c) a = byteOf (Rt.copy sc srcLen dst srcOff len c') a := by
  unfold Rt.copy
  dsimp only
  generalize hh : (if (16 - dst % 16) % 16 > len then len else (16 - dst % 16) % 16) = head
  have hhl : head ≤ len := by split at hh <;> omega
  have hal : (dst + head) % 16 = 0 ∨ len < head + 16 := by split at hh <;> omega
  have h1 := slow_rel sc srcLen dst srcOff head 0 c c' (fun _ => False) (fun _ h => h.elim)
  have h2 := fast_rel sc srcLen dst srcOff len head _ _ _ hal h1
  rw [fast_fst sc srcLen dst srcOff len head (Rt.slow sc srcLen dst srcOff head 0 c')
    (Rt.slow sc srcLen dst srcOff head 0 c)]
  refine slow_rel sc srcLen dst srcOff len _ _ _ _ h2 a ?_
  by_cases e : a < dst + (Rt.fast sc srcLen dst srcOff len head (Rt.slow sc srcLen dst srcOff head 0 c)).1
  · by_cases e2 : a < dst + head
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr ⟨by omega, e⟩)
  · exact Or.inr ⟨by omega, ha.2⟩

/-- A u128 is determined by its 16 bytes. -/
theorem chunk_ext (x y : Nat) (hx : x < 2 ^ 128) (hy : y < 2 ^ 128)
    (h : ∀ k, k < 16 → x / 256 ^ (15 - k) % 256 = y / 256 ^ (15 - k) % 256) : x = y := by
  rw [two128] at hx hy
  have ex := be_digits x 16 0 16 (by omega)
  have ey := be_digits y 16 0 16 (by omega)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at ex ey
  rw [← ex, ← ey]
  apply be_congr
  intro j _ h2
  exact h j (by omega)

/-- **`memory::read` depends only on the bytes it reads.** -/
theorem read_det (c c' : Nat → Nat) (hc : Chunked c) (hc' : Chunked c') (off len : Nat)
    (h : ∀ i, i < len → byteOf c (off + i) = byteOf c' (off + i)) : Rt.read c off len = Rt.read c' off len := by
  obtain ⟨r1, r2, r3⟩ := read_eq c hc off len
  obtain ⟨q1, q2, q3⟩ := read_eq c' hc' off len
  have l1 := (read_spec c off len).1
  have l2 := (read_spec c' off len).1
  apply List.ext_getElem (by rw [l1, l2])
  intro j hj1 hj2
  have g1 : (Rt.read c off len)[j] = (Rt.read c off len).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
  have g2 : (Rt.read c' off len)[j] = (Rt.read c' off len).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
  rw [g1, g2]
  apply chunk_ext _ _ (r3 j) (q3 j)
  intro k hk
  have e1 : Rt.sbyte (fun j => (Rt.read c off len).getD j 0) (16 * j + k) =
      (Rt.read c off len).getD j 0 / 256 ^ (15 - k) % 256 := by
    unfold Rt.sbyte
    rw [show (16 * j + k) / 16 = j by omega, show (16 * j + k) % 16 = k by omega]
  have e2 : Rt.sbyte (fun j => (Rt.read c' off len).getD j 0) (16 * j + k) =
      (Rt.read c' off len).getD j 0 / 256 ^ (15 - k) % 256 := by
    unfold Rt.sbyte
    rw [show (16 * j + k) / 16 = j by omega, show (16 * j + k) % 16 = k by omega]
  rw [← e1, ← e2]
  by_cases hi : 16 * j + k < len
  · rw [r1 _ hi, q1 _ hi, h _ hi]
  · rw [r2 _ (by omega), q2 _ (by omega)]

end bytes

section laws
open Hyperdrive.OutlineProof Hyperdrive.OutlineRtProof Hyperdrive.MemoryProof
open Hyperdrive.PipelineProof.MemFwd (FactAt Consistent bwrites overlaps)
variable {W α : Type} (K : Kec α) (P : Panics)

/-- Forwarding's view of the frame: memory is the byte view of the chunks
(`byteOf`, Memory.lean); [o, o + 32) is covered when it lies below msize
and `off32` accepts o (o < 2^31; at larger offsets `mload` runs out of
gas). -/
def fmem : Hyperdrive.PipelineProof.MemFwd.Mem (Ctx W) := ⟨fun st => byteOf st.mem, fun st o => o + 32 ≤ st.size ∧ o < 2 ^ 31⟩

theorem expandSize_ge (size o l : Nat) : size ≤ expandSize size o l := by
  unfold expandSize; split
  · omega
  · split <;> omega

theorem expandSize_cov (size o l : Nat) (hl : l ≠ 0) : o + l ≤ expandSize size o l := by
  unfold expandSize; split
  · omega
  · split <;> omega

theorem expandSize_of_cov (size o l : Nat) (h : o + l ≤ size) : expandSize size o l = size := by
  unfold expandSize; split
  · rfl
  · split <;> omega

/-- A fact survives a step that grows msize and keeps its 32 bytes. -/
theorem fact_keep {st st' : Ctx W} {off v : Nat} (hs : st.size ≤ st'.size)
    (hm : ∀ a, off ≤ a → a < off + 32 → byteOf st'.mem a = byteOf st.mem a)
    (h : FactAt fmem st off v) : FactAt fmem st' off v := by
  refine ⟨⟨Nat.le_trans h.1.1 hs, h.1.2⟩, ?_⟩
  show Spec.mload (byteOf st'.mem) off = v
  rw [PassesProof.mload_frame _ _ _ hm]
  exact h.2

/-! ### What each transcribed builtin writes -/

/-- A result that (if a value) grows msize and changes no byte outside
[t, t + len). -/
def WR (st : Ctx W) (t len : Nat) (r : Res (Ctx W) Halt) : Prop :=
  ∀ st' outs, r = .val st' outs →
    st.size ≤ st'.size ∧ ∀ a, ¬ (t ≤ a ∧ a < t + len) → byteOf st'.mem a = byteOf st.mem a

theorem wr_halt (st s : Ctx W) (t len : Nat) (h : Halt) : WR st t len (.halt s h) :=
  fun _ _ e => by cases e

theorem wr_keep (st st' : Ctx W) (t len : Nat) (outs : List Word) (hm : st'.mem = st.mem)
    (hs : st.size ≤ st'.size) : WR st t len (.val st' outs) := by
  intro s o e
  cases e
  exact ⟨hs, fun a _ => by rw [hm]⟩

theorem wr_ite {st : Ctx W} {t len : Nat} {c : Prop} [Decidable c] {a b : Res (Ctx W) Halt}
    (ha : WR st t len a) (hb : WR st t len b) : WR st t len (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem wr_copyX (st st0 : Ctx W) (hm : st0.mem = st.mem) (hs : st.size ≤ st0.size)
    (sc : Nat → Nat) (srcLen t srcOff len : Nat) : WR st t len (copyX P st0 sc srcLen t srcOff len) := by
  unfold copyX
  split
  · intro s o e
    cases e
    refine ⟨Nat.le_trans hs (expandSize_ge _ _ _), fun a ha => ?_⟩
    show byteOf (Rt.copy sc srcLen t srcOff len st0.mem) a = byteOf st.mem a
    rw [copy_frame _ _ _ _ _ _ _ ha, hm]
  · exact wr_halt _ _ _ _ _

theorem wr_store (st : Ctx W) (p v : Nat) (hv : v < 2 ^ 256) (s : Nat) :
    WR st p 32 (.val { st with mem := Rt.store st.mem p v, size := expandSize st.size p s } []) := by
  intro s' o e
  cases e
  refine ⟨expandSize_ge _ _ _, fun a ha => ?_⟩
  show byteOf (Rt.store st.mem p v) a = byteOf st.mem a
  rw [store_eq _ _ _ hv]
  unfold Spec.mstore
  simp only [ha, ↓reduceIte]

theorem wr_storeByte (st : Ctx W) (p v : Nat) (s : Nat) :
    WR st p 1 (.val { st with mem := Rt.storeByte st.mem p (v % 256), size := expandSize st.size p s } []) := by
  intro s' o e
  cases e
  refine ⟨expandSize_ge _ _ _, fun a ha => ?_⟩
  show byteOf (Rt.storeByte st.mem p (v % 256)) a = byteOf st.mem a
  rw [storeByte_eq _ _ _ (Nat.mod_lt _ (by decide))]
  have : a ≠ p := by omega
  simp [this]

theorem wr_keccak (hG : ∀ s o l, K.grow s o l = expandSize s o l) (st : Ctx W) (t len p n : Nat) :
    WR st t len (keccakRes K st p n) := by
  intro s' o e
  unfold keccakRes at e
  cases e
  refine ⟨?_, fun a _ => rfl⟩
  show st.size ≤ K.grow st.size p n
  rw [hG]
  exact expandSize_ge _ _ _

/-- The bytes a transcribed builtin may write, [t, t + len), from its
arguments (nothing for the others). -/
def wrange : Name → List Word → Nat × Nat
  | "mstore", [p, _] => (p, 32)
  | "mstore8", [p, _] => (p, 1)
  | "calldatacopy", [t, _, s] => (t, s)
  | "codecopy", [t, _, s] => (t, s)
  | "returndatacopy", [t, _, s] => (t, s)
  | "mcopy", [t, _, s] => (t, s)
  | "extcodecopy", [_, t, _, s] => (t, s)
  | _, _ => (0, 0)

/-- The leaves of a transcription's `if`s. -/
macro "wr_tac" : tactic => `(tactic| (repeat (first
  | (apply wr_copyX <;> first | rfl | exact Nat.le_refl _ | (dsimp only; exact Nat.le_trans (expandSize_ge _ _ _) (expandSize_ge _ _ _)))
  | apply wr_ite
  | apply wr_halt
  | (apply wr_store; exact ‹WsB _› _ (by simp))
  | apply wr_storeByte
  | (apply wr_keep <;> first | rfl | (dsimp only; exact expandSize_ge _ _ _) | exact Nat.le_refl _)
  | unfold oogH | unfold ovfH)))

/-- **Every transcribed builtin writes only the bytes `wrange` names** and
never shrinks msize. -/
theorem table_wr (hG : ∀ s o l, K.grow s o l = expandSize s o l) (f : Name) (g : Bi W)
    (hg : (f, g) ∈ table (W := W) K P) (vs : List Word) (st : Ctx W) (r : Res (Ctx W) Halt)
    (hw : WsB vs) (he : g vs st = some r) : WR st (wrange f vs).1 (wrange f vs).2 r := by
  simp only [table, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
      | unfold mloadR at he | unfold mstoreR at he | unfold mstore8R at he | unfold msizeR at he
      | unfold mcopyR at he | unfold memoryguardR at he | unfold callvalueR at he
      | unfold calldataloadR at he | unfold lenR at he | unfold copyR at he | unfold extcodecopyR at he
      | unfold returndatacopyR at he | unfold keccakR at he | unfold haltR at he | unfold haltNR at he
    try dsimp only at he
    split at he
    all_goals first
      | (cases he; done)
      | (simp only [Option.some.injEq] at he
         subst he
         try simp only [wrange]
         wr_tac)
  all_goals (repeat (first | exact wr_keccak K hG _ _ _ _ _ | apply wr_ite | exact wr_halt _ _ _ _ _))

/-- A fact's 32 bytes at an `off32` offset do not meet a range `overlaps`
rules out. -/
theorem ov_disj (off p e : Nat) (hoff : off < 2 ^ 31) (h : overlaps off (p, e) = false) :
    e ≤ off ∨ off + 32 ≤ p := by
  simp only [overlaps, decide_eq_false_iff_not] at h
  have hw : off + 32 ≤ MemFwd.W - 1 := by
    have : (2 : Nat) ^ 31 + 32 ≤ 2 ^ 256 - 1 := by decide
    unfold MemFwd.W; omega
  rw [Nat.min_eq_left hw] at h
  by_cases he : e ≤ off
  · exact Or.inl he
  · right
    exact Nat.le_of_not_lt fun hp => h ⟨Nat.lt_of_not_le he, hp⟩

/-- `toWrites (rangeOf ..)`: the literal range [p, p + n), or nothing when n = 0. -/
theorem range_disj {lt ln : Option Word} {t s : Nat} {ws : List MemFwd.Range}
    (hp : lt = none ∨ lt = some t) (hn : ln = none ∨ ln = some s)
    (hw : MemFwd.toWrites (MemFwd.rangeOf lt ln) = some ws) (off : Nat) (hoff : off < 2 ^ 31)
    (hs : ∀ r ∈ ws, overlaps off r = false) :
    ∀ a, off ≤ a → a < off + 32 → ¬ (t ≤ a ∧ a < t + s) := by
  intro a h1 h2
  rcases hp with rfl | rfl
  · simp [MemFwd.rangeOf, MemFwd.toWrites] at hw
  rcases hn with rfl | rfl
  · simp [MemFwd.rangeOf, MemFwd.toWrites] at hw
  by_cases hs0 : s = 0
  · omega
  simp only [MemFwd.rangeOf, hs0, ↓reduceIte] at hw
  split at hw
  · simp only [MemFwd.toWrites, Option.some.injEq] at hw
    subst hw
    have := ov_disj off t (t + s) hoff (hs _ List.mem_cons_self)
    omega
  · cases hw

/-- **`bwrites` bounds what the transcribed builtins write**: from
arguments consistent with the literals `bwrites` saw, a fact whose bytes
no range of `bwrites` overlaps lies outside `wrange`. -/
theorem bwrites_disj (f : Name) (la : List (Option Word)) (vs : List Word) (ws : List MemFwd.Range)
    (hc : Consistent la vs) (hw : bwrites f la = some ws) (off : Nat) (hoff : off < 2 ^ 31)
    (hs : ∀ r ∈ ws, overlaps off r = false) :
    ∀ a, off ≤ a → a < off + 32 → ¬ ((wrange f vs).1 ≤ a ∧ a < (wrange f vs).1 + (wrange f vs).2) := by
  intro a h1 h2
  unfold wrange
  split
  · -- mstore
    rename_i p x
    obtain _ | ⟨hp, hc⟩ := hc
    obtain _ | ⟨_, hc⟩ := hc
    obtain _ | _ := hc
    rcases hp with rfl | rfl
    · simp [bwrites] at hw
    · simp only [bwrites] at hw
      split at hw
      · cases hw
        have := ov_disj off p (p + 32) hoff (hs _ List.mem_cons_self)
        omega
      · cases hw
  · -- mstore8
    rename_i p x
    obtain _ | ⟨hp, hc⟩ := hc
    obtain _ | ⟨_, hc⟩ := hc
    obtain _ | _ := hc
    rcases hp with rfl | rfl
    · simp [bwrites] at hw
    · simp only [bwrites] at hw
      split at hw
      · cases hw
        have := ov_disj off p (p + 1) hoff (hs _ List.mem_cons_self)
        omega
      · cases hw
  all_goals first
    | omega
    | (rename_i t x n
       obtain _ | ⟨hp, hc⟩ := hc
       obtain _ | ⟨_, hc⟩ := hc
       obtain _ | ⟨hn, hc⟩ := hc
       obtain _ | _ := hc
       simp only [bwrites] at hw
       exact range_disj hp hn hw off hoff hs a h1 h2)
    | (obtain _ | ⟨_, hc⟩ := hc
       obtain _ | ⟨_, hc⟩ := hc
       obtain _ | ⟨_, hc⟩ := hc
       obtain _ | ⟨_, hc⟩ := hc
       obtain _ | _ := hc
       simp [bwrites] at hw
       exact absurd hw.1 (by decide))

/-! ### The laws, one by one -/

variable {K P}

theorem mem_table_mload : ("mload", mloadR P) ∈ table (W := W) K P := by simp [table]
theorem mem_table_mstore : ("mstore", mstoreR P) ∈ table (W := W) K P := by simp [table]
theorem mem_table_mguard : ("memoryguard", memoryguardR) ∈ table (W := W) K P := by simp [table]

/-- **`mload` on the runtime** (the corrected `Laws.mload`): it returns the
word at o, now covered, changing nothing if o was covered; or, when o was
not covered (o ≥ 2^31: `off32` runs out of gas), it halts. -/
theorem mload_rt {B : Oracle (Ctx W) Halt} (hT : TableRt K P B) :
    ∀ o st r, B "mload" [o] st r →
      (∃ st' v, r = .val st' [v] ∧ FactAt fmem st' o v ∧ (fmem.cov st o → st' = st)) ∨
      (∃ st' h, r = .halt st' h ∧ ¬ fmem.cov st o) := by
  intro o st r hb
  obtain ⟨-, he⟩ := hT _ _ mem_table_mload [o] st r hb
  simp only [mloadR, Option.some.injEq] at he
  subst he
  by_cases ho : o < 2 ^ 31
  · simp only [ho, ↓reduceIte]
    left
    refine ⟨_, _, rfl, ⟨⟨expandSize_cov _ _ _ (by decide), ho⟩, ?_⟩, ?_⟩
    · show Spec.mload (byteOf st.mem) o = Rt.load (OutlineRtProof.mc st.mem) o
      rw [load_eq _ (mc_chunked _)]
      congr 1
      funext a
      exact (byteOf_mc _ a).symm
    · intro hc
      rw [expandSize_of_cov _ _ _ hc.1]
  · simp only [ho, ↓reduceIte]
    right
    exact ⟨_, _, rfl, fun hc => ho hc.2⟩

/-- **`mstore` on the runtime** (`Laws.mstore`): after `mstore(o, v)`,
`mload(o)` reads v without expanding. -/
theorem mstoreR_fact (o v : Nat) (hv : v < 2 ^ 256) (st st' : Ctx W) (outs : List Word)
    (he : mstoreR P [o, v] st = some (.val st' outs)) : FactAt fmem st' o v := by
  simp only [mstoreR, Option.some.injEq] at he
  by_cases ho : o < 2 ^ 31
  · simp only [ho, ↓reduceIte, Res.val.injEq] at he
    obtain ⟨rfl, -⟩ := he
    refine ⟨⟨expandSize_cov _ _ _ (by decide), ho⟩, ?_⟩
    show Spec.mload (byteOf (Rt.store st.mem o v)) o = v
    have : byteOf (Rt.store st.mem o v) = Spec.mstore (byteOf st.mem) o v := funext (store_eq _ _ _ hv)
    rw [this]
    exact PassesProof.mload_mstore _ _ _ hv
  · simp only [ho, ↓reduceIte, oogH, reduceCtorEq] at he

theorem mstore_rt {B : Oracle (Ctx W) Halt} (hT : TableRt K P B) :
    ∀ o v st st' outs, B "mstore" [o, v] st (.val st' outs) → FactAt fmem st' o v := by
  intro o v st st' outs hb
  obtain ⟨hw, he⟩ := hT _ _ mem_table_mstore [o, v] st _ hb
  exact mstoreR_fact o v (hw v (by simp)) st st' outs he

/-- **The frame law on the transcribed builtins** (`Laws.frame`). -/
theorem frame_rt {B : Oracle (Ctx W) Halt} (hT : TableRt K P B) (hG : ∀ s o l, K.grow s o l = expandSize s o l) :
    ∀ f la vs st st' outs ws, f ∈ names (W := W) K P → Consistent la vs → bwrites f la = some ws →
      B f vs st (.val st' outs) →
      ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt fmem st off v → FactAt fmem st' off v := by
  intro f la vs st st' outs ws hf hc hw hb off v hs hfa
  obtain ⟨g, hg⟩ := mem_names hf
  obtain ⟨hwb, he⟩ := hT f g hg vs st _ hb
  obtain ⟨hsz, hm⟩ := table_wr K P hG f g hg vs st _ hwb he st' outs rfl
  exact fact_keep hsz (fun a h1 h2 => hm a (bwrites_disj f la vs ws hc hw off hfa.1.2 hs a h1 h2)) hfa

/-- The transcriptions of `return`, `revert`, `stop`, `invalid` only halt. -/
theorem halt_shape (f : Name) (hf : f = "return" ∨ f = "revert" ∨ f = "stop" ∨ f = "invalid") :
    ∃ g, (f, g) ∈ table (W := W) K P ∧ ∀ vs st r, g vs st = some r → ∃ s h, r = .halt s h := by
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨haltR P .ret, by simp [table], ?_⟩
    intro vs st r e
    unfold haltR at e
    split at e
    · simp only [Option.some.injEq] at e; subst e
      repeat (first | split | exact ⟨_, _, rfl⟩)
    · cases e
  · refine ⟨haltR P .revert, by simp [table], ?_⟩
    intro vs st r e
    unfold haltR at e
    split at e
    · simp only [Option.some.injEq] at e; subst e
      repeat (first | split | exact ⟨_, _, rfl⟩)
    · cases e
  · refine ⟨haltNR .stop, by simp [table], ?_⟩
    intro vs st r e
    unfold haltNR at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact ⟨_, _, rfl⟩
    · cases e
  · refine ⟨haltNR .invalid, by simp [table], ?_⟩
    intro vs st r e
    unfold haltNR at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact ⟨_, _, rfl⟩
    · cases e

/-- **The halting builtins return no value** (`Laws.halt`), for the four
that are transcribed. -/
theorem halt_rt {B : Oracle (Ctx W) Halt} (hT : TableRt K P B) :
    ∀ f vs st st' outs, f ∈ ["return", "revert", "stop", "invalid"] → ¬ B f vs st (.val st' outs) := by
  intro f vs st st' outs hf hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  have hm := halt_shape (W := W) (K := K) (P := P) f hf
  obtain ⟨g, hg, hh⟩ := hm
  obtain ⟨-, he⟩ := hT f g hg vs st _ hb
  obtain ⟨s, h, e⟩ := hh vs st _ he
  cases e

/-- **`memoryguard(x)` is x** (`Laws.mguard`). -/
theorem mguard_rt {B : Oracle (Ctx W) Halt} (hT : TableRt K P B) :
    ∀ x st st' outs, B "memoryguard" [x] st (.val st' outs) → outs = [x] := by
  intro x st st' outs hb
  obtain ⟨-, he⟩ := hT _ _ mem_table_mguard [x] st _ hb
  simp only [memoryguardR, Option.some.injEq, Res.val.injEq] at he
  exact he.2.symm

variable (K P)

/-- **Forwarding's laws, narrowed** (on the runtime frame `Ctx W`, memory
read through `fmem`): the transcribed builtins are their transcriptions
and `keccak256` grows msize as `expand` does (as `HypsRt`); assumed are
only the laws about builtins without a transcription: the frame law for
them (calls, `datacopy`, `log*`, `sstore`, ...: their writes as `bwrites`
bounds them), `selfdestruct` returning no value, and H-M6 for
`hd.slot_hash*`. -/
structure LawsRt (B : Oracle (Ctx W) Halt) : Prop where
  hT : TableRt K P B
  hGrow : ∀ s o l, K.grow s o l = expandSize s o l
  frameO : ∀ f la vs st st' outs ws, f ∉ names (W := W) K P → Consistent la vs → bwrites f la = some ws →
    B f vs st (.val st' outs) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt fmem st off v → FactAt fmem st' off v
  selfdestruct : ∀ vs st st' outs, ¬ B "selfdestruct" vs st (.val st' outs)
  slot64 : ∀ p a b st r, FactAt fmem st p a → FactAt fmem st (p + 32) b →
    B "hd.slot_hash" [p, 64] st r → B "hd.slot_hash_words" [a, b] st r
  slot32 : ∀ p a st r, FactAt fmem st p a → B "hd.slot_hash" [p, 32] st r → B "hd.slot_hash_word" [a] st r

variable {K P}

/-- **`MemFwd.Laws` holds of the runtime**, given `LawsRt` and that
`mload` does not halt (`hNoHalt`). The runtime's `mload` halts (out of
gas) at offsets of 2^31 or more, so `hNoHalt` is not a property of the
runtime but of the executions considered; `mload_rt` is the law that does
hold. -/
theorem laws_of_rt {B : Oracle (Ctx W) Halt} (H : LawsRt K P B)
    (hNoHalt : ∀ o st st' h, ¬ B "mload" [o] st (.halt st' h)) : MemFwd.Laws fmem B where
  mload o st r hb := by
    rcases mload_rt H.hT o st r hb with h | ⟨st', h, rfl, -⟩
    · exact h
    · exact absurd hb (hNoHalt o st st' h)
  mstore := mstore_rt H.hT
  frame f la vs st st' outs ws hc hw hb := by
    by_cases hf : f ∈ names (W := W) K P
    · exact frame_rt H.hT H.hGrow f la vs st st' outs ws hf hc hw hb
    · exact H.frameO f la vs st st' outs ws hf hc hw hb
  halt f vs st st' outs hf hb := by
    by_cases hs : f = "selfdestruct"
    · subst hs; exact H.selfdestruct vs st st' outs hb
    · refine halt_rt H.hT f vs st st' outs ?_ hb
      simp only [MemFwd.haltNames, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff,
        or_false] at hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rcases hf with h | h | h | h | h
      all_goals first | (exact absurd h hs) | (subst h; simp)
  mguard := mguard_rt H.hT
  slot64 := H.slot64
  slot32 := H.slot32

end laws

/-! ## The runtime frame as a byte-memory state

The pipeline theorems (`passes_correct`) are stated over states
`ScratchProof.MSt R`: a byte memory and the rest. `LSt W` is the runtime
frame in that shape (memory as bytes, `Rest W` the other fields of `Ctx W`),
and `liftBi` runs a frame transcription on it: memory is packed into u128
chunks (`chunksOf`, each byte read through its type, mod 256), the
transcription runs, and the result memory is the byte view of the result
chunks on the bytes the builtin may write (`wrange`) and the old bytes
elsewhere. On byte states this is the plain byte view of the runtime's
result (`table_wr`: the runtime changes no byte outside `wrange`). -/

section lift
open Hyperdrive.OutlineProof Hyperdrive.OutlineRtProof Hyperdrive.MemoryProof
open Hyperdrive.PipelineProof.MemFwd (FactAt Consistent bwrites overlaps)

theorem be_digit (f : Nat → Nat) (hf : ∀ j, f j < 256) (a : Nat) :
    ∀ n p, p < n → be f a n / 256 ^ (n - 1 - p) % 256 = f (a + p)
  | 0, p, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, h => by
    simp only [be]
    by_cases hp : p = n
    · subst hp
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      have := hf (a + p)
      omega
    · have e : n + 1 - 1 - p = (n - 1 - p) + 1 := by omega
      rw [e, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (be f a n * 256 + f (a + n)) / 256 = be f a n by
          rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (hf _), Nat.add_zero]]
      exact be_digit f hf a n p (by omega)

theorem be_lt (f : Nat → Nat) (hf : ∀ j, f j < 256) (a : Nat) : ∀ n, be f a n < 256 ^ n
  | 0 => by simp [be]
  | n + 1 => by
    simp only [be, Nat.pow_succ]
    have h1 := be_lt f hf a n
    have h2 := hf (a + n)
    calc be f a n * 256 + f (a + n) < be f a n * 256 + 256 := by omega
      _ = (be f a n + 1) * 256 := by rw [Nat.succ_mul]
      _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right _ h1

/-- Byte memory packed into big-endian u128 chunks, each byte read mod 256. -/
def chunksOf (m : Nat → Nat) (j : Nat) : Nat := be (fun a => m a % 256) (16 * j) 16

theorem byteOf_chunksOf (m : Nat → Nat) (a : Nat) : byteOf (chunksOf m) a = m a % 256 := by
  unfold byteOf chunksOf
  have := be_digit (fun a => m a % 256) (fun _ => Nat.mod_lt _ (by decide)) (16 * (a / 16)) 16 (a % 16)
    (Nat.mod_lt _ (by decide))
  rw [show 16 - 1 - a % 16 = 15 - a % 16 by omega] at this
  rw [this]
  congr 2
  omega

theorem chunksOf_chunked (m : Nat → Nat) : Chunked (chunksOf m) := by
  intro k
  rw [two128]
  exact be_lt _ (fun _ => Nat.mod_lt _ (by decide)) _ 16

variable {W α : Type} (K : Kec α) (P : Panics)

/-- The frame without its memory. -/
structure Rest (W : Type) where
  size : Nat
  kc : Nat → Option Nat
  f : LibCallProof.Frame
  w : W

/-- The runtime frame with byte memory. -/
abbrev LSt (W : Type) := Hyperdrive.ScratchProof.MSt (Rest W)

def toCtx (s : LSt W) : Ctx W := ⟨chunksOf s.mem, s.rest.size, s.rest.kc, s.rest.f, s.rest.w⟩

/-- A frame after a builtin that may write [t, t + len), back as bytes. -/
def ofCtx (s : LSt W) (t len : Nat) (c : Ctx W) : LSt W :=
  ⟨fun a => if t ≤ a ∧ a < t + len then byteOf c.mem a else s.mem a, ⟨c.size, c.kc, c.f, c.w⟩⟩

def liftRes (s : LSt W) (t len : Nat) : Res (Ctx W) Halt → Res (LSt W) Halt
  | .val c vs => .val (ofCtx s t len c) vs
  | .halt c h => .halt (ofCtx s t len c) h

/-- A frame transcription on byte states (on 256-bit arguments). -/
def liftBi (f : Name) (g : Bi W) (vs : List Word) (s : LSt W) (r : Res (LSt W) Halt) : Prop :=
  WsB vs ∧ ∃ r0, g vs (toCtx s) = some r0 ∧ r = liftRes s (wrange f vs).1 (wrange f vs).2 r0

/-- A value result. -/
def IsVal {St H : Type} : Res St H → Prop
  | .val _ _ => True
  | .halt _ _ => False

/-- **The transcribed builtins on byte states**: on the 20 names of
`table`, `B` is the lifted transcription, except that `mload`'s halt (out
of gas in `off32`, at offsets of 2^31 or more) is not a run. In the EVM
that `mload` also runs out of gas (expanding memory past 2^31 bytes costs
more than 2^42 gas); excluding it is what `Laws.mload`, which says `mload`
returns a value, needs. -/
def LiftRt (B : Oracle (LSt W) Halt) : Prop :=
  ∀ f g, (f, g) ∈ table (W := W) K P → ∀ vs s r,
    B f vs s r ↔ (liftBi f g vs s r ∧ (f = "mload" → IsVal r))

/-- On a byte state (every byte below 256), the lifted result is the byte
view of the runtime's: `ofCtx` adds nothing to the transcription. -/
theorem ofCtx_bytes (s : LSt W) (hs : ∀ a, s.mem a < 256) (t len : Nat) (c : Ctx W) (outs : List Word)
    (hw : WR (toCtx s) t len (.val c outs)) : (ofCtx s t len c).mem = byteOf c.mem := by
  funext a
  unfold ofCtx
  dsimp only
  split
  · rfl
  · rename_i ha
    rw [(hw c outs rfl).2 a ha]
    show s.mem a = byteOf (chunksOf s.mem) a
    rw [byteOf_chunksOf, Nat.mod_eq_of_lt (hs a)]

/-- Forwarding's view of byte states: each byte read mod 256 (as the
runtime's u128 chunks hold it), covered as in `fmem`. -/
def lmem : MemFwd.Mem (LSt W) := ⟨fun s a => s.mem a % 256, fun s o => o + 32 ≤ s.rest.size ∧ o < 2 ^ 31⟩

theorem lmem_toCtx (s : LSt W) : lmem.mem s = byteOf (toCtx s).mem := by
  funext a
  exact (byteOf_chunksOf s.mem a).symm

theorem lmem_ofCtx (s : LSt W) (t len : Nat) (c : Ctx W) (outs : List Word)
    (hw : WR (toCtx s) t len (.val c outs)) : lmem.mem (ofCtx s t len c) = byteOf c.mem := by
  funext a
  show (if t ≤ a ∧ a < t + len then byteOf c.mem a else s.mem a) % 256 = byteOf c.mem a
  split
  · exact Nat.mod_mod _ _
  · rename_i ha
    rw [(hw c outs rfl).2 a ha]
    exact (byteOf_chunksOf s.mem a).symm

theorem fact_toCtx {s : LSt W} {o v : Nat} : FactAt lmem s o v ↔ FactAt fmem (toCtx s) o v := by
  unfold FactAt
  rw [lmem_toCtx]
  rfl

theorem fact_ofCtx {s : LSt W} {t len : Nat} {c : Ctx W} {outs : List Word}
    (hw : WR (toCtx s) t len (.val c outs)) {o v : Nat} :
    FactAt lmem (ofCtx s t len c) o v ↔ FactAt fmem c o v := by
  unfold FactAt
  rw [lmem_ofCtx s t len c outs hw]
  rfl

/-! ### Forwarding's laws on byte states -/

variable {K P}

theorem lift_inv {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) {f : Name} {g : Bi W}
    (hg : (f, g) ∈ table (W := W) K P) {vs : List Word} {s : LSt W} {r : Res (LSt W) Halt}
    (hb : B f vs s r) :
    WsB vs ∧ ∃ r0, g vs (toCtx s) = some r0 ∧ r = liftRes s (wrange f vs).1 (wrange f vs).2 r0 :=
  ((hL f g hg vs s r).mp hb).1

theorem liftRes_val {s : LSt W} {t len : Nat} {r0 : Res (Ctx W) Halt} {s' : LSt W} {outs : List Word}
    (h : liftRes s t len r0 = .val s' outs) : ∃ c, r0 = .val c outs ∧ s' = ofCtx s t len c := by
  cases r0 with
  | val c vs =>
    simp only [liftRes, Res.val.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c, rfl, rfl⟩
  | halt c h' => simp [liftRes] at h

/-- **`mload` on byte states** (the corrected `Laws.mload`, as `mload_rt`). -/
theorem mload_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ o s r, B "mload" [o] s r →
      (∃ s' v, r = .val s' [v] ∧ FactAt lmem s' o v ∧ (lmem.cov s o → s' = s)) ∨
      (∃ s' h, r = .halt s' h ∧ ¬ lmem.cov s o) := by
  intro o s r hb
  obtain ⟨-, r0, he, rfl⟩ := lift_inv hL mem_table_mload hb
  have hwr : wrange "mload" [o] = (0, 0) := rfl
  rw [hwr]
  simp only [mloadR, Option.some.injEq] at he
  subst he
  by_cases ho : o < 2 ^ 31
  · simp only [ho, ↓reduceIte, liftRes]
    left
    have hw : WR (toCtx s) 0 0 (.val { toCtx s with size := expandSize (toCtx s).size o 32 }
        [Rt.load (OutlineRtProof.mc (toCtx s).mem) o]) :=
      wr_keep _ _ _ _ _ rfl (expandSize_ge (toCtx s).size o 32)
    refine ⟨_, _, rfl, (fact_ofCtx hw).mpr ⟨⟨expandSize_cov _ _ _ (by decide), ho⟩, ?_⟩, ?_⟩
    · show Spec.mload (byteOf (toCtx s).mem) o = Rt.load (OutlineRtProof.mc (toCtx s).mem) o
      rw [load_eq _ (mc_chunked _)]
      congr 1
      funext a
      exact (byteOf_mc _ a).symm
    · intro hc
      obtain ⟨m, ⟨sz, kc, fr, w⟩⟩ := s
      simp only [ofCtx, toCtx] at hc ⊢
      rw [expandSize_of_cov _ _ _ hc.1]
      congr 1
  · simp only [ho, ↓reduceIte, liftRes, oogH]
    right
    exact ⟨_, _, rfl, fun hc => ho hc.2⟩

/-- **`mstore` on byte states** (`Laws.mstore`). -/
theorem mstore_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ o v s s' outs, B "mstore" [o, v] s (.val s' outs) → FactAt lmem s' o v := by
  intro o v s s' outs hb
  obtain ⟨hws, r0, he, hr⟩ := lift_inv hL mem_table_mstore hb
  obtain ⟨c, rfl, rfl⟩ := liftRes_val hr.symm
  have hw : WR (toCtx s) (wrange "mstore" [o, v]).1 (wrange "mstore" [o, v]).2 (.val c outs) := by
    have e : wrange "mstore" [o, v] = (o, 32) := rfl
    rw [e]
    simp only [mstoreR, Option.some.injEq] at he
    rw [← he]
    apply wr_ite
    · exact wr_store _ _ _ (hws v (by simp)) _
    · exact wr_halt _ _ _ _ _
  exact (fact_ofCtx hw).mpr (mstoreR_fact o v (hws v (by simp)) _ c outs he)

/-- **The frame law on byte states**, for the transcribed builtins. -/
theorem frame_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) (hG : ∀ s o l, K.grow s o l = expandSize s o l) :
    ∀ f la vs s s' outs ws, f ∈ names (W := W) K P → Consistent la vs → bwrites f la = some ws →
      B f vs s (.val s' outs) →
      ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt lmem s off v → FactAt lmem s' off v := by
  intro f la vs s s' outs ws hf hc hw hb off v hs hfa
  obtain ⟨g, hg⟩ := mem_names hf
  obtain ⟨hwb, r0, he, hr⟩ := lift_inv hL hg hb
  obtain ⟨c, rfl, rfl⟩ := liftRes_val hr.symm
  have hwr := table_wr K P hG f g hg vs _ _ hwb he
  have hfa' := fact_toCtx.mp hfa
  obtain ⟨hsz, hm⟩ := hwr c outs rfl
  exact (fact_ofCtx hwr).mpr
    (fact_keep hsz (fun a h1 h2 => hm a (bwrites_disj f la vs ws hc hw off hfa'.1.2 hs a h1 h2)) hfa')

theorem halt_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ f vs s s' outs, f ∈ ["return", "revert", "stop", "invalid"] → ¬ B f vs s (.val s' outs) := by
  intro f vs s s' outs hf hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  obtain ⟨g, hg, hh⟩ := halt_shape (W := W) (K := K) (P := P) f hf
  obtain ⟨-, r0, he, hr⟩ := lift_inv hL hg hb
  obtain ⟨c, rfl, -⟩ := liftRes_val hr.symm
  obtain ⟨_, _, e⟩ := hh vs _ _ he
  cases e

theorem mguard_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ x s s' outs, B "memoryguard" [x] s (.val s' outs) → outs = [x] := by
  intro x s s' outs hb
  obtain ⟨-, r0, he, hr⟩ := lift_inv hL mem_table_mguard hb
  obtain ⟨c, rfl, -⟩ := liftRes_val hr.symm
  simp only [memoryguardR, Option.some.injEq, Res.val.injEq] at he
  exact he.2.symm

variable (K P)

/-- **Forwarding's laws on byte states, narrowed**: as `LawsRt`, with the
transcribed builtins lifted (`LiftRt`). -/
structure LawsLift (B : Oracle (LSt W) Halt) : Prop where
  hL : LiftRt K P B
  hGrow : ∀ s o l, K.grow s o l = expandSize s o l
  frameO : ∀ f la vs s s' outs ws, f ∉ names (W := W) K P → Consistent la vs → bwrites f la = some ws →
    B f vs s (.val s' outs) →
    ∀ off v, (∀ r ∈ ws, overlaps off r = false) → FactAt lmem s off v → FactAt lmem s' off v
  selfdestruct : ∀ vs s s' outs, ¬ B "selfdestruct" vs s (.val s' outs)
  slot64 : ∀ p a b s r, FactAt lmem s p a → FactAt lmem s (p + 32) b →
    B "hd.slot_hash" [p, 64] s r → B "hd.slot_hash_words" [a, b] s r
  slot32 : ∀ p a s r, FactAt lmem s p a → B "hd.slot_hash" [p, 32] s r → B "hd.slot_hash_word" [a] s r

variable {K P}

/-- `mload` does not halt on byte states (`LiftRt` excludes its
out-of-gas halt). -/
theorem mload_noHalt {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ o s s' h, ¬ B "mload" [o] s (.halt s' h) := fun o s _ _ hb =>
  ((hL _ _ mem_table_mload [o] s _).mp hb).2 rfl

/-- **`MemFwd.Laws` holds of the runtime** on byte states. -/
theorem laws_of_lift {B : Oracle (LSt W) Halt} (H : LawsLift K P B) : MemFwd.Laws lmem B where
  mload o s r hb := by
    rcases mload_lift H.hL o s r hb with h | ⟨s', h, rfl, -⟩
    · exact h
    · exact absurd hb (mload_noHalt H.hL o s s' h)
  mstore := mstore_lift H.hL
  frame f la vs s s' outs ws hc hw hb := by
    by_cases hf : f ∈ names (W := W) K P
    · exact frame_lift H.hL H.hGrow f la vs s s' outs ws hf hc hw hb
    · exact H.frameO f la vs s s' outs ws hf hc hw hb
  halt f vs s s' outs hf hb := by
    by_cases hs : f = "selfdestruct"
    · subst hs; exact H.selfdestruct vs s s' outs hb
    · refine halt_lift H.hL f vs s s' outs ?_ hb
      simp only [MemFwd.haltNames, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff,
        or_false] at hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rcases hf with h | h | h | h | h
      all_goals first | (exact absurd h hs) | (subst h; simp)
  mguard := mguard_lift H.hL
  slot64 := H.slot64
  slot32 := H.slot32

/-! ### Dead scratch stores on byte states -/

section scratch
open Hyperdrive.ScratchProof (Agree ResAgree readsL killsL killsN haltsB lor lminus L0 LAll)

/-- Memory covers 96 bytes. -/
def bigL (r : Rest W) : Prop := 96 ≤ r.size

theorem mem_table_mstore' : ("mstore", mstoreR P) ∈ table (W := W) K P := by simp [table]

/-- **`ScratchHyp.store` on byte states.** -/
theorem store_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ p v s r, bigL s.rest → p ≤ 32 → B "mstore" [p, v] s r →
      r = .val ⟨Spec.mstore s.mem p v, s.rest⟩ [] := by
  intro p v s r hb hp hB
  obtain ⟨hws, r0, he, rfl⟩ := lift_inv hL mem_table_mstore hB
  have hv : v < 2 ^ 256 := hws v (by simp)
  have e : wrange "mstore" [p, v] = (p, 32) := rfl
  rw [e]
  have hp31 : p < 2 ^ 31 := Nat.lt_of_le_of_lt hp (by decide)
  simp only [mstoreR, Option.some.injEq, hp31, ↓reduceIte] at he
  subst he
  obtain ⟨m, ⟨sz, kc, fr, w⟩⟩ := s
  unfold bigL at hb
  simp only [liftRes, ofCtx, toCtx] at hb ⊢
  rw [expandSize_of_cov sz p 32 (Nat.le_trans (Nat.add_le_add_right hp 32) (Nat.le_trans (by decide) hb))]
  congr 2
  funext a
  rw [store_eq _ _ _ hv]
  unfold Spec.mstore
  split
  · simp
  · rfl

/-- **`ScratchHyp.fp` on byte states.** -/
theorem fp_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) :
    ∀ vs s s1 vs1, B "mstore" (64 :: vs) s (.val s1 vs1) → bigL s1.rest := by
  intro vs s s1 vs1 hB
  obtain ⟨-, r0, he, hr⟩ := lift_inv hL mem_table_mstore hB
  obtain ⟨c, rfl, rfl⟩ := liftRes_val hr.symm
  rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp only [mstoreR, reduceCtorEq] at he
  simp only [Option.some.injEq, show (64 : Nat) < 2 ^ 31 by decide, ↓reduceIte, Res.val.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact expandSize_cov _ 64 32 (by decide)

/-- **`ScratchHyp.grow` on byte states**, for the transcribed builtins. -/
theorem grow_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) (hG : ∀ s o l, K.grow s o l = expandSize s o l) :
    ∀ f vs s s1 vs1, f ∈ names (W := W) K P → B f vs s (.val s1 vs1) → bigL s.rest → bigL s1.rest := by
  intro f vs s s1 vs1 hf hB hb
  obtain ⟨g, hg⟩ := mem_names hf
  obtain ⟨hwb, r0, he, hr⟩ := lift_inv hL hg hB
  obtain ⟨c, rfl, rfl⟩ := liftRes_val hr.symm
  exact Nat.le_trans hb (table_wr K P hG f g hg vs _ _ hwb he c vs1 rfl).1

/-! #### Noninterference (S1-S3) -/

/-- The bytes `ni` assumes agree: live ones not killed, and the read ones. -/
def X (f : Name) (vs : List Word) (L : Hyperdrive.ScratchProof.Live) : Hyperdrive.ScratchProof.Live :=
  lor (lminus (if haltsB f then L0 else L) (killsL f (vs.map some))) (readsL f (vs.map some))

/-- Results of a transcription from two byte states, related as `ni`
requires after the lift. -/
def RA (s s' : LSt W) (L : Hyperdrive.ScratchProof.Live) (t len : Nat) (x y : Res (Ctx W) Halt) : Prop :=
  ResAgree L (liftRes s t len x) (liftRes s' t len y)

def SameF (c c' : Ctx W) : Prop := c.size = c'.size ∧ c.kc = c'.kc ∧ c.f = c'.f ∧ c.w = c'.w

theorem ra_ite {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {t len : Nat} {c : Prop} [Decidable c]
    {a b a' b' : Res (Ctx W) Halt} (ha : c → RA s s' L t len a a') (hb : ¬ c → RA s s' L t len b b') :
    RA s s' L t len (if c then a else b) (if c then a' else b') := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem ra_val {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {t len : Nat} {c c' : Ctx W} {vs vs' : List Word}
    (hf : SameF c c') (hv : vs = vs')
    (hin : ∀ a, t ≤ a → a < t + len → (64 ≤ a ∨ L a = true) → byteOf c.mem a = byteOf c'.mem a)
    (hout : ∀ a, ¬ (t ≤ a ∧ a < t + len) → (64 ≤ a ∨ L a = true) → s.mem a = s'.mem a) :
    RA s s' L t len (.val c vs) (.val c' vs') := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨hv.symm, ?_, ?_⟩
  · show (⟨c.size, c.kc, c.f, c.w⟩ : Rest W) = ⟨c'.size, c'.kc, c'.f, c'.w⟩
    rw [h1, h2, h3, h4]
  · intro a ha
    show (if t ≤ a ∧ a < t + len then byteOf c.mem a else s.mem a) =
      (if t ≤ a ∧ a < t + len then byteOf c'.mem a else s'.mem a)
    split
    · rename_i h; exact hin a h.1 h.2 ha
    · rename_i h; exact hout a h ha

theorem ra_halt {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {t len : Nat} {c c' : Ctx W} {h h' : Halt}
    (hf : SameF c c') (hh : h = h')
    (hin : ∀ a, t ≤ a → a < t + len → 64 ≤ a → byteOf c.mem a = byteOf c'.mem a)
    (hout : ∀ a, ¬ (t ≤ a ∧ a < t + len) → 64 ≤ a → s.mem a = s'.mem a) :
    RA s s' L t len (.halt c h) (.halt c' h') := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨hh.symm, ?_, ?_⟩
  · show (⟨c.size, c.kc, c.f, c.w⟩ : Rest W) = ⟨c'.size, c'.kc, c'.f, c'.w⟩
    rw [h1, h2, h3, h4]
  · intro a ha
    have ha' : 64 ≤ a := by
      rcases ha with ha | ha
      · exact ha
      · cases ha
    show (if t ≤ a ∧ a < t + len then byteOf c.mem a else s.mem a) =
      (if t ≤ a ∧ a < t + len then byteOf c'.mem a else s'.mem a)
    split
    · rename_i h; exact hin a h.1 h.2 ha'
    · rename_i h; exact hout a h ha'

/-- The per-builtin noninterference statement, before the lift. -/
def NIg (f : Name) (g : Bi W) : Prop :=
  ∀ vs (s s' : LSt W) L r0, WsB vs → g vs (toCtx s) = some r0 → Agree (X f vs L) s s' →
    ∃ r0', g vs (toCtx s') = some r0' ∧ RA s s' L (wrange f vs).1 (wrange f vs).2 r0 r0'

theorem X_keep {f : Name} {vs : List Word} {L : Hyperdrive.ScratchProof.Live} (hh : haltsB f = false)
    (hk : killsL f (vs.map some) = L0) {a : Nat} (ha : L a = true) : X f vs L a = true := by
  simp [X, lor, lminus, hh, hk, ha, L0]

theorem X_reads {f : Name} {vs : List Word} {L : Hyperdrive.ScratchProof.Live} {a : Nat}
    (ha : readsL f (vs.map some) a = true) : X f vs L a = true := by
  simp [X, lor, ha]

theorem wordsAt_in {p n a : Nat} (h1 : p ≤ a) (h2 : a < p + n) (h3 : a < 64) :
    Hyperdrive.ScratchProof.wordsAt (some p) (some n) a = true := by
  simp only [Hyperdrive.ScratchProof.wordsAt]
  by_cases hn : n = 0
  · omega
  · simp only [hn, ↓reduceIte]
    split
    · rfl
    · simp [Hyperdrive.ScratchProof.span]; omega

/-- Bytes at 64 and above always agree. -/
theorem agree64 {L : Hyperdrive.ScratchProof.Live} {s s' : LSt W} (hA : Agree L s s') (a : Nat) (h : 64 ≤ a) :
    s.mem a = s'.mem a := hA.2 a (Or.inl h)

/-- Agreement on a byte range, from agreement on what was read. -/
theorem agree_range {L : Hyperdrive.ScratchProof.Live} {s s' : LSt W} (hA : Agree L s s') (o l : Nat)
    (hr : ∀ a, o ≤ a → a < o + l → a < 64 → L a = true) : ∀ a, o ≤ a → a < o + l → s.mem a = s'.mem a := by
  intro a h1 h2
  by_cases h : 64 ≤ a
  · exact agree64 hA a h
  · exact hA.2 a (Or.inr (hr a h1 h2 (by omega)))

theorem ra_refl (s : LSt W) (L : Hyperdrive.ScratchProof.Live) (t len : Nat) (x : Res (Ctx W) Halt) :
    RA s s L t len x x := by
  cases x <;> exact ⟨rfl, Hyperdrive.ScratchProof.agree_refl _ _⟩

/-- A halt from frames whose memory is still the input's. -/
theorem ra_halt_in {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {t len : Nat} {c c' : Ctx W} {h : Halt}
    (hf : SameF c c') (hm : c.mem = chunksOf s.mem) (hm' : c'.mem = chunksOf s'.mem)
    (h64 : ∀ a, 64 ≤ a → s.mem a = s'.mem a) : RA s s' L t len (.halt c h) (.halt c' h) :=
  ra_halt hf rfl (fun a _ _ ha => by rw [hm, hm', byteOf_chunksOf, byteOf_chunksOf, h64 a ha])
    (fun a _ ha => h64 a ha)

/-- A value from frames whose memory is still the input's (no write). -/
theorem ra_val_in {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {t len : Nat} {c c' : Ctx W}
    {vs vs' : List Word} (hf : SameF c c') (hv : vs = vs') (hlen : len = 0)
    (hout : ∀ a, (64 ≤ a ∨ L a = true) → s.mem a = s'.mem a) : RA s s' L t len (.val c vs) (.val c' vs') :=
  ra_val hf hv (fun a h1 h2 => by omega) (fun a _ ha => hout a ha)

/-- `copyX` from two frames whose memory is the input's: the copied bytes
do not depend on the destination memory. -/
theorem ra_copyX {s s' : LSt W} {L : Hyperdrive.ScratchProof.Live} {st0 st0' : Ctx W}
    (hf : SameF st0 st0') (hm : st0.mem = chunksOf s.mem) (hm' : st0'.mem = chunksOf s'.mem)
    (sc : Nat → Nat) (srcLen t srcOff len : Nat)
    (hout : ∀ a, ¬ (t ≤ a ∧ a < t + len) → (64 ≤ a ∨ L a = true) → s.mem a = s'.mem a)
    (h64 : ∀ a, 64 ≤ a → s.mem a = s'.mem a) :
    RA s s' L t len (copyX P st0 sc srcLen t srcOff len) (copyX P st0' sc srcLen t srcOff len) := by
  unfold copyX
  rw [← hf.1]
  apply ra_ite
  · intro _
    refine ra_val ⟨by simp only [copyIn, hf.1], hf.2.1, hf.2.2.1, hf.2.2.2⟩ rfl ?_ hout
    intro a h1 h2 _
    exact copy_rel _ _ _ _ _ _ _ a ⟨h1, h2⟩
  · intro _
    exact ra_halt_in hf hm hm' h64

/-! Per builtin. Both states have the same rest (`Agree`); `rcases` puts
them as `⟨m, rest⟩` and `⟨m', rest⟩`. -/

theorem ni_of (f : Name) (g : Bi W)
    (h : ∀ vs m m' (rest : Rest W) L r0, WsB vs → g vs (toCtx ⟨m, rest⟩) = some r0 →
      (∀ a, (64 ≤ a ∨ X f vs L a = true) → m a = m' a) →
      ∃ r0', g vs (toCtx ⟨m', rest⟩) = some r0' ∧
        RA ⟨m, rest⟩ ⟨m', rest⟩ L (wrange f vs).1 (wrange f vs).2 r0 r0') : NIg f g := by
  intro vs s s' L r0 hw he hA
  obtain ⟨m, rest⟩ := s
  obtain ⟨m', rest'⟩ := s'
  obtain ⟨hr, hAm⟩ := hA
  simp only at hr
  subst hr
  exact h vs m m' rest L r0 hw he hAm

theorem ni_msize : NIg (W := W) "msize" msizeR := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold msizeR at he
  rcases vs with _ | ⟨_, _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  refine ⟨_, rfl, ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun a ha => ?_⟩
  rcases ha with ha | ha
  · exact hAm a (Or.inl ha)
  · exact hAm a (Or.inr (X_keep rfl rfl ha))

/-- The live bytes of a builtin that kills nothing and does not halt agree. -/
theorem keep_of {f : Name} {vs : List Word} {L : Hyperdrive.ScratchProof.Live} {m m' : Nat → Nat}
    (hh : haltsB f = false) (hk : killsL f (vs.map some) = L0)
    (hAm : ∀ a, (64 ≤ a ∨ X f vs L a = true) → m a = m' a) :
    ∀ a, (64 ≤ a ∨ L a = true) → m a = m' a := by
  intro a ha
  rcases ha with ha | ha
  · exact hAm a (Or.inl ha)
  · exact hAm a (Or.inr (X_keep hh hk ha))

theorem ni_memoryguard : NIg (W := W) "memoryguard" memoryguardR := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold memoryguardR at he
  rcases vs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  exact ⟨_, rfl, ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (keep_of rfl rfl hAm)⟩

theorem ni_callvalue : NIg (W := W) "callvalue" callvalueR := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold callvalueR at he
  rcases vs with _ | ⟨_, _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  exact ⟨_, rfl, ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (keep_of rfl rfl hAm)⟩

theorem ni_calldataload : NIg (W := W) "calldataload" calldataloadR := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold calldataloadR at he
  rcases vs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  exact ⟨_, rfl, ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (keep_of rfl rfl hAm)⟩

theorem ni_len (f : Name) (hh : haltsB f = false) (hk : killsN f = 0) (hw0 : wrange f [] = (0, 0))
    (sel : LibCallProof.Frame → LibCallProof.Bytes) : NIg (W := W) f (lenR sel) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold lenR at he
  rcases vs with _ | ⟨_, _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  rw [hw0]
  exact ⟨_, rfl, ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (keep_of hh (by simp [killsL, hk]) hAm)⟩

theorem ni_haltN (f : Name) (h : Halt) : NIg (W := W) f (haltNR h) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold haltNR at he
  rcases vs with _ | ⟨_, _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  exact ⟨_, rfl, ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun a ha => hAm a (Or.inl ha))⟩

theorem load_chunks (m : Nat → Nat) (p : Nat) :
    Rt.load (OutlineRtProof.mc (chunksOf m)) p = Spec.mload (fun a => m a % 256) p := by
  rw [load_eq _ (mc_chunked _)]
  congr 1
  funext a
  rw [byteOf_mc, byteOf_chunksOf]

theorem ni_mload : NIg (W := W) "mload" (mloadR P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold mloadR at he
  rcases vs with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have e : wrange "mload" [p] = (0, 0) := rfl
  rw [e]
  refine ⟨_, rfl, ra_ite (fun _ => ra_val_in ⟨rfl, rfl, rfl, rfl⟩ ?_ rfl (keep_of rfl rfl hAm))
    (fun _ => ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun a ha => hAm a (Or.inl ha)))⟩
  have hr : ∀ a, p ≤ a → a < p + 32 → m a = m' a := by
    intro a h1 h2
    by_cases h : 64 ≤ a
    · exact hAm a (Or.inl h)
    · exact hAm a (Or.inr (X_reads (wordsAt_in h1 h2 (Nat.lt_of_not_le h))))
  show [Rt.load (OutlineRtProof.mc (chunksOf m)) p] = [Rt.load (OutlineRtProof.mc (chunksOf m')) p]
  rw [load_chunks, load_chunks, PassesProof.mload_frame _ _ _ (fun a h1 h2 => by rw [hr a h1 h2])]

theorem kills_out (n p v a : Nat) (ha : ¬ (p ≤ a ∧ a < p + n)) :
    Hyperdrive.ScratchProof.killsAt n [some p, some v] a = false := by
  simp only [Hyperdrive.ScratchProof.killsAt]
  split
  · rfl
  · simp only [Hyperdrive.ScratchProof.span, decide_eq_false_iff_not]
    omega

theorem ni_mstore : NIg (W := W) "mstore" (mstoreR P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold mstoreR at he
  rcases vs with _ | ⟨p, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have hv : v < 2 ^ 256 := hw v (by simp)
  have e : wrange "mstore" [p, v] = (p, 32) := rfl
  rw [e]
  have hout : ∀ a, ¬ (p ≤ a ∧ a < p + 32) → (64 ≤ a ∨ L a = true) → m a = m' a := by
    intro a hn ha
    rcases ha with ha | ha
    · exact hAm a (Or.inl ha)
    · refine hAm a (Or.inr ?_)
      have hk : killsL "mstore" [some p, some v] a = false := kills_out 32 p v a hn
      have hh : haltsB "mstore" = false := rfl
      have hr : readsL "mstore" [some p, some v] = L0 := rfl
      simp [X, lor, lminus, hh, hr, hk, ha, L0]
  refine ⟨_, rfl, ra_ite (fun _ => ra_val ⟨rfl, rfl, rfl, rfl⟩ rfl ?_ hout)
    (fun _ => ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun a ha => hAm a (Or.inl ha)))⟩
  intro a h1 h2 _
  show byteOf (Rt.store (chunksOf m) p v) a = byteOf (Rt.store (chunksOf m') p v) a
  rw [store_eq _ _ _ hv, store_eq _ _ _ hv]
  simp [Spec.mstore, h1, h2]

theorem ni_mstore8 : NIg (W := W) "mstore8" (mstore8R P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold mstore8R at he
  rcases vs with _ | ⟨p, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have e : wrange "mstore8" [p, v] = (p, 1) := rfl
  rw [e]
  have hout : ∀ a, ¬ (p ≤ a ∧ a < p + 1) → (64 ≤ a ∨ L a = true) → m a = m' a := by
    intro a hn ha
    rcases ha with ha | ha
    · exact hAm a (Or.inl ha)
    · refine hAm a (Or.inr ?_)
      have hk : killsL "mstore8" [some p, some v] a = false := kills_out 1 p v a hn
      have hh : haltsB "mstore8" = false := rfl
      have hr : readsL "mstore8" [some p, some v] = L0 := rfl
      simp [X, lor, lminus, hh, hr, hk, ha, L0]
  refine ⟨_, rfl, ra_ite (fun _ => ra_val ⟨rfl, rfl, rfl, rfl⟩ rfl ?_ hout)
    (fun _ => ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun a ha => hAm a (Or.inl ha)))⟩
  intro a h1 h2 _
  show byteOf (Rt.storeByte (chunksOf m) p (v % 256)) a = byteOf (Rt.storeByte (chunksOf m') p (v % 256)) a
  rw [storeByte_eq _ _ _ (Nat.mod_lt _ (by decide)), storeByte_eq _ _ _ (Nat.mod_lt _ (by decide))]
  have : a = p := by omega
  simp [this]

theorem ni_copy (f : Name) (hh : haltsB f = false) (hk : killsN f = 0)
    (hw0 : ∀ t fr s, wrange f [t, fr, s] = (t, s)) (sel : LibCallProof.Frame → LibCallProof.Bytes) :
    NIg (W := W) f (copyR P sel) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold copyR at he
  rcases vs with _ | ⟨t, _ | ⟨fr, _ | ⟨sz, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  rw [hw0]
  have hkeep := keep_of hh (by simp [killsL, hk]) hAm
  have h64 : ∀ a, 64 ≤ a → m a = m' a := fun a ha => hAm a (Or.inl ha)
  refine ⟨_, rfl, ?_⟩
  apply ra_ite
  · intro _
    apply ra_ite
    · intro hs0
      exact ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl hs0 hkeep
    · intro _
      apply ra_ite
      · intro _
        refine ra_copyX ?_ ?_ ?_ _ _ _ _ _ ?_ h64
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · rfl
        · rfl
        · exact fun a _ ha => hkeep a ha
      · intro _
        exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
  · intro _
    exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64

theorem ni_returndatacopy : NIg (W := W) "returndatacopy" (returndatacopyR P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold returndatacopyR at he
  rcases vs with _ | ⟨t, _ | ⟨fr, _ | ⟨sz, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have e : wrange "returndatacopy" [t, fr, sz] = (t, sz) := rfl
  rw [e]
  have hkeep := keep_of (f := "returndatacopy") (vs := [t, fr, sz]) rfl rfl hAm
  have h64 : ∀ a, 64 ≤ a → m a = m' a := fun a ha => hAm a (Or.inl ha)
  refine ⟨_, rfl, ?_⟩
  apply ra_ite
  · intro _
    exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
  · intro _
    apply ra_ite
    · intro _
      apply ra_ite
      · intro hs0
        exact ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl hs0 hkeep
      · intro _
        apply ra_ite
        · intro _
          refine ra_copyX ?_ ?_ ?_ _ _ _ _ _ ?_ h64
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · rfl
          · rfl
          · exact fun a _ ha => hkeep a ha
        · intro _
          exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
    · intro _
      exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64

/-- A builtin that may read all memory (S1 is everything): both states
are the same. -/
theorem ni_all (f : Name) (g : Bi W) (hr : ∀ a, readsL f a = LAll) : NIg (W := W) f g := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  have : m = m' := funext fun a => hAm a (Or.inr (X_reads (by rw [hr]; rfl)))
  subst this
  exact ⟨r0, he, ra_refl _ _ _ _ _⟩

/-- Memory read through chunks is equal where the bytes are. -/
theorem read_chunks (m m' : Nat → Nat) (o l : Nat) (h : ∀ a, o ≤ a → a < o + l → m a = m' a) :
    Rt.read (chunksOf m) o l = Rt.read (chunksOf m') o l :=
  read_det _ _ (chunksOf_chunked _) (chunksOf_chunked _) o l
    (fun i hi => by rw [byteOf_chunksOf, byteOf_chunksOf, h (o + i) (by omega) (by omega)])

/-- Bytes in a range read by the builtin (`wordsAt`) agree. -/
theorem agree_read {f : Name} {vs : List Word} {L : Hyperdrive.ScratchProof.Live} {m m' : Nat → Nat}
    (hAm : ∀ a, (64 ≤ a ∨ X f vs L a = true) → m a = m' a) (o l : Nat)
    (hr : readsL f (vs.map some) = Hyperdrive.ScratchProof.wordsAt (some o) (some l)) :
    ∀ a, o ≤ a → a < o + l → m a = m' a := by
  intro a h1 h2
  by_cases h : 64 ≤ a
  · exact hAm a (Or.inl h)
  · exact hAm a (Or.inr (X_reads (by rw [hr]; exact wordsAt_in h1 h2 (Nat.lt_of_not_le h))))

theorem ni_mcopy : NIg (W := W) "mcopy" (mcopyR P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold mcopyR at he
  rcases vs with _ | ⟨t, _ | ⟨fr, _ | ⟨sz, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have e : wrange "mcopy" [t, fr, sz] = (t, sz) := rfl
  rw [e]
  have hkeep := keep_of (f := "mcopy") (vs := [t, fr, sz]) rfl rfl hAm
  have h64 : ∀ a, 64 ≤ a → m a = m' a := fun a ha => hAm a (Or.inl ha)
  have hread := read_chunks m m' fr sz (agree_read hAm fr sz rfl)
  refine ⟨_, rfl, ?_⟩
  simp only [toCtx]
  rw [← hread]
  apply ra_ite
  · intro _
    apply ra_ite
    · intro hs0
      exact ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl hs0 hkeep
    · intro _
      apply ra_ite
      · intro _
        apply ra_ite
        · intro _
          refine ra_copyX ?_ ?_ ?_ _ _ _ _ _ ?_ h64
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · rfl
          · rfl
          · exact fun a _ ha => hkeep a ha
        · intro _
          exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
      · intro _
        exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
  · intro _
    exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64

theorem ni_halt (f : Name) (mk : LibCallProof.Bytes → Halt)
    (hr : ∀ p s, readsL f [some p, some s] = Hyperdrive.ScratchProof.wordsAt (some p) (some s))
    (hw0 : ∀ p s, wrange f [p, s] = (0, 0)) : NIg (W := W) f (haltR P mk) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold haltR at he
  rcases vs with _ | ⟨p, _ | ⟨sz, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  rw [hw0]
  have h64 : ∀ a, 64 ≤ a → m a = m' a := fun a ha => hAm a (Or.inl ha)
  have hread := read_chunks m m' p sz (agree_read hAm p sz (hr p sz))
  refine ⟨_, rfl, ?_⟩
  simp only [toCtx]
  rw [← hread]
  apply ra_ite
  · intro _
    apply ra_ite
    · intro _
      exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
    · intro _
      apply ra_ite
      · intro _
        apply ra_ite
        · intro _
          exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
        · intro _
          exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
      · intro _
        exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
  · intro _
    exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64

/-- What `keccak256` hashes: `K.inp` reads only the bytes [o, o + l)
(it is `memory::read(o, l)`). -/
def InpLocal (K : Kec α) : Prop :=
  ∀ c c' o l, (∀ a, o ≤ a → a < o + l → byteOf c a = byteOf c' a) → K.inp c o l = K.inp c' o l

theorem ni_keccak (hI : InpLocal K) : NIg (W := W) "keccak256" (keccakR K P) := by
  apply ni_of
  intro vs m m' rest L r0 hw he hAm
  unfold keccakR at he
  rcases vs with _ | ⟨p, _ | ⟨n, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  have e : wrange "keccak256" [p, n] = (0, 0) := rfl
  rw [e]
  have hkeep := keep_of (f := "keccak256") (vs := [p, n]) rfl rfl hAm
  have h64 : ∀ a, 64 ≤ a → m a = m' a := fun a ha => hAm a (Or.inl ha)
  have hb := agree_read hAm p n rfl
  have hinp : K.inp (chunksOf m) p n = K.inp (chunksOf m') p n :=
    hI _ _ p n (fun a h1 h2 => by rw [byteOf_chunksOf, byteOf_chunksOf, hb a h1 h2])
  refine ⟨_, rfl, ?_⟩
  simp only [toCtx, keccakRes]
  rw [← hinp]
  apply ra_ite
  · intro _
    apply ra_ite
    · intro _
      exact ra_val_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hkeep
    · intro _
      exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64
  · intro _
    exact ra_halt_in ⟨rfl, rfl, rfl, rfl⟩ rfl rfl h64

/-- **Noninterference of every transcribed builtin** (S1-S3): each reads
only its S1 bytes (`readsL`) and the rest of the frame, writes the bytes
of its S2 set (`killsL`) the same way in both runs, and leaves the others.
`keccak256` needs `InpLocal` (what it hashes is the bytes it reads). -/
theorem table_ni (hI : InpLocal K) (f : Name) (g : Bi W) (hg : (f, g) ∈ table (W := W) K P) : NIg f g := by
  simp only [table, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ni_mload
  · exact ni_mstore
  · exact ni_mstore8
  · exact ni_msize
  · exact ni_mcopy
  · exact ni_memoryguard
  · exact ni_callvalue
  · exact ni_calldataload
  · exact ni_len _ rfl rfl rfl _
  · exact ni_copy _ rfl rfl (fun _ _ _ => rfl) _
  · exact ni_len _ rfl rfl rfl _
  · exact ni_returndatacopy
  · exact ni_len _ rfl rfl rfl _
  · exact ni_copy _ rfl rfl (fun _ _ _ => rfl) _
  · exact ni_all _ _ (fun _ => rfl)
  · exact ni_keccak hI
  · exact ni_halt _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  · exact ni_halt _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  · exact ni_haltN _ _
  · exact ni_haltN _ _

/-- **`ScratchHyp.ni` on byte states**, for the transcribed builtins. -/
theorem ni_lift {B : Oracle (LSt W) Halt} (hL : LiftRt K P B) (hI : InpLocal K) :
    ∀ f vs s s' r L, f ∈ names (W := W) K P → B f vs s r → Agree (X f vs L) s s' →
      ∃ r', B f vs s' r' ∧ ResAgree L r r' := by
  intro f vs s s' r L hf hb hA
  obtain ⟨g, hg⟩ := mem_names hf
  obtain ⟨hw, r0, he, rfl⟩ := lift_inv hL hg hb
  obtain ⟨r0', he', hra⟩ := table_ni hI f g hg vs s s' L r0 hw he hA
  refine ⟨_, (hL f g hg vs s' _).mpr ⟨⟨hw, r0', he', rfl⟩, fun hm => ?_⟩, hra⟩
  have hv := ((hL f g hg vs s _).mp hb).2 hm
  have hra' : ResAgree L (liftRes s (wrange f vs).1 (wrange f vs).2 r0)
      (liftRes s' (wrange f vs).1 (wrange f vs).2 r0') := hra
  revert hv hra'
  generalize liftRes s (wrange f vs).1 (wrange f vs).2 r0 = x
  generalize liftRes s' (wrange f vs).1 (wrange f vs).2 r0' = y
  intro hv hra'
  cases x with
  | val _ _ =>
    cases y with
    | val _ _ => trivial
    | halt _ _ => exact hra'.elim
  | halt _ _ => exact hv.elim

variable (K P)

/-- **Dead-scratch-store elimination's hypotheses on byte states,
narrowed**: the transcribed builtins are lifted (`LiftRt`), keccak256's
`expand` and input are the runtime's (`hGrow`, `hInp`); assumed only for
the builtins without a transcription: noninterference (`niO`: calls,
`log*`, `create*`, `hd.slot_hash`, `sstore`, ...), not shrinking memory
(`growO`) and `pop` doing nothing. -/
structure ScratchLift (B : Oracle (LSt W) Halt) : Prop where
  hL : LiftRt K P B
  hGrow : ∀ s o l, K.grow s o l = expandSize s o l
  hInp : InpLocal K
  niO : ∀ f vs s s' r L, f ∉ names (W := W) K P → B f vs s r → Agree (X f vs L) s s' →
    ∃ r', B f vs s' r' ∧ ResAgree L r r'
  growO : ∀ f vs s s1 vs1, f ∉ names (W := W) K P → B f vs s (.val s1 vs1) → bigL s.rest → bigL s1.rest
  pop : ∀ v s, B "pop" [v] s (.val s [])

variable {K P}

/-- **`ScratchHyp` holds of the runtime** on byte states. -/
theorem scratchHyp_of_lift {B : Oracle (LSt W) Halt} (H : ScratchLift K P B) :
    Hyperdrive.ScratchProof.ScratchHyp B bigL where
  ni f vs s s' r L hb hA := by
    by_cases hf : f ∈ names (W := W) K P
    · exact ni_lift H.hL H.hInp f vs s s' r L hf hb hA
    · exact H.niO f vs s s' r L hf hb hA
  grow f vs s s1 vs1 hb hg := by
    by_cases hf : f ∈ names (W := W) K P
    · exact grow_lift H.hL H.hGrow f vs s s1 vs1 hf hb hg
    · exact H.growO f vs s s1 vs1 hf hb hg
  fp := fp_lift H.hL
  store := store_lift H.hL
  pop := H.pop

end scratch

/-! ## The pass pipeline on the runtime -/

/-- **The passes are correct on the runtime frame**: `passes_correct`
with `FoldPure`, `Laws` and `ScratchHyp` derived from the transcriptions
(`FoldRt`, `LawsLift`, `ScratchLift`): only the builtins without a
transcription, `keccak256`'s input model (`InpLocal`, `hGrow`) and the
exclusion of `mload`'s out-of-gas halt (`LiftRt`) remain assumed. -/
theorem passes_correct_rt {B : Oracle (LSt W) Halt} (hF : FoldRt B) (hL : LawsLift K P B)
    (hS : ScratchLift K P B)
    (k : Nat) (p : Program) :
    Simulates B Eq Hyperdrive.ScratchProof.ScratchEq p (passesProg k p) :=
  passes_correct (M := lmem) (foldPure_of_rt hF) (laws_of_lift hL) (scratchHyp_of_lift hS) k p

/-- **Passes, then the lowering, on the runtime frame.** -/
theorem pipeline_correct_rt {B : Oracle (LSt W) Halt} (hF : FoldRt B) (hL : LawsLift K P B)
    (hS : ScratchLift K P B)
    (k : Nat) (p : Program)
    {n : Nat} {y : Name → Word} {st : LSt W} {o : OutY (LSt W) Halt}
    (h : ExecY (ProgY B p.fs n) y st (.block p.code) o) (c : CVar → Word) (hc : proj c = y) :
    ∃ oc, ExecC (ProgC B (passesProg k p).fs n) c st (lowerS false (.block (passesProg k p).code)) oc ∧
      ObsYC Hyperdrive.ScratchProof.ScratchEq o oc :=
  compile_correct (passes_correct_rt hF hL hS k p) h c hc

/-! ## Successful halts on byte states -/

variable (K P)

/-- `HaltsRt` on byte states. -/
structure HaltsLift (B : Oracle (LSt W) Halt) : Prop where
  hL : LiftRt K P B
  hO : ∀ f vs s s' h, f ∉ names (W := W) K P → B f vs s (.halt s' h) → succH h → f ∈ successHalts

variable {K P}

/-- **`SuccessHalts` holds of the runtime** on byte states. -/
theorem successHalts_of_lift {B : Oracle (LSt W) Halt} (H : HaltsLift K P B) : SuccessHalts B succH := by
  intro f vs s s' h hb hs
  by_cases hf : f ∈ names (W := W) K P
  · obtain ⟨g, hg⟩ := mem_names hf
    obtain ⟨-, r0, he, hr⟩ := lift_inv H.hL hg hb
    cases r0 with
    | val c vs' => simp [liftRes] at hr
    | halt c h' =>
      simp only [liftRes, Res.halt.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      rcases table_succ K P f g hg with hm | hn
      · exact hm
      · exact absurd hs (hn vs _ _ he c h rfl)
  · exact H.hO f vs s s' h hf hb hs

end lift

end Hyperdrive.PipelineProof.Builtins
