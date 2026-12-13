import Hyperdrive.Clones

/-
Creation from stored creation code (runtime/rt/create.cairo: the
CodeDeployer form of `clone_of`, and `stored_of`; runtime/precompiles.cairo
HdClone kind 2). A shim outside the lowering, like Clones.lean: no Yul is
lowered here.

Balancer v2's BaseSplitCodeFactory (also Pendle v2's) keeps a creation code
over the code size limit in two code-data contracts, made by CodeDeployer:
32 bytes of init code followed by the data, which the init code returns as
the new contract's code. To create, the factory reads the halves back with
EXTCODECOPY, appends the ABI-encoded constructor arguments and runs CREATE2
on the result.

1. CodeDeployer's init code returns the bytes after it (`init_returns_deployer`).
2. `cloneOfD` transcribes `clone_of` with the CodeDeployer branch in front
   of the earlier forms (`cloneOf`). What it accepts is created as the EVM
   creates it (`clone_of_d_sound`): the init code returns the recorded code,
   which either forwards as a proxy (Clones.lean `Behaves`) or is code data
   whose calls stop at once when HdClone says they do (`recv`). It still
   accepts every library proxy of Clones.lean (`clone_of_d_complete`).
3. `storedOf` transcribes `stored_of`. Under A-KECCAK (keccak256 does not
   collide on the prefixes compared), a match means the init code is the
   recorded creation code followed by the remaining bytes
   (`stored_of_sound`), and init code that is some recorded code followed by
   anything is matched (`stored_of_complete`). The contract's class then
   runs its constructor on those bytes as arguments, as for `new`, which the
   lowering's correctness covers.
-/

namespace Hyperdrive.StoredCodeProof

open Hyperdrive.CreateProof Hyperdrive.ClonesProof

/-! 1. CodeDeployer. -/

/-- CodeDeployer's 32 bytes (rt::create::CODE_DEPLOYER_INIT): PUSH1 0x20
CODESIZE SUB DUP1 PUSH1 0x20 PUSH1 0 CODECOPY PUSH1 0 RETURN, then 19
INVALID bytes. -/
def initDeployer : List Nat :=
  [0x60, 0x20, 0x38, 0x03, 0x80, 0x60, 0x20, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3,
   0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe]

theorem initDeployer_length : initDeployer.length = 32 := rfl

/-- CodeDeployer's init code returns everything after its 32 bytes. -/
theorem init_returns_deployer (rest cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc
    (h : 32 + rest.length < 2 ^ 256) :
    (run cd g dc (initDeployer ++ rest) 20 (frame v sto)).2 = .ret rest := by
  have hs : sub256 (initDeployer ++ rest).length 32 = rest.length := by
    rw [sub256_of_le _ _ (by simp [initDeployer]) (by simp [initDeployer]; omega)]; simp [initDeployer]
  have := readMem_copyIn_takeD (fun _ => 0) 32 rest.length (initDeployer ++ rest)
  have hd : (initDeployer ++ rest).drop 32 = rest := by simp [initDeployer]
  rw [hd, takeD_self] at this
  simp only [initDeployer, List.cons_append, List.nil_append, List.length_cons] at hs this
  simp [run, step, frame, fresh, imm, initDeployer, beVal_single, hs, this]

/-- Code that is empty or starts with STOP stops at once: no calls, no
logs, no change. -/
theorem data_stops (code cd : List Nat) (g v : Nat) (sto : Nat → Nat) dc
    (h : code = [] ∨ code.head? = some 0) :
    run cd g dc code 20 (frame v sto) = (frame v sto, .stop) := by
  rcases h with rfl | h
  · simp [run, step, frame, fresh]
  · cases code with
    | nil => simp at h
    | cons b r =>
      simp at h
      subst h
      simp [run, step, frame, fresh]

/-! 2. `clone_of` with the CodeDeployer branch. -/

/-- rt::create::clone_of: CodeDeployer's prefix first (its data: a proxy
runtime forwards as one; anything else is code data, kind 2, whose calls
stop at once when it is empty or starts with STOP), then the forms of
Clones.lean. -/
def cloneOfD (c : List Nat) : Option Clone :=
  if c.length < 32 ∨ 49152 < c.length then none
  else if at_ c 0 initDeployer then
    if 24576 < c.length - 32 then none
    else match runtimeForm (c.drop 32) with
      | some (i, recv, t, sfx) => some ⟨0, i, c.drop 32, recv, t, sfx⟩
      | none => some ⟨2, 0, c.drop 32, decide (c.drop 32 = [] ∨ (c.drop 32).head? = some 0), 0, []⟩
  else cloneOf c

/-- What HdClone does with a record: code data (kind 2) stops at once
when `recv` says so (and HdClone fails the call otherwise); anything else
forwards as Clones.lean's `Behaves`. -/
def BehavesD (k : Clone) : Prop :=
  (k.kind = 2 ∧ (k.recv = true → ∀ cd g dc v sto, run cd g dc k.code 20 (frame v sto) = (frame v sto, .stop))) ∨
    (k.kind ≠ 2 ∧ Behaves k)

theorem cloneOf_kind (c : List Nat) (k : Clone) (h : cloneOf c = some k) : k.kind ≠ 2 := by
  unfold cloneOf at h
  split at h
  · cases h
  split at h
  · cases h; simp
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp

/-- Everything `clone_of` accepts, run as init code, returns the code it
records (an ERC-1967 proxy's also stores the implementation in the slot),
and HdClone runs that code as the EVM would where it runs it (`BehavesD`). -/
theorem clone_of_d_sound (c : List Nat) (k : Clone) (hbytes : ∀ x ∈ c, x < 256) (h : cloneOfD c = some k) :
    (∀ cd g dc v sto, (run cd g dc c 20 (frame v sto)).2 = .ret k.code ∧
      (k.kind = 1 → (run cd g dc c 20 (frame v sto)).1.sto (beVal slot1967) = k.impl)) ∧ BehavesD k := by
  unfold cloneOfD at h
  by_cases hn : c.length < 32 ∨ 49152 < c.length
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  by_cases hd : at_ c 0 initDeployer
  · rw [if_pos hd] at h
    have hc : c = initDeployer ++ c.drop 32 := by
      have := at_split c 0 _ hd
      simpa [initDeployer_length] using this
    have hret : ∀ cd g dc v sto, (run cd g dc c 20 (frame v sto)).2 = .ret (c.drop 32) := by
      intro cd g dc v sto
      have := init_returns_deployer (c.drop 32) cd g v sto dc (by simp; omega)
      rwa [← hc] at this
    by_cases hL : 24576 < c.length - 32
    · rw [if_pos hL] at h; cases h
    rw [if_neg hL] at h
    cases hr : runtimeForm (c.drop 32) with
    | some q =>
      obtain ⟨i, recv, t, sfx⟩ := q
      rw [hr] at h
      cases h
      refine ⟨fun cd g dc v sto => ⟨hret cd g dc v sto, fun e => by cases e⟩, Or.inr ⟨by simp, ?_⟩⟩
      exact runtimeForm_sound _ i recv t sfx (by simp; omega) (drop_byte c 32 hbytes) hr
    | none =>
      rw [hr] at h
      cases h
      refine ⟨fun cd g dc v sto => ⟨hret cd g dc v sto, fun e => by cases e⟩, Or.inl ⟨rfl, fun hr cd g dc v sto => ?_⟩⟩
      exact data_stops _ cd g v sto dc (of_decide_eq_true hr)
  · rw [if_neg hd] at h
    have s := ClonesProof.clone_of_sound c k hbytes h
    exact ⟨s.1, Or.inr ⟨cloneOf_kind c k h, s.2⟩⟩

/-- Init code that does not start with CodeDeployer's first two bytes
(every proxy form of Clones.lean: 0x3d.., 0x60 L with L ≠ 0x20, 0x61..)
is read as before. -/
theorem cloneOfD_eq (c : List Nat) (h : c.take 2 ≠ [0x60, 0x20]) (hn : 53 ≤ c.length ∧ c.length ≤ 49152) :
    cloneOfD c = cloneOf c := by
  unfold cloneOfD
  rw [if_neg (by omega), if_neg]
  intro hd
  apply h
  have := at_split c 0 _ hd
  rw [List.drop_zero] at this
  rw [this]; rfl

/-- CodeDeployer with any data is accepted, as code data unless the data
is a proxy runtime. -/
theorem clone_of_d_deployer (data : List Nat) (h : data.length ≤ 24576) (hr : runtimeForm data = none) :
    cloneOfD (initDeployer ++ data) =
      some ⟨2, 0, data, decide (data = [] ∨ data.head? = some 0), 0, []⟩ := by
  have hd : at_ (initDeployer ++ data) 0 initDeployer := by simp [at_, initDeployer]
  have hdrop : (initDeployer ++ data).drop 32 = data := by simp [initDeployer]
  unfold cloneOfD
  rw [if_neg (by simp [initDeployer_length]; omega), if_pos hd, if_neg (by simp [initDeployer_length]; omega), hdrop, hr]

set_option maxHeartbeats 4000000 in
/-- And it still accepts every library proxy of Clones.lean
(`clone_of_complete`): none of their init codes starts with 0x60 0x20. -/
theorem clone_of_d_complete (a t args extra : List Nat) (h : a.length = 20) (ht : t.length = 32)
    (hx : args.length ≤ 20000) (he : extra.length ≤ 20000) :
    (45 + args.length < 256 →
      cloneOfD (initOzL (45 + args.length) ++ runtimeOz a ++ args) = some ⟨0, beVal a, runtimeOz a ++ args, false, 0, []⟩) ∧
    cloneOfD (initSoladyL 44 ++ runtimeSolady a) = some ⟨0, beVal a, runtimeSolady a, false, 0, []⟩ ∧
    cloneOfD (initPush0L 45 ++ runtimePush0 a) = some ⟨0, beVal a, runtimePush0 a, false, 0, []⟩ ∧
    (∀ hi lo, hi * 256 + lo = 45 + args.length →
      cloneOfD (initArgs hi lo ++ runtimeOz a ++ args) = some ⟨0, beVal a, runtimeOz a ++ args, false, 0, []⟩) ∧
    cloneOfD (initSoladyL 89 ++ runtimeSplits t a ++ extra) = some ⟨0, beVal a, runtimeSplits t a, true, beVal t, []⟩ ∧
    (∀ hi lo e1 e0, hi * 256 + lo = 55 + args.length → e1 * 256 + e0 = args.length →
      cloneOfD (initArgs hi lo ++ runtimeCwia e1 e0 a ++ args) =
        some ⟨0, beVal a, runtimeCwia e1 e0 a ++ args, false, 0, args⟩) ∧
    cloneOfD (initMeta ++ runtimeMeta a ++ args) = some ⟨0, beVal a, runtimeMeta a ++ args, false, 0, args⟩ ∧
    cloneOfD (init1967 a ++ runtime1967) = some ⟨1, beVal a, runtime1967, false, 0, []⟩ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := clone_of_complete a t args extra h ht hx he
  have lOz : (runtimeOz a).length = 45 := by simp [runtimeOz, h]
  have lSo : (runtimeSolady a).length = 44 := by simp [runtimeSolady, h]
  have lP0 : (runtimePush0 a).length = 45 := by simp [runtimePush0, h]
  have lSp : (runtimeSplits t a).length = 89 := by simp [runtimeSplits, h, ht]
  have lCw : ∀ e1 e0, (runtimeCwia e1 e0 a).length = 55 := by intro e1 e0; simp [runtimeCwia, h]
  have lMe : (runtimeMeta a).length = 54 := by simp [runtimeMeta, h]
  have l67 : (init1967 a ++ runtime1967).length = 95 := by simp [init1967, init1967A, init1967B, runtime1967, slot1967, h]
  refine ⟨fun hL => ?_, ?_, ?_, fun hi lo hL => ?_, ?_, fun hi lo e1 e0 hL hE => ?_, ?_, ?_⟩
  · rw [cloneOfD_eq _ (by simp [initOzL]) (by simp [initOzL, lOz]; omega)]; exact c1 hL
  · rw [cloneOfD_eq _ (by simp [initSoladyL]) (by simp [initSoladyL, lSo])]; exact c2
  · rw [cloneOfD_eq _ (by simp [initPush0L]) (by simp [initPush0L, lP0])]; exact c3
  · rw [cloneOfD_eq _ (by simp [initArgs]) (by simp [initArgs, lOz]; omega)]; exact c4 hi lo hL
  · rw [cloneOfD_eq _ (by simp [initSoladyL]) (by simp [initSoladyL, lSp]; omega)]; exact c5
  · rw [cloneOfD_eq _ (by simp [initArgs]) (by simp [initArgs, lCw]; omega)]; exact c6 hi lo e1 e0 hL hE
  · rw [cloneOfD_eq _ (by simp [initMeta]) (by simp [initMeta, lMe]; omega)]; exact c7
  · rw [cloneOfD_eq _ (by simp [init1967, init1967A]) (by rw [l67]; omega)]; exact c8

/-! 3. `stored_of`. -/

/-- A row of the generated table `crate::libs::stored_codes()` as
hyperdrive writes it (hd-lower `stored_fn`) for a contract `name` with
creation code `code` (at least 32 bytes): (name, length, last 32 bytes,
keccak256). The runtime compares the last word as a u256, which is
comparing the 32 bytes (`beVal_inj`). -/
def rowOf (K : List Nat → Nat) (name : Nat) (code : List Nat) : Nat × Nat × List Nat × Nat :=
  (name, code.length, code.drop (code.length - 32), K code)

/-- rt::create::stored_of on init code `c`: the first row whose length L
is at least 32 and at most |c|, whose last word is c's word ending at L,
and whose hash is keccak256 of c's first L bytes. -/
def storedOf (K : List Nat → Nat) : List (Nat × Nat × List Nat × Nat) → List Nat → Option (Nat × Nat)
  | [], _ => none
  | (name, L, tail, h) :: rows, c =>
    if 32 ≤ L ∧ L ≤ c.length ∧ (c.take L).drop (L - 32) = tail ∧ K (c.take L) = h then some (name, L)
    else storedOf K rows c

/-- A match is a recorded creation code followed by the rest of the init
code: under A-KECCAK (no collision between a recorded code and the
prefix of the same length it is compared with), the init code is exactly
`code ++ args`, and `create` deploys `name`'s class with `args`. -/
theorem stored_of_sound (K : List Nat → Nat) (rows : List (Nat × List Nat)) (c : List Nat)
    (hK : ∀ r ∈ rows, K (c.take r.2.length) = K r.2 → c.take r.2.length = r.2)
    (name L : Nat) (h : storedOf K (rows.map (fun r => rowOf K r.1 r.2)) c = some (name, L)) :
    ∃ code, (name, code) ∈ rows ∧ code.length = L ∧ c = code ++ c.drop L := by
  induction rows with
  | nil => simp [storedOf] at h
  | cons r rows ih =>
    obtain ⟨n0, code⟩ := r
    simp only [List.map_cons, rowOf, storedOf] at h
    split at h
    · rename_i hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he := hK (n0, code) (by simp) hm.2.2.2
      refine ⟨code, by simp, rfl, ?_⟩
      conv => lhs; rw [← List.take_append_drop code.length c]
      rw [he]
    · obtain ⟨code', hm, hl, hc⟩ := ih (fun r hr => hK r (by simp [hr])) h
      exact ⟨code', by simp [hm], hl, hc⟩

/-- Init code that is a recorded creation code (at least 32 bytes)
followed by anything is matched (by that row or an earlier one). -/
theorem stored_of_complete (K : List Nat → Nat) (rows : List (Nat × List Nat)) (name : Nat)
    (code args : List Nat) (hr : (name, code) ∈ rows) (h32 : 32 ≤ code.length) :
    storedOf K (rows.map (fun r => rowOf K r.1 r.2)) (code ++ args) ≠ none := by
  induction rows with
  | nil => simp at hr
  | cons r rows ih =>
    obtain ⟨n0, code0⟩ := r
    simp only [List.map_cons, rowOf, storedOf]
    split
    · simp
    · rename_i hm
      rcases List.mem_cons.1 hr with he | he
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exfalso
        apply hm
        simp [h32]
      · exact ih he

end Hyperdrive.StoredCodeProof
