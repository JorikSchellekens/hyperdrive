import Hyperdrive.PrinterCond

/-!
# Printed statements

`print_ok`: every Cairo-Core execution of a statement the lowering produces
is matched by an execution of its printed surface code, ending in the same
world state with a corresponding outcome; Yul variables keep their values
in their mangled Cairo names.
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-! ## The statements the lowering produces -/

mutual
/-- Statements the printer handles in any position. -/
inductive Ok : CStmt → Prop
  | block {ss} : OkL false false ss → Ok (.block ss)
  | letv {ys : List Name} {e} : Ok (.letv (ys.map CVar.user) e)
  | assign {ys : List Name} {e} : ys.Nodup → Ok (.assign (ys.map CVar.user) e)
  | expr {e} : Ok (.expr e)
  | ifNZ {e t} : Ok t → Ok (.ifNZ e t)
  | ifZBrk {e} : Ok (.ifZBrk e)
  | loop {b} : Ok b → Ok (.loop b)
  | brk : Ok .brk
  | cont : Ok .cont
  | brkv {b} : Ok (.brkv b)
  | ret : Ok .ret
/-- Statement lists; `a`/`b`: the previous statement was `let sw = ..` /
`let stop = loop {..}`. -/
inductive OkL : Bool → Bool → List CStmt → Prop
  | nil {a b} : OkL a b []
  | cons {a b s ss} : Ok s → OkL false false ss → OkL a b (s :: ss)
  | letsw {a b e ss} : OkL true false ss → OkL a b (.letv [.sw] (some e) :: ss)
  | chain {b ch ss} : Chain ch → OkL false false ss → OkL true b (ch :: ss)
  | vloop {a b body ss} : Ok body → OkL false true ss → OkL a b (.vloop body :: ss)
  | stopbrk {a ss} : OkL false false ss → OkL a true (.ifStopBrk :: ss)
/-- An `if sw == v {..} else ..` chain. -/
inductive Chain : CStmt → Prop
  | ifEq {v t e} : Ok t → Chain e → Chain (.ifEqSw v t e)
  | last {s} : Ok s → Chain s
end

/-! ## Outcomes -/

def RelS : OutC St H → OutS St H → Prop
  | .normal c st, .normal σ st' => Agree c σ ∧ st' = st
  | .brk c st, .brk σ st' => Agree c σ ∧ st' = st
  | .cont c st, .cont σ st' => Agree c σ ∧ st' = st
  | .brkv b c st, .brkv b' σ st' => b' = b ∧ Agree c σ ∧ st' = st
  | .ret c st, .ret σ st' => Agree c σ ∧ st' = st
  | .halt st h, .halt st' h' _ => st' = st ∧ h' = h
  | _, _ => False

theorem relS_abrupt {o : OutC St H} {os : OutS St H} (r : RelS o os) (h : o.abrupt) : os.abrupt := by
  cases o <;> cases os <;> simp_all [RelS, OutC.abrupt, OutS.abrupt]

theorem relS_exit {o : OutC St H} {os : OutS St H} (r : RelS o os) (h : o.exit) : os.exit := by
  cases o <;> cases os <;> simp_all [RelS, OutC.exit, OutS.exit]

theorem relS_normal {c : CVar → Word} {st : St} {os : OutS St H} (r : RelS (.normal c st) os) :
    ∃ σ, os = .normal σ st ∧ Agree c σ := by
  cases os with
  | normal σ st' => simp only [RelS] at r; obtain ⟨h, rfl⟩ := r; exact ⟨σ, rfl, h⟩
  | _ => simp [RelS] at r

/-! ## Environments -/

def vproj (σ : Ident → Word) : Name → Word := fun x => σ (.v x)

theorem agree_iff {c : CVar → Word} {σ : Ident → Word} : Agree c σ ↔ vproj σ = proj c := by
  constructor
  · intro h; funext x; exact h x
  · intro h x; exact congrFun h x

theorem vproj_upd_v (σ : Ident → Word) (xs : List Name) (vs : List Word) :
    vproj (upd σ (xs.map .v) vs) = upd (vproj σ) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      funext z
      have hz := congrFun (ih vs) z
      simp only [vproj] at hz
      simp only [List.map, upd, vproj, Ident.v.injEq]
      by_cases h : z = x
      · simp [h]
      · simp [h, hz]

theorem vproj_upd_ne (σ : Ident → Word) (i : Ident) (hi : ∀ x, i ≠ .v x) (vs : List Word) :
    vproj (upd σ [i] vs) = vproj σ := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    funext z; simp only [vproj, upd]
    by_cases h : Ident.v z = i
    · exact absurd h.symm (hi z)
    · simp [h]

theorem agree_upd {c : CVar → Word} {σ : Ident → Word} (ha : Agree c σ) (ys : List Name) (vs : List Word) :
    Agree (upd c (ys.map CVar.user) vs) (upd σ ((ys.map CVar.user).map idOf) vs) := by
  rw [agree_iff] at ha ⊢
  rw [List.map_map]
  have : (idOf ∘ CVar.user) = Ident.v := rfl
  rw [this, vproj_upd_v, proj_upd_user, ha]

theorem upd_swap {α : Type} [DecidableEq α] (g : α → Word) (y : α) (v0 : Word) :
    ∀ (ys : List α) (vs : List Word), y ∉ ys →
      upd (upd g [y] [v0]) ys vs = upd (upd g ys vs) [y] [v0]
  | [], _, _ => by cases ‹List Word› <;> rfl
  | x :: xs, [], _ => rfl
  | x :: xs, w :: ws, hy => by
    have hxy : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
    have ih := upd_swap g y v0 xs ws (fun h => hy (List.mem_cons_of_mem _ h))
    funext z
    have hz := congrFun ih z
    simp only [upd] at hz ⊢
    by_cases h1 : z = x
    · subst h1; simp [Ne.symm hxy]
    · simp only [h1, ↓reduceIte]; rw [hz]

/-! ## Multiple assignment -/

theorem temps_length (k len : Nat) : (temps k len).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ n ih => simp [temps, ih]

theorem upd_temps (σ : Ident → Word) : ∀ (len k : Nat) (vs : List Word), vs.length = len →
    ∀ i, i < len → upd σ (temps k len) vs (.t (k + i)) = vs.getD i 0
  | 0, _, _, _, i, hi => by omega
  | len + 1, k, [], hl, _, _ => by simp at hl
  | len + 1, k, v :: vs, hl, i, hi => by
    simp only [temps, upd]
    cases i with
    | zero => simp
    | succ i =>
      have hne : Ident.t (k + (i + 1)) ≠ Ident.t k := by simp
      simp only [hne, ↓reduceIte]
      have := upd_temps σ len (k + 1) vs (by simpa using hl) i (by omega)
      rw [show k + 1 + i = k + (i + 1) by omega] at this
      simpa using this

theorem upd_temps_v (σ : Ident → Word) (k len : Nat) (vs : List Word) : vproj (upd σ (temps k len) vs) = vproj σ := by
  induction len generalizing k vs with
  | zero => cases vs <;> rfl
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons v vs => funext z; have := congrFun (ih (k + 1) vs) z; simp only [vproj, upd, temps] at this ⊢; simpa using this

theorem multiSet_ok {SO : SOracle St H} :
    ∀ (ys : List Name) (vs : List Word) (k : Nat) (σ : Ident → Word) (st : St), ys.Nodup → ys.length = vs.length →
      (∀ i, i < vs.length → σ (.t (k + i)) = vs.getD i 0) →
      ∃ σ', ExecS SO σ st (.block (multiSet (ys.map CVar.user) k)) (.normal σ' st) ∧
        vproj σ' = upd (vproj σ) ys vs
  | [], vs, k, σ, st, _, hl, _ => ⟨σ, .blockNil, by cases vs <;> rfl⟩
  | y :: ys, [], _, _, _, _, hl, _ => by simp at hl
  | y :: ys, v :: vs, k, σ, st, hnd, hl, ht => by
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    let σ1 := upd σ [Ident.v y] [v]
    have e1 : ExecS SO σ st (.set (.v y) (.atom (.var (.t k)))) (.normal σ1 st) := by
      have h0 := ht 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      have : evalA σ (.var (.t k)) = v := by simp [evalA, h0]
      have e := @ExecS.set St H SO σ st (.v y) (.atom (.var (.t k))) st (evalA σ (.var (.t k))) .atom
      rw [this] at e; exact e
    have ht1 : ∀ i, i < vs.length → σ1 (.t (k + 1 + i)) = vs.getD i 0 := by
      intro i hi
      have := ht (i + 1) (by simp; omega)
      simp only [σ1, upd_one, reduceCtorEq, ↓reduceIte]
      rw [show k + 1 + i = k + (i + 1) by omega, this]; simp
    obtain ⟨σ', e2, hp⟩ := multiSet_ok ys vs (k + 1) σ1 st (List.nodup_cons.mp hnd).2 (by simpa using hl) ht1
    refine ⟨σ', ?_, ?_⟩
    · simp only [List.map_cons, multiSet]; exact .blockCons e1 e2
    · rw [hp]
      have hv : vproj σ1 = upd (vproj σ) [y] [v] := by
        have := vproj_upd_v σ [y] [v]; simpa using this
      rw [hv, upd_swap _ _ _ _ _ hy]
      funext z; simp only [upd]

theorem zeros_ok {SO : SOracle St H} :
    ∀ (ys : List Name) (σ : Ident → Word) (st : St),
      ∃ σ', ExecS SO σ st (.block ((ys.map CVar.user).map fun x => .zero (idOf x))) (.normal σ' st) ∧
        vproj σ' = fun z => if z ∈ ys then 0 else vproj σ z
  | [], σ, st => ⟨σ, .blockNil, by funext z; simp⟩
  | y :: ys, σ, st => by
    obtain ⟨σ', e2, hp⟩ := zeros_ok ys (upd σ [.v y] [0]) st
    refine ⟨σ', .blockCons .zero e2, ?_⟩
    rw [hp]; funext z
    simp only [vproj, upd_one, Ident.v.injEq, List.mem_cons]
    by_cases h1 : z ∈ ys <;> by_cases h2 : z = y <;> simp [h1, h2]

theorem upd_zeros {α : Type} [DecidableEq α] (g : α → Word) :
    ∀ (ys : List α) (z : α), upd g ys (ys.map fun _ => 0) z = if z ∈ ys then 0 else g z
  | [], z => by simp [upd]
  | y :: ys, z => by
    simp only [List.map, upd, List.mem_cons]
    rw [upd_zeros g ys z]
    by_cases h1 : z = y <;> simp [h1]

end Hyperdrive.Surface
