import Hyperdrive.PrinterSim

/-!
# Yul to the printed Cairo surface

`lower_ok`: the lowering only produces statements the printer handles.
`printed_correct`: composing `lower_correct` with `print_ok`, every Yul
statement execution is matched by an execution of its printed Cairo.
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-! ## Yul's own well-formedness: assignment targets are distinct -/

mutual
def NodupS : Stmt → Prop
  | .block ss => NodupL ss
  | .assign xs _ => xs.Nodup
  | .if_ _ b => NodupL b
  | .switch _ cs d => NodupCases cs ∧ NodupOpt d
  | .for_ i _ p b => NodupL i ∧ NodupL p ∧ NodupL b
  | .loop_ _ p b => NodupL p ∧ NodupL b
  | _ => True
def NodupL : List Stmt → Prop
  | [] => True
  | s :: ss => NodupS s ∧ NodupL ss
def NodupCases : List (Word × List Stmt) → Prop
  | [] => True
  | (_, b) :: cs => NodupL b ∧ NodupCases cs
def NodupOpt : Option (List Stmt) → Prop
  | none => True
  | some b => NodupL b
end

theorem okl_of_all {l : List CStmt} (h : ∀ s ∈ l, Ok s) (a b : Bool) : OkL a b l := by
  induction l generalizing a b with
  | nil => exact .nil
  | cons s ss ih => exact .cons (h s (by simp)) (ih (fun x hx => h x (by simp [hx])) false false)

theorem mkLoop_ok (c : Expr) (b : List Stmt) {bw bp p : List CStmt} (hw : ∀ s ∈ bw, Ok s)
    (hb : ∀ s ∈ bp, Ok s) (hp : ∀ s ∈ p, Ok s) : Ok (mkLoop c (hasContL b) bw bp p) := by
  cases hasContL b
  · rw [mkLoop_false]
    refine .loop (.block (.cons .ifZBrk (okl_of_all ?_ _ _)))
    intro s hs; simp only [List.mem_append] at hs; rcases hs with hs | hs
    · exact hb s hs
    · exact hp s hs
  · rw [mkLoop_true]
    refine .loop (.block (.cons .ifZBrk (.vloop (.block (okl_of_all ?_ _ _)) (.stopbrk (okl_of_all hp _ _)))))
    intro s hs; simp only [List.mem_append, List.mem_singleton] at hs; rcases hs with hs | rfl
    · exact hw s hs
    · exact .brkv

mutual
theorem lower_ok (w : Bool) : ∀ s : Stmt, NodupS s → Ok (lowerS w s)
  | .block ss, h => by simp only [lowerS]; exact .block (okl_of_all (lowerL_ok w ss h) _ _)
  | .letv xs e, _ => by simp only [lowerS]; exact .letv
  | .assign xs e, h => by simp only [lowerS]; exact .assign h
  | .expr e, _ => by simp only [lowerS]; exact .expr
  | .if_ c b, h => by simp only [lowerS]; exact .ifNZ (.block (okl_of_all (lowerL_ok w b h) _ _))
  | .switch e cs d, h => by
    simp only [lowerS]
    exact .block (.letsw (.chain (lowerCases_ok w cs _ h.1 (.last (lowerOpt_ok w d h.2))) .nil))
  | .for_ i c p b, h => by
    simp only [lowerS]
    refine .block (okl_of_all ?_ _ _)
    intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact lowerL_ok w i h.1 s hs
    · exact mkLoop_ok c b (lowerL_ok true b h.2.2) (lowerL_ok false b h.2.2) (lowerL_ok false p h.2.1)
  | .loop_ c p b, h => by
    simp only [lowerS]
    exact mkLoop_ok c b (lowerL_ok true b h.2) (lowerL_ok false b h.2) (lowerL_ok false p h.1)
  | .brk, _ => by simp only [lowerS]; split <;> first | exact .brkv | exact .brk
  | .cont, _ => by simp only [lowerS]; split <;> first | exact .brkv | exact .cont
  | .leave, _ => by simp only [lowerS]; exact .ret
theorem lowerL_ok (w : Bool) : ∀ ss : List Stmt, NodupL ss → ∀ s ∈ lowerL w ss, Ok s
  | [], _ => by simp [lowerL]
  | s :: ss, h => by
    intro x hx
    simp only [lowerL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lower_ok w s h.1
    · exact lowerL_ok w ss h.2 x hx
theorem lowerCases_ok (w : Bool) : ∀ (cs : List (Word × List Stmt)) (dc : CStmt),
    NodupCases cs → Chain dc → Chain (lowerCases w cs dc)
  | [], dc, _, hd => by simp only [lowerCases]; exact hd
  | (u, b) :: cs, dc, h, hd => by
    simp only [lowerCases]
    exact .ifEq (.block (okl_of_all (lowerL_ok w b h.1) _ _)) (lowerCases_ok w cs dc h.2 hd)
theorem lowerOpt_ok (w : Bool) : ∀ d : Option (List Stmt), NodupOpt d → Ok (lowerOpt w d)
  | none, _ => by simp only [lowerOpt]; exact .block .nil
  | some d, hd => by simp only [lowerOpt]; exact .block (okl_of_all (lowerL_ok w d hd) _ _)
end

/-! ## Yul outcomes against printed outcomes -/

def RelY : OutY St H → OutS St H → Prop
  | .normal y st, .normal σ st' => vproj σ = y ∧ st' = st
  | .brk y st, .brk σ st' => vproj σ = y ∧ st' = st
  | .cont y st, .cont σ st' => vproj σ = y ∧ st' = st
  | .leave y st, .ret σ st' => vproj σ = y ∧ st' = st
  | .halt st h, .halt st' h' _ => st' = st ∧ h' = h
  | _, _ => False

theorem relY_of {o : OutY St H} {oc : OutC St H} {os : OutS St H} (r1 : Rel false o oc) (r2 : RelS oc os) :
    RelY o os := by
  cases o <;> cases oc <;> cases os <;> simp_all [Rel, RelS, RelY, agree_iff]

/-- A Cairo-Core environment for a Yul one. -/
def liftEnv (y : Name → Word) : CVar → Word
  | .user x => y x
  | _ => 0

/-- **The printed Cairo simulates Yul.** Every execution of a Yul statement
(with distinct assignment targets, as Yul requires) is matched by an
execution of the printed surface code of its lowering, from any surface
environment holding the Yul variables in their mangled names, ending in the
same world state with a corresponding outcome. -/
theorem printed_correct {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) (hs : NodupS s)
    (σ : Ident → Word) (hσ : vproj σ = y) (p : PS) :
    ∃ os, ExecS SO σ st (.block (printS C (lowerS false s) p).1) os ∧ RelY o os := by
  obtain ⟨oc, ec, rc⟩ := lower_correct h false (liftEnv y) rfl
  have ha : Agree (liftEnv y) σ := by intro x; simp [liftEnv, ← hσ, vproj]
  obtain ⟨os, es, rs⟩ := (print_ok hy ec).1 (lower_ok false s hs) p σ ha
  exact ⟨os, es, relY_of rc rs⟩

end Hyperdrive.Surface
