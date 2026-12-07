import Hyperdrive.PrinterLower

/-!
# Code without `?` never returns `Err`

A function the halts analysis (crates/hd-lower/src/halts.rs) keeps out of
`Result` calls no function printed with `?`; its printed body then has no
`?` and no `return Err(..)`, so no execution of it ends in `Err`. This is
what Cairo's type checker enforces for a function that does not return
`Result`.
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-! ## Calls printed with `?` -/

mutual
def qE (C : Cfg) : Expr → Bool
  | .call f args => C.q f || qEs C args
  | _ => false
def qEs (C : Cfg) : List Expr → Bool
  | [] => false
  | e :: es => qE C e || qEs C es
end

mutual
def qS (C : Cfg) : Stmt → Bool
  | .block ss => qL C ss
  | .letv _ (some e) => qE C e
  | .letv _ none => false
  | .assign _ e => qE C e
  | .expr e => qE C e
  | .if_ c b => qE C c || qL C b
  | .switch e cs d => qE C e || qCases C cs || qOpt C d
  | .for_ i c p b => qL C i || qE C c || qL C p || qL C b
  | .loop_ c p b => qE C c || qL C p || qL C b
  | _ => false
def qL (C : Cfg) : List Stmt → Bool
  | [] => false
  | s :: ss => qS C s || qL C ss
def qCases (C : Cfg) : List (Word × List Stmt) → Bool
  | [] => false
  | (_, b) :: cs => qL C b || qCases C cs
def qOpt (C : Cfg) : Option (List Stmt) → Bool
  | none => false
  | some b => qL C b
end

mutual
def qC (C : Cfg) : CStmt → Bool
  | .block ss => qCL C ss
  | .letv _ (some e) => qE C e
  | .letv _ none => false
  | .assign _ e => qE C e
  | .expr e => qE C e
  | .ifNZ e t => qE C e || qC C t
  | .ifZBrk e => qE C e
  | .ifEqSw _ t e => qC C t || qC C e
  | .loop b => qC C b
  | .vloop b => qC C b
  | _ => false
def qCL (C : Cfg) : List CStmt → Bool
  | [] => false
  | s :: ss => qC C s || qCL C ss
end

def rhsQ : Rhs → Bool
  | .atom _ => false
  | .call _ _ q => q

def condQ : Cond → Bool
  | .nz r => rhsQ r
  | .neg c => condQ c
  | _ => false

mutual
def anyQ : SStmt → Bool
  | .block ss => anyQL ss
  | .seq ss => anyQL ss
  | .let_ _ r => rhsQ r
  | .set _ r => rhsQ r
  | .exec r => rhsQ r
  | .ifc c t => condQ c || anyQL t
  | .brkUnless c => condQ c
  | .ifEq _ _ t e => anyQL t || anyQL e
  | .loop b => anyQL b
  | .vloop _ b => anyQL b
  | _ => false
def anyQL : List SStmt → Bool
  | [] => false
  | s :: ss => anyQ s || anyQL ss
end

theorem anyQL_append (l1 l2 : List SStmt) : anyQL (l1 ++ l2) = (anyQL l1 || anyQL l2) := by
  induction l1 with
  | nil => simp [anyQL]
  | cons s ss ih => simp [anyQL, ih, Bool.or_assoc]

/-! ## The printer adds `?` only where `Cfg.q` says -/

mutual
theorem flatE_q (C : Cfg) : ∀ (e : Expr) (n : Nat), qE C e = false →
    anyQL (flatE C e n).1 = false ∧ rhsQ (flatE C e n).2.1 = false
  | .lit _, _, _ => by simp [flatE, anyQL, rhsQ]
  | .var _, _, _ => by simp [flatE, anyQL, rhsQ]
  | .call f args, n, h => by
    simp only [qE, Bool.or_eq_false_iff] at h
    simp only [flatE, rhsQ, h.1, and_true]
    exact flatArgs_q C args n h.2
theorem flatArgs_q (C : Cfg) : ∀ (es : List Expr) (n : Nat), qEs C es = false → anyQL (flatArgs C es n).1 = false
  | [], _, _ => by simp [flatArgs, anyQL]
  | .lit _ :: es, n, h => by
    simp only [qEs, qE, Bool.false_or] at h; simp only [flatArgs]; exact flatArgs_q C es n h
  | .var _ :: es, n, h => by
    simp only [qEs, qE, Bool.false_or] at h; simp only [flatArgs]; exact flatArgs_q C es n h
  | .call f as :: es, n, h => by
    simp only [qEs, Bool.or_eq_false_iff] at h
    simp only [flatArgs, anyQL_append, anyQL, anyQ, flatArgs_q C es n h.2,
      (flatE_q C (.call f as) _ h.1).1, (flatE_q C (.call f as) _ h.1).2, Bool.or_false]
end

theorem nzCond_q (C : Cfg) (e : Expr) (n : Nat) (h : qE C e = false) :
    anyQL (nzCond C e n).1 = false ∧ condQ (nzCond C e n).2.1 = false := by
  simp only [nzCond, condQ]; exact flatE_q C e n h

theorem cond_q (C : Cfg) : ∀ (e : Expr) (n : Nat), qE C e = false →
    anyQL (printCond C e n).1 = false ∧ condQ (printCond C e n).2.1 = false
  | .lit v, n, h => nzCond_q C _ n h
  | .var x, n, h => nzCond_q C _ n h
  | .call f [], n, h => nzCond_q C _ n h
  | .call f (a :: b :: d :: rest), n, h => nzCond_q C _ n h
  | .call f [a, b], n, h => by
    have hq := h
    simp only [qE, qEs, Bool.or_false, Bool.or_eq_false_iff] at hq
    by_cases hc : (!C.user f && isCmp f) = true
    · simp only [printCond, hc, ↓reduceIte, condQ, and_true]
      exact flatArgs_q C [a, b] n (by simp [qEs, hq.2.1, hq.2.2])
    · have : printCond C (.call f [a, b]) n = nzCond C (.call f [a, b]) n := by
        simp only [printCond, hc]; rfl
      rw [this]; exact nzCond_q C _ n h
  | .call f [x], n, h => by
    have hq := h
    simp only [qE, qEs, Bool.or_false, Bool.or_eq_false_iff] at hq
    by_cases hc : (!C.user f && f == "iszero") = true
    · by_cases hs : condShape C x = true
      · simp only [printCond, hc, hs, ↓reduceIte, condQ]
        exact cond_q C x n hq.2
      · have hs' : condShape C x = false := by simpa using hs
        simp only [printCond, hc, hs', ↓reduceIte, condQ, and_true, Bool.false_eq_true]
        exact flatArgs_q C [x] n (by simp [qEs, hq.2])
    · have : printCond C (.call f [x]) n = nzCond C (.call f [x]) n := by
        simp only [printCond, hc]; rfl
      rw [this]; exact nzCond_q C _ n h

theorem multiSet_q : ∀ (xs : List CVar) (k : Nat), anyQL (multiSet xs k) = false
  | [], _ => rfl
  | x :: xs, k => by simp [multiSet, anyQL, anyQ, rhsQ, multiSet_q xs (k + 1)]

theorem zeros_q : ∀ xs : List CVar, anyQL (xs.map fun x => .zero (idOf x)) = false
  | [] => rfl
  | x :: xs => by simp [anyQL, anyQ, zeros_q xs]

mutual
theorem printS_q (C : Cfg) : ∀ (s : CStmt) (p : PS), qC C s = false → anyQL (printS C s p).1 = false
  | .block ss, p, h => by
    simp only [qC] at h
    simp only [printS, wrap]
    split <;> simp [anyQL, anyQ, printL_q C ss _ h]
  | .letv xs none, p, _ => by simp only [printS]; exact zeros_q xs
  | .letv xs (some e), p, h => by
    simp only [qC] at h
    have := flatE_q C e p.n h
    simp only [printS]
    split <;> simp [anyQL_append, anyQL, anyQ, this.1, this.2]
  | .assign xs e, p, h => by
    simp only [qC] at h
    have := flatE_q C e p.n h
    simp only [printS]
    split <;> simp [anyQL_append, anyQL, anyQ, this.1, this.2, multiSet_q]
  | .expr e, p, h => by
    simp only [qC] at h
    have := flatE_q C e p.n h
    simp [printS, anyQL_append, anyQL, anyQ, this.1, this.2]
  | .ifNZ e t, p, h => by
    simp only [qC, Bool.or_eq_false_iff] at h
    have := cond_q C e p.n h.1
    simp [printS, anyQL_append, anyQL, anyQ, this.1, this.2, printS_q C t _ h.2]
  | .ifZBrk e, p, h => by
    simp only [qC] at h
    have := cond_q C e p.n h
    simp [printS, anyQL_append, anyQL, anyQ, this.1, this.2]
  | .ifEqSw v t e, p, h => by
    simp only [qC, Bool.or_eq_false_iff] at h
    simp [printS, anyQL, anyQ, printS_q C t _ h.1, printS_q C e _ h.2]
  | .loop b, p, h => by
    simp only [qC] at h
    simp [printS, anyQL, anyQ, printS_q C b _ h]
  | .vloop b, p, h => by
    simp only [qC] at h
    simp [printS, anyQL, anyQ, printS_q C b _ h]
  | .ifStopBrk, p, _ => by simp [printS, anyQL, anyQ]
  | .brk, p, _ => by simp [printS, anyQL, anyQ]
  | .cont, p, _ => by simp [printS, anyQL, anyQ]
  | .brkv _, p, _ => by simp [printS, anyQL, anyQ]
  | .ret, p, _ => by simp [printS, anyQL, anyQ]
theorem printL_q (C : Cfg) : ∀ (ss : List CStmt) (p : PS), qCL C ss = false → anyQL (printL C ss p).1 = false
  | [], _, _ => rfl
  | s :: ss, p, h => by
    simp only [qCL, Bool.or_eq_false_iff] at h
    simp only [printL, anyQL_append, printS_q C s p h.1, printL_q C ss _ h.2, Bool.or_false]
end

theorem qCL_append (C : Cfg) (l1 l2 : List CStmt) : qCL C (l1 ++ l2) = (qCL C l1 || qCL C l2) := by
  induction l1 with
  | nil => simp [qCL]
  | cons s ss ih => simp [qCL, ih, Bool.or_assoc]

theorem mkLoop_q (C : Cfg) (c : Expr) (w : Bool) (bw bp p : List CStmt) (hc : qE C c = false)
    (hw : qCL C bw = false) (hb : qCL C bp = false) (hp : qCL C p = false) : qC C (mkLoop c w bw bp p) = false := by
  cases w
  · simp [mkLoop, qC, qCL, qCL_append, hc, hb, hp]
  · simp [mkLoop, qC, qCL, qCL_append, hc, hw, hp]

mutual
theorem lower_q (C : Cfg) (w : Bool) : ∀ s : Stmt, qS C s = false → qC C (lowerS w s) = false
  | .block ss, h => by simp only [qS] at h; simp only [lowerS, qC]; exact lowerL_q C w ss h
  | .letv xs none, _ => by simp [lowerS, qC]
  | .letv xs (some e), h => by simp only [qS] at h; simp [lowerS, qC, h]
  | .assign xs e, h => by simp only [qS] at h; simp [lowerS, qC, h]
  | .expr e, h => by simp only [qS] at h; simp [lowerS, qC, h]
  | .if_ c b, h => by
    simp only [qS, Bool.or_eq_false_iff] at h
    simp [lowerS, qC, h.1, lowerL_q C w b h.2]
  | .switch e cs d, h => by
    simp only [qS, Bool.or_eq_false_iff] at h
    simp [lowerS, qC, qCL, h.1.1, lowerCases_q C w cs _ h.1.2 (lowerOpt_q C w d h.2)]
  | .for_ i c p b, h => by
    simp only [qS, Bool.or_eq_false_iff] at h
    simp only [lowerS, qC, qCL_append, qCL, lowerL_q C w i h.1.1.1, Bool.false_or, Bool.or_false]
    exact mkLoop_q C c _ _ _ _ h.1.1.2 (lowerL_q C true b h.2) (lowerL_q C false b h.2) (lowerL_q C false p h.1.2)
  | .loop_ c p b, h => by
    simp only [qS, Bool.or_eq_false_iff] at h
    simp only [lowerS]
    exact mkLoop_q C c _ _ _ _ h.1.1 (lowerL_q C true b h.2) (lowerL_q C false b h.2) (lowerL_q C false p h.1.2)
  | .brk, _ => by simp only [lowerS]; split <;> rfl
  | .cont, _ => by simp only [lowerS]; split <;> rfl
  | .leave, _ => rfl
theorem lowerL_q (C : Cfg) (w : Bool) : ∀ ss : List Stmt, qL C ss = false → qCL C (lowerL w ss) = false
  | [], _ => rfl
  | s :: ss, h => by
    simp only [qL, Bool.or_eq_false_iff] at h
    simp [lowerL, qCL, lower_q C w s h.1, lowerL_q C w ss h.2]
theorem lowerCases_q (C : Cfg) (w : Bool) : ∀ (cs : List (Word × List Stmt)) (dc : CStmt),
    qCases C cs = false → qC C dc = false → qC C (lowerCases w cs dc) = false
  | [], dc, _, hd => by simp only [lowerCases]; exact hd
  | (u, b) :: cs, dc, h, hd => by
    simp only [qCases, Bool.or_eq_false_iff] at h
    simp [lowerCases, qC, lowerL_q C w b h.1, lowerCases_q C w cs dc h.2 hd]
theorem lowerOpt_q (C : Cfg) (w : Bool) : ∀ d : Option (List Stmt), qOpt C d = false → qC C (lowerOpt w d) = false
  | none, _ => rfl
  | some d, h => by simp only [qOpt] at h; simp only [lowerOpt, qC]; exact lowerL_q C w d h
end

/-! ## No `?`, no `Err` -/

theorem evR_noErr {SO : SOracle St H} {σ : Ident → Word} {st : St} {r : Rhs} {R : RRes St H}
    (h : EvR SO σ st r R) (hq : rhsQ r = false) : ∀ st' hh, R ≠ .halt st' hh .err := by
  cases h with
  | err => simp [rhsQ] at hq
  | _ => intro st' hh he; cases he

theorem evC_noErr {SO : SOracle St H} {σ : Ident → Word} {st : St} {c : Cond} {R : CRes St H}
    (h : EvC SO σ st c R) (hq : condQ c = false) : ∀ st' hh, R ≠ .halt st' hh .err := by
  induction h with
  | nzHalt hr => intro st' hh he; cases he; exact evR_noErr hr hq _ _ rfl
  | negHalt _ ih => intro st' hh he; cases he; exact ih hq _ _ rfl
  | _ => intro st' hh he; cases he

theorem exec_noErr {SO : SOracle St H} {σ : Ident → Word} {st : St} {s : SStmt} {o : OutS St H}
    (h : ExecS SO σ st s o) (hq : anyQ s = false) : ∀ st' hh, o ≠ .halt st' hh .err := by
  induction h with
  | blockCons _ _ _ ih2 =>
    simp only [anyQ, anyQL, Bool.or_eq_false_iff] at hq
    exact ih2 (by simp [anyQ, hq.2])
  | blockAbrupt _ _ ih =>
    simp only [anyQ, anyQL, Bool.or_eq_false_iff] at hq
    exact ih hq.1
  | seq _ ih => simp only [anyQ] at hq; exact ih (by simp [anyQ, hq])
  | letHalt hr => simp only [anyQ] at hq; intro st' hh he; cases he; exact evR_noErr hr hq _ _ rfl
  | setHalt hr => simp only [anyQ] at hq; intro st' hh he; cases he; exact evR_noErr hr hq _ _ rfl
  | execHalt hr => simp only [anyQ] at hq; intro st' hh he; cases he; exact evR_noErr hr hq _ _ rfl
  | ifTrue _ _ ih =>
    simp only [anyQ, Bool.or_eq_false_iff] at hq; exact ih (by simp [anyQ, hq.2])
  | ifHalt hc =>
    simp only [anyQ, Bool.or_eq_false_iff] at hq; intro st' hh he; cases he; exact evC_noErr hc hq.1 _ _ rfl
  | brkUnlessHalt hc =>
    simp only [anyQ] at hq; intro st' hh he; cases he; exact evC_noErr hc hq _ _ rfl
  | ifEqYes _ _ ih =>
    simp only [anyQ, Bool.or_eq_false_iff] at hq; exact ih (by simp [anyQ, hq.1])
  | ifEqNo _ _ ih =>
    simp only [anyQ, Bool.or_eq_false_iff] at hq; exact ih (by simp [anyQ, hq.2])
  | loopNext _ _ _ ih2 => exact ih2 hq
  | loopCont _ _ _ ih2 => exact ih2 hq
  | loopExit _ _ ih => simp only [anyQ] at hq; exact ih (by simp [anyQ, hq])
  | vloopNext _ _ _ ih2 => exact ih2 hq
  | vloopCont _ _ _ ih2 => exact ih2 hq
  | vloopExit _ _ ih => simp only [anyQ] at hq; exact ih (by simp [anyQ, hq])
  | _ => intro st' hh he; cases he

end Hyperdrive.Surface
