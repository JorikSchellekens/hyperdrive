import Hyperdrive.PrinterProof

/-!
# Printed conditions

`Lowerer::cond` prints `lt`/`gt`/`eq` as Cairo comparisons and `iszero` of
a comparison as its negation; `cond_ok` shows the printed condition is true
exactly when the Yul condition is non-zero.
-/

namespace Hyperdrive.Surface

variable {St H : Type}

theorem ev_args_length {O : Oracle St H} {env : Name → Word} {st : St} {k : Code} {R : Res St H}
    (h : Ev O env st k R) : ∀ es st' vs, k = .args es → R = .val st' vs → vs.length = es.length := by
  induction h with
  | nil => intro es st' vs hk hr; cases hk; cases hr; rfl
  | cons _ _ ih1 _ =>
    intro es st' vs hk hr; cases hk; cases hr; simp [ih1 _ _ _ rfl rfl]
  | lit => intro es st' vs hk; cases hk
  | var => intro es st' vs hk; cases hk
  | call => intro es st' vs hk; cases hk
  | callHalt => intro es st' vs hk; cases hk
  | haltTail => intro es st' vs _ hr; cases hr
  | haltHead => intro es st' vs _ hr; cases hr

/-- What printing a condition guarantees. -/
def CondOk (SO : SOracle St H) (σ : Ident → Word) (st : St) (n : Nat) (r : List SStmt × Cond × Nat) :
    Res St H → Prop
  | .val st' vs =>
      ∀ v, vs = [v] → ∃ σ' st1, ExecS SO σ st (.block r.1) (.normal σ' st1) ∧
        EvC SO σ' st1 r.2.1 (.val st' (decide (v ≠ 0))) ∧ Frame n r.2.2 σ σ'
  | .halt st' h =>
      (∃ k, ExecS SO σ st (.block r.1) (.halt st' h k)) ∨
      (∃ σ' st1 k, ExecS SO σ st (.block r.1) (.normal σ' st1) ∧
        EvC SO σ' st1 r.2.1 (.halt st' h k) ∧ Frame n r.2.2 σ σ')

theorem nzCond_ok {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {c : CVar → Word} {σ : Ident → Word} {st : St} {e : Expr} {R : Res St H} (n : Nat)
    (h : Ev O (proj c) st (.one e) R) (ha : Agree c σ) : CondOk SO σ st n (nzCond C e n) R := by
  have hf := flat_ok hy h n σ ha
  cases R with
  | val st' vs =>
    intro v hv; subst hv
    obtain ⟨σ', st1, e1, hr, hfr⟩ := hf
    exact ⟨σ', st1, e1, .nz hr, hfr⟩
  | halt st' hh =>
    rcases hf with ⟨k, e1⟩ | ⟨σ', st1, k, e1, hr, hfr⟩
    · exact Or.inl ⟨k, e1⟩
    · exact Or.inr ⟨σ', st1, k, e1, .nzHalt hr, hfr⟩

theorem boolWord_ne (b : Bool) : decide (boolWord b ≠ 0) = b := by cases b <;> simp [boolWord]

/-- The comparison case: `(a < b)` and the like. -/
theorem cmp_ok {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {c : CVar → Word} {σ : Ident → Word} {st : St} {f : Name} {a b : Expr} {R : Res St H} (n : Nat)
    (hc : (!C.user f && isCmp f) = true)
    (h : Ev O (proj c) st (.one (.call f [a, b])) R) (ha : Agree c σ) :
    CondOk SO σ st n ((flatArgs C [a, b] n).1,
      .cmp f ((flatArgs C [a, b] n).2.1.getD 0 (.lit 0)) ((flatArgs C [a, b] n).2.1.getD 1 (.lit 0)),
      (flatArgs C [a, b] n).2.2) R := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  cases h with
  | @call _ st1 _ _ vs r hargs ho =>
    obtain ⟨σ', e1, hv, hfr, _⟩ := flat_ok hy hargs n σ ha
    have hl := ev_args_length hargs _ _ _ rfl rfl
    have hal := flatArgs_length C [a, b] n
    generalize (flatArgs C [a, b] n) = fa at *
    obtain ⟨ss, as, m⟩ := fa
    simp only at hv hal e1 hfr ⊢
    match vs, as, hl, hal with
    | [x, y], [ax, ay], _, _ =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hr := hy.cmp f hc.1 hc.2 _ _ _ _ ho
      subst hr
      intro v hv
      simp only [List.cons.injEq, and_true] at hv
      subst hv
      refine ⟨σ', st1, e1, ?_, hfr⟩
      rw [boolWord_ne]
      exact .cmp
  | callHalt hargs =>
    obtain ⟨k, e1⟩ := flat_ok hy hargs n σ ha
    exact Or.inl ⟨k, e1⟩

theorem cond_ok {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {c : CVar → Word} : ∀ (e : Expr) (n : Nat) (σ : Ident → Word) (st : St) (R : Res St H),
    Ev O (proj c) st (.one e) R → Agree c σ → CondOk SO σ st n (printCond C e n) R
  | .lit v, n, σ, st, R, h, ha => nzCond_ok hy n h ha
  | .var x, n, σ, st, R, h, ha => nzCond_ok hy n h ha
  | .call f [], n, σ, st, R, h, ha => nzCond_ok hy n h ha
  | .call f (a :: b :: d :: rest), n, σ, st, R, h, ha => nzCond_ok hy n h ha
  | .call f [a, b], n, σ, st, R, h, ha => by
    by_cases hc : (!C.user f && isCmp f) = true
    · have : printCond C (.call f [a, b]) n = ((flatArgs C [a, b] n).1,
          .cmp f ((flatArgs C [a, b] n).2.1.getD 0 (.lit 0)) ((flatArgs C [a, b] n).2.1.getD 1 (.lit 0)),
          (flatArgs C [a, b] n).2.2) := by simp only [printCond, hc, ite_true]
      rw [this]; exact cmp_ok hy n hc h ha
    · have : printCond C (.call f [a, b]) n = nzCond C (.call f [a, b]) n := by
        simp only [printCond, hc]; rfl
      rw [this]; exact nzCond_ok hy n h ha
  | .call f [x], n, σ, st, R, h, ha => by
    by_cases hc : (!C.user f && f == "iszero") = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨hu, rfl⟩ := hc
      by_cases hs : condShape C x = true
      · have : printCond C (.call "iszero" [x]) n =
            ((printCond C x n).1, .neg (printCond C x n).2.1, (printCond C x n).2.2) := by
          simp [printCond, hu, hs]
        rw [this]
        cases h with
        | @call _ st1 _ _ vs r hargs ho =>
          cases hargs with
          | @cons _ _ _ _ _ _ w hnil hx =>
            cases hnil
            have hr := hy.isz hu _ _ _ ho
            subst hr
            intro v hv
            simp only [List.cons.injEq, and_true] at hv
            subst hv
            obtain ⟨σ', st2, e1, hc1, hfr⟩ := cond_ok hy x n σ st _ hx ha _ rfl
            refine ⟨σ', st2, e1, ?_, hfr⟩
            have : decide (boolWord (decide (w = 0)) ≠ 0) = !decide (w ≠ 0) := by
              rw [boolWord_ne]; simp
            rw [this]
            exact .neg hc1
        | callHalt hargs =>
          cases hargs with
          | haltHead hnil hx =>
            cases hnil
            rcases cond_ok hy x n σ st _ hx ha with ⟨k, e1⟩ | ⟨σ', st2, k, e1, hc1, hfr⟩
            · exact Or.inl ⟨k, e1⟩
            · exact Or.inr ⟨σ', st2, k, e1, .negHalt hc1, hfr⟩
          | haltTail hnil => cases hnil
      · have : printCond C (.call "iszero" [x]) n =
            ((flatArgs C [x] n).1, .isz ((flatArgs C [x] n).2.1.getD 0 (.lit 0)), (flatArgs C [x] n).2.2) := by
          simp [printCond, hu, hs]
        rw [this]
        cases h with
        | @call _ st1 _ _ vs r hargs ho =>
          obtain ⟨σ', e1, hv, hfr, _⟩ := flat_ok hy hargs n σ ha
          have hl := ev_args_length hargs _ _ _ rfl rfl
          have hal := flatArgs_length C [x] n
          generalize (flatArgs C [x] n) = fa at *
          obtain ⟨ss, as, m⟩ := fa
          simp only at hv hal e1 hfr ⊢
          match vs, as, hl, hal with
          | [w], [aw], _, _ =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
            subst hv
            have hr := hy.isz hu _ _ _ ho
            subst hr
            intro v hv
            simp only [List.cons.injEq, and_true] at hv
            subst hv
            refine ⟨σ', st1, e1, ?_, hfr⟩
            rw [boolWord_ne]
            exact .isz
        | callHalt hargs =>
          obtain ⟨k, e1⟩ := flat_ok hy hargs n σ ha
          exact Or.inl ⟨k, e1⟩
    · have : printCond C (.call f [x]) n = nzCond C (.call f [x]) n := by
        simp only [printCond, hc]; rfl
      rw [this]; exact nzCond_ok hy n h ha

end Hyperdrive.Surface
