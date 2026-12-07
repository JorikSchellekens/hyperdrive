import Hyperdrive.Printer

/-!
# The printer preserves Cairo-Core's semantics
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-! ## Hypotheses on the called functions -/

/-- What the printer assumes of the Cairo functions it calls, relative to
the Cairo-Core oracle `O`: a call returning values in Cairo-Core returns the
same values; a halt is an `Err` or a panic; callees printed without `?`
never return `Err` (Cairo's type checker: they do not return `Result`);
and the builtins printed as Cairo comparisons are the EVM's comparisons. -/
structure Hyp (C : Cfg) (O : Oracle St H) (SO : SOracle St H) : Prop where
  val : ∀ f vs st st' ws, O f vs st (.val st' ws) → SO f vs st (.ok st' ws)
  halt : ∀ f vs st st' h, O f vs st (.halt st' h) → SO f vs st (.err st' h) ∨ SO f vs st (.panic st' h)
  noErr : ∀ f, C.q f = false → ∀ vs st st' h, ¬ SO f vs st (.err st' h)
  cmp : ∀ f, C.user f = false → isCmp f = true → ∀ x y st r,
    O f [x, y] st r → r = .val st [boolWord (cmpOp f x y)]
  isz : C.user "iszero" = false → ∀ x st r, O "iszero" [x] st r → r = .val st [boolWord (decide (x = 0))]

/-! ## Environments -/

/-- The surface environment holds every Yul variable's Cairo-Core value. -/
def Agree (c : CVar → Word) (σ : Ident → Word) : Prop := ∀ x, σ (.v x) = c (.user x)

/-- `σ'` differs from `σ` at most in the temporaries `t<k>`, `n < k ≤ n'`. -/
def Frame (n n' : Nat) (σ σ' : Ident → Word) : Prop :=
  ∀ i, (∀ k, i = .t k → k ≤ n ∨ n' < k) → σ' i = σ i

/-- The temporaries the atoms read lie in `(n, n']`. -/
def TempsIn (n n' : Nat) (as : List Atom) : Prop :=
  ∀ a ∈ as, ∀ k, a = .var (.t k) → n < k ∧ k ≤ n'

theorem frame_refl (n : Nat) (σ : Ident → Word) : Frame n n σ σ := fun _ _ => rfl

theorem frame_trans {n1 n2 n3 : Nat} {σ1 σ2 σ3 : Ident → Word} (h12 : n1 ≤ n2) (h23 : n2 ≤ n3)
    (a : Frame n1 n2 σ1 σ2) (b : Frame n2 n3 σ2 σ3) : Frame n1 n3 σ1 σ3 := by
  intro i hi
  rw [b i (fun k hk => by rcases hi k hk with h | h <;> omega), a i (fun k hk => by rcases hi k hk with h | h <;> omega)]

theorem agree_frame {c : CVar → Word} {σ σ' : Ident → Word} {n n' : Nat} (ha : Agree c σ)
    (hf : Frame n n' σ σ') : Agree c σ' := by
  intro x; rw [hf (.v x) (by intro k hk; cases hk)]; exact ha x

theorem upd_one {α : Type} [DecidableEq α] (σ : α → Word) (x : α) (v : Word) (z : α) :
    upd σ [x] [v] z = if z = x then v else σ z := by
  simp [upd]

/-! ## Blocks -/

theorem sblk_app {SO : SOracle St H} {σ : Ident → Word} {st : St} {l1 l2 : List SStmt} {σ1 st1}
    {o : OutS St H} (h1 : ExecS SO σ st (.block l1) (.normal σ1 st1)) (h2 : ExecS SO σ1 st1 (.block l2) o) :
    ExecS SO σ st (.block (l1 ++ l2)) o := by
  induction l1 generalizing σ st with
  | nil => cases h1; exact h2
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt _ hab => simp [OutS.abrupt] at hab

theorem sblk_app_abrupt {SO : SOracle St H} {σ : Ident → Word} {st : St} {l1 l2 : List SStmt}
    {o : OutS St H} (h1 : ExecS SO σ st (.block l1) o) (ho : o.abrupt) : ExecS SO σ st (.block (l1 ++ l2)) o := by
  induction l1 generalizing σ st with
  | nil => cases h1; simp [OutS.abrupt] at ho
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt hs hab => exact .blockAbrupt hs hab

theorem sblk_single {SO : SOracle St H} {σ : Ident → Word} {st : St} {s : SStmt} {o : OutS St H}
    (h : ExecS SO σ st s o) : ExecS SO σ st (.block [s]) o := by
  cases o with
  | normal => exact .blockCons h .blockNil
  | _ => exact .blockAbrupt h (by simp [OutS.abrupt])

theorem sblk_single_inv {SO : SOracle St H} {σ : Ident → Word} {st : St} {s : SStmt} {o : OutS St H}
    (h : ExecS SO σ st (.block [s]) o) : ExecS SO σ st s o := by
  cases h with
  | blockCons hs hn => cases hn; exact hs
  | blockAbrupt hs _ => exact hs

/-! ## Expressions -/

theorem flatArgs_length (C : Cfg) : ∀ (es : List Expr) (n : Nat), (flatArgs C es n).2.1.length = es.length
  | [], _ => rfl
  | .lit _ :: es, n => by simp [flatArgs, flatArgs_length C es n]
  | .var _ :: es, n => by simp [flatArgs, flatArgs_length C es n]
  | .call _ _ :: es, n => by simp [flatArgs, flatArgs_length C es n]

mutual
theorem flatE_mono (C : Cfg) : ∀ (e : Expr) (n : Nat), n ≤ (flatE C e n).2.2
  | .lit _, _ => by simp [flatE]
  | .var _, _ => by simp [flatE]
  | .call _ args, n => by simp only [flatE]; exact flatArgs_mono C args n
theorem flatArgs_mono (C : Cfg) : ∀ (es : List Expr) (n : Nat), n ≤ (flatArgs C es n).2.2
  | [], _ => by simp [flatArgs]
  | .lit _ :: es, n => by simp only [flatArgs]; exact flatArgs_mono C es n
  | .var _ :: es, n => by simp only [flatArgs]; exact flatArgs_mono C es n
  | .call f as :: es, n => by
    simp only [flatArgs]
    have h1 := flatArgs_mono C es n
    have h2 := flatE_mono C (.call f as) (flatArgs C es n).2.2
    omega
end

/-- What flattening guarantees, for one expression or for arguments. -/
def FlatOk (C : Cfg) (SO : SOracle St H) (σ : Ident → Word) (st : St) (n : Nat) : Code → Res St H → Prop
  | .one e, .val st' vs =>
      ∃ σ' st1, ExecS SO σ st (.block (flatE C e n).1) (.normal σ' st1) ∧
        EvR SO σ' st1 (flatE C e n).2.1 (.val st' vs) ∧ Frame n (flatE C e n).2.2 σ σ'
  | .one e, .halt st' h =>
      (∃ k, ExecS SO σ st (.block (flatE C e n).1) (.halt st' h k)) ∨
      (∃ σ' st1 k, ExecS SO σ st (.block (flatE C e n).1) (.normal σ' st1) ∧
        EvR SO σ' st1 (flatE C e n).2.1 (.halt st' h k) ∧ Frame n (flatE C e n).2.2 σ σ')
  | .args es, .val st' vs =>
      ∃ σ', ExecS SO σ st (.block (flatArgs C es n).1) (.normal σ' st') ∧
        (flatArgs C es n).2.1.map (evalA σ') = vs ∧ Frame n (flatArgs C es n).2.2 σ σ' ∧
        TempsIn n (flatArgs C es n).2.2 (flatArgs C es n).2.1
  | .args es, .halt st' h => ∃ k, ExecS SO σ st (.block (flatArgs C es n).1) (.halt st' h k)

theorem evalA_frame {σ σ' : Ident → Word} {n n' m : Nat} {as : List Atom} (hf : Frame n' m σ σ')
    (ht : TempsIn n n' as) : as.map (evalA σ') = as.map (evalA σ) := by
  apply List.map_congr_left
  intro a ha
  cases a with
  | lit v => rfl
  | var x =>
    simp only [evalA]
    apply hf
    intro k hk
    subst hk
    have := ht _ ha k rfl
    omega

theorem tempsIn_mono {n n' m : Nat} {as : List Atom} (h : TempsIn n n' as) (hm : n' ≤ m) : TempsIn n m as := by
  intro a ha k hk; have := h a ha k hk; omega

theorem flat_ok {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {c : CVar → Word} {st : St} {k : Code} {R : Res St H} (h : Ev O (proj c) st k R) :
    ∀ n σ, Agree c σ → FlatOk C SO σ st n k R := by
  induction h with
  | lit => intro n σ _; exact ⟨σ, _, .blockNil, .atom, frame_refl n σ⟩
  | @var st x =>
    intro n σ ha
    refine ⟨σ, _, .blockNil, ?_, frame_refl n σ⟩
    have : proj c x = evalA σ (.var (.v x)) := by simp [evalA, ha x, proj]
    rw [this]; exact .atom
  | @call st st1 f args vs r _ ho ih =>
    intro n σ ha
    obtain ⟨σ', e1, hv, hf, _⟩ := ih n σ ha
    cases r with
    | val st' ws =>
      refine ⟨σ', st1, e1, ?_, hf⟩
      simp only [flatE]
      exact .ok (by rw [hv]; exact hy.val _ _ _ _ _ ho)
    | halt st' h =>
      right
      rcases hy.halt _ _ _ _ _ ho with he | hp
      · cases hq : C.q f with
        | false => exact absurd he (hy.noErr f hq _ _ _ _)
        | true =>
          refine ⟨σ', st1, .err, e1, ?_, hf⟩
          simp only [flatE, hq]
          exact .err (by rw [hv]; exact he)
      · refine ⟨σ', st1, .panic, e1, ?_, hf⟩
        simp only [flatE]
        exact .panic (by rw [hv]; exact hp)
  | @callHalt st st1 f args h _ ih =>
    intro n σ ha
    obtain ⟨k, e1⟩ := ih n σ ha
    exact Or.inl ⟨k, by simp only [flatE]; exact e1⟩
  | nil =>
    intro n σ _
    exact ⟨σ, .blockNil, rfl, frame_refl n σ, by intro a ha; simp [flatArgs] at ha⟩
  | @cons st st1 st2 e es vs v he1 he2 ih1 ih2 =>
    intro n σ ha
    obtain ⟨σ1, e1, hv1, hf1, ht1⟩ := ih1 n σ ha
    have ha1 := agree_frame ha hf1
    cases e with
    | lit u =>
      cases he2
      exact ⟨σ1, by simp only [flatArgs]; exact e1, by simp [flatArgs, hv1, evalA], hf1,
        by intro a ha k hk; simp only [flatArgs, List.mem_cons] at ha; rcases ha with rfl | ha
           · cases hk
           · exact ht1 a ha k hk⟩
    | var x =>
      cases he2
      exact ⟨σ1, by simp only [flatArgs]; exact e1, by simp [flatArgs, hv1, evalA, ha1 x, proj], hf1,
        by intro a ha k hk; simp only [flatArgs, List.mem_cons] at ha; rcases ha with rfl | ha
           · cases hk
           · exact ht1 a ha k hk⟩
    | call f as =>
      obtain ⟨σ2, st3, e2, hr2, hf2⟩ := ih2 (flatArgs C es n).2.2 σ1 ha1
      have hm1 := flatArgs_mono C es n
      have hm2 := flatE_mono C (.call f as) (flatArgs C es n).2.2
      simp only [FlatOk, flatArgs]
      generalize hm : (flatE C (.call f as) (flatArgs C es n).2.2).2.2 = m at *
      have elet : ExecS SO σ2 st3 (.let_ [.t (m + 1)] (flatE C (.call f as) (flatArgs C es n).2.2).2.1)
          (.normal (upd σ2 [.t (m + 1)] [v]) st2) := .let_ hr2 rfl
      have hf3 : Frame m (m + 1) σ2 (upd σ2 [.t (m + 1)] [v]) := by
        intro i hi; rw [upd_one]
        split
        · rename_i hh; subst hh; have := hi (m + 1) rfl; omega
        · rfl
      have hfall : Frame n (m + 1) σ (upd σ2 [.t (m + 1)] [v]) :=
        frame_trans (by omega) (by omega) (frame_trans hm1 hm2 hf1 hf2) hf3
      refine ⟨upd σ2 [.t (m + 1)] [v], ?_, ?_, hfall, ?_⟩
      · exact sblk_app (sblk_app e1 e2) (sblk_single elet)
      · simp only [List.map_cons]
        congr 1
        · simp [evalA, upd]
        · rw [← hv1]
          exact evalA_frame (n := n) (n' := (flatArgs C es n).2.2)
            (frame_trans hm2 (by omega) hf2 hf3) ht1
      · intro a ha k hk
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · cases hk; omega
        · have := ht1 a ha k hk; omega
  | @haltTail st st1 e es h _ ih =>
    intro n σ ha
    obtain ⟨k, e1⟩ := ih n σ ha
    refine ⟨k, ?_⟩
    cases e with
    | lit => simp only [flatArgs]; exact e1
    | var => simp only [flatArgs]; exact e1
    | call f as => simp only [flatArgs]; exact sblk_app_abrupt (sblk_app_abrupt e1 (by simp [OutS.abrupt])) (by simp [OutS.abrupt])
  | @haltHead st st1 st2 e es vs h he1 he2 ih1 ih2 =>
    intro n σ ha
    obtain ⟨σ1, e1, _, hf1, _⟩ := ih1 n σ ha
    have ha1 := agree_frame ha hf1
    cases e with
    | lit => cases he2
    | var => cases he2
    | call f as =>
      rcases ih2 (flatArgs C es n).2.2 σ1 ha1 with ⟨k, e2⟩ | ⟨σ2, st3, k, e2, hr2, _⟩
      · exact ⟨k, by simp only [flatArgs]; exact sblk_app_abrupt (sblk_app e1 e2) (by simp [OutS.abrupt])⟩
      · exact ⟨k, by
          simp only [flatArgs]
          exact sblk_app (sblk_app e1 e2) (sblk_single (.letHalt hr2))⟩

end Hyperdrive.Surface
