import Hyperdrive.Semantics
import Hyperdrive.Lower

/-!
# Correctness of the lowering

`lower_correct`: every execution of a Yul statement is matched by an
execution of its Cairo-Core lowering, from any Cairo-Core environment that
agrees with the Yul one on Yul's variables, ending in the same world state
with corresponding outcomes and agreeing environments. Calls (builtins and
user functions) mean the same on both sides (the oracle `O`).

`call_correct` lifts this to user functions.
-/

namespace Hyperdrive

variable {St H : Type} {O : Oracle St H}

/-! ## Environments -/

theorem proj_upd_user (c : CVar → Word) (xs : List Name) (vs : List Word) :
    proj (upd c (xs.map .user) vs) = upd (proj c) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      funext z
      have hz := congrFun (ih vs) z
      simp only [proj] at hz
      simp only [List.map, upd, proj, CVar.user.injEq]
      by_cases h : z = x
      · simp [h]
      · simp [h, hz]

theorem proj_upd_sw (c : CVar → Word) (vs : List Word) : proj (upd c [.sw] vs) = proj c := by
  cases vs <;> funext z <;> simp [proj, upd]

theorem proj_upd_stop (c : CVar → Word) (vs : List Word) : proj (upd c [.stop] vs) = proj c := by
  cases vs <;> funext z <;> simp [proj, upd]

/-! ## Outcome correspondence -/

/-- How a Yul outcome is represented in Cairo-Core. `w`: inside a
continue-wrapper, where `break`/`continue` become `break true`/`break false`. -/
def Rel (w : Bool) : OutY St H → OutC St H → Prop
  | .normal y st, .normal c st' => proj c = y ∧ st' = st
  | .brk y st, .brk c st' => w = false ∧ proj c = y ∧ st' = st
  | .brk y st, .brkv b c st' => w = true ∧ b = true ∧ proj c = y ∧ st' = st
  | .cont y st, .cont c st' => w = false ∧ proj c = y ∧ st' = st
  | .cont y st, .brkv b c st' => w = true ∧ b = false ∧ proj c = y ∧ st' = st
  | .leave y st, .ret c st' => proj c = y ∧ st' = st
  | .halt st h, .halt st' h' => st' = st ∧ h' = h
  | _, _ => False

theorem rel_normal {w : Bool} {y : Name → Word} {st : St} {oc : OutC St H}
    (r : Rel w (.normal y st) oc) : ∃ c, oc = .normal c st ∧ proj c = y := by
  cases oc with
  | normal c st' => simp only [Rel] at r; obtain ⟨h1, rfl⟩ := r; exact ⟨c, rfl, h1⟩
  | brk => simp [Rel] at r
  | cont => simp [Rel] at r
  | brkv => simp [Rel] at r
  | ret => simp [Rel] at r
  | halt => simp [Rel] at r

theorem rel_brk {w : Bool} {y : Name → Word} {st : St} {oc : OutC St H}
    (r : Rel w (.brk y st) oc) :
    ∃ c, proj c = y ∧ ((w = false ∧ oc = .brk c st) ∨ (w = true ∧ oc = .brkv true c st)) := by
  cases oc with
  | brk c st' => simp only [Rel] at r; obtain ⟨hw, hp, rfl⟩ := r; exact ⟨c, hp, Or.inl ⟨hw, rfl⟩⟩
  | brkv b c st' =>
    simp only [Rel] at r; obtain ⟨hw, rfl, hp, rfl⟩ := r; exact ⟨c, hp, Or.inr ⟨hw, rfl⟩⟩
  | normal => simp [Rel] at r
  | cont => simp [Rel] at r
  | ret => simp [Rel] at r
  | halt => simp [Rel] at r

/-- A body outcome after which `post` runs, as seen in Cairo-Core. -/
theorem rel_next {w : Bool} {ob : OutY St H} {oc : OutC St H} {y2 : Name → Word} {st2 : St}
    (r : Rel w ob oc) (hn : ob.next y2 st2) :
    ∃ c, proj c = y2 ∧
      (oc = .normal c st2 ∨ (w = false ∧ oc = .cont c st2) ∨ (w = true ∧ oc = .brkv false c st2)) := by
  cases ob with
  | normal y st =>
    simp only [OutY.next] at hn; obtain ⟨rfl, rfl⟩ := hn
    obtain ⟨c, rfl, hp⟩ := rel_normal r
    exact ⟨c, hp, Or.inl rfl⟩
  | cont y st =>
    simp only [OutY.next] at hn; obtain ⟨rfl, rfl⟩ := hn
    cases oc with
    | cont c st' =>
      simp only [Rel] at r; obtain ⟨hw, hp, rfl⟩ := r
      exact ⟨c, hp, Or.inr (Or.inl ⟨hw, rfl⟩)⟩
    | brkv b c st' =>
      simp only [Rel] at r; obtain ⟨hw, rfl, hp, rfl⟩ := r
      exact ⟨c, hp, Or.inr (Or.inr ⟨hw, rfl⟩)⟩
    | normal => simp [Rel] at r
    | brk => simp [Rel] at r
    | ret => simp [Rel] at r
    | halt => simp [Rel] at r
  | brk => simp [OutY.next] at hn
  | leave => simp [OutY.next] at hn
  | halt => simp [OutY.next] at hn

theorem rel_abrupt {w : Bool} {o : OutY St H} {oc : OutC St H} (ho : o.abrupt) (r : Rel w o oc) :
    oc.abrupt := by
  cases o <;> cases oc <;> simp [Rel, OutY.abrupt, OutC.abrupt] at r ho ⊢

theorem rel_exit {w : Bool} {o : OutY St H} {oc : OutC St H} (ho : o.exit) (r : Rel w o oc) :
    oc.exit := by
  cases o <;> cases oc <;> simp [Rel, OutY.exit, OutC.exit] at r ho ⊢

/-- For `leave` and halts the wrapper context is irrelevant. -/
theorem rel_exit_w {w w' : Bool} {o : OutY St H} {oc : OutC St H} (ho : o.exit) (r : Rel w o oc) :
    Rel w' o oc := by
  cases o <;> cases oc <;> simp [Rel, OutY.exit] at r ho ⊢ <;> exact r

theorem exit_abrupt {oc : OutC St H} (h : oc.exit) : oc.abrupt := by
  cases oc <;> simp [OutC.exit, OutC.abrupt] at h ⊢

/-! ## Cairo-Core blocks -/

theorem blk_app {c : CVar → Word} {st : St} {l1 l2 : List CStmt} {c1 st1} {o : OutC St H}
    (h1 : ExecC O c st (.block l1) (.normal c1 st1)) (h2 : ExecC O c1 st1 (.block l2) o) :
    ExecC O c st (.block (l1 ++ l2)) o := by
  induction l1 generalizing c st with
  | nil => cases h1; exact h2
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt _ hab => simp [OutC.abrupt] at hab

theorem blk_app_abrupt {c : CVar → Word} {st : St} {l1 l2 : List CStmt} {o : OutC St H}
    (h1 : ExecC O c st (.block l1) o) (ho : o.abrupt) : ExecC O c st (.block (l1 ++ l2)) o := by
  induction l1 generalizing c st with
  | nil => cases h1; simp [OutC.abrupt] at ho
  | cons s ss ih =>
    cases h1 with
    | blockCons hs hss => exact .blockCons hs (ih hss)
    | blockAbrupt hs hab => exact .blockAbrupt hs hab

theorem blk_single {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H}
    (h : ExecC O c st s o) : ExecC O c st (.block [s]) o := by
  cases o with
  | normal => exact .blockCons h .blockNil
  | brk => exact .blockAbrupt h (by simp [OutC.abrupt])
  | cont => exact .blockAbrupt h (by simp [OutC.abrupt])
  | brkv => exact .blockAbrupt h (by simp [OutC.abrupt])
  | ret => exact .blockAbrupt h (by simp [OutC.abrupt])
  | halt => exact .blockAbrupt h (by simp [OutC.abrupt])

/-! ## `continue` analysis -/

theorem select_cont {v : Word} {cs : List (Word × List Stmt)} {d : Option (List Stmt)} {b : List Stmt}
    (hs : select v cs d = some b) (hb : hasContL b = true) :
    (hasContCases cs || hasContOpt d) = true := by
  induction cs with
  | nil => simp only [select] at hs; subst hs; simp [hasContCases, hasContOpt, hb]
  | cons p cs ih =>
    obtain ⟨u, b'⟩ := p
    simp only [select] at hs
    split at hs <;> rename_i hu
    · cases hs; simp [hasContCases, hb]
    · have h := ih hs
      simp only [hasContCases, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- Only a statement containing `continue` can end in `continue`. -/
theorem cont_has {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H} (h : ExecY O y st s o) :
    ∀ y' st', o = .cont y' st' → hasCont s = true := by
  induction h with
  | blockCons _ _ _ ih2 =>
    intro y' st' ho
    have h2 := ih2 y' st' ho
    simp only [hasCont, hasContL, Bool.or_eq_true] at h2 ⊢
    exact Or.inr h2
  | blockAbrupt _ _ ih =>
    intro y' st' ho
    have h1 := ih y' st' ho
    simp only [hasCont, hasContL, Bool.or_eq_true] at h1 ⊢
    exact Or.inl h1
  | ifTrue _ _ _ ih =>
    intro y' st' ho
    have h1 := ih y' st' ho
    simpa [hasCont] using h1
  | switchHit _ hs _ ih =>
    intro y' st' ho
    have h1 := ih y' st' ho
    simp only [hasCont] at h1 ⊢
    exact select_cont hs h1
  | for_ _ _ _ ih2 =>
    intro y' st' ho
    have h2 := ih2 y' st' ho
    simp [hasCont] at h2
  | forExit _ hx _ => intro y' st' ho; subst ho; simp [OutY.exit] at hx
  | loopNext _ _ _ _ _ _ _ _ ih => intro y' st' ho; have h := ih y' st' ho; simp [hasCont] at h
  | loopBodyExit _ _ _ hx _ => intro y' st' ho; subst ho; simp [OutY.exit] at hx
  | loopPostExit _ _ _ _ _ hx _ _ => intro y' st' ho; subst ho; simp [OutY.exit] at hx
  | cont => intros; simp [hasCont]
  | blockNil => intro _ _ ho; cases ho
  | letSome => intro _ _ ho; cases ho
  | letNone => intro _ _ ho; cases ho
  | letHalt => intro _ _ ho; cases ho
  | assign => intro _ _ ho; cases ho
  | assignHalt => intro _ _ ho; cases ho
  | expr => intro _ _ ho; cases ho
  | exprHalt => intro _ _ ho; cases ho
  | ifFalse => intro _ _ ho; cases ho
  | ifHalt => intro _ _ ho; cases ho
  | switchMiss => intro _ _ ho; cases ho
  | switchHalt => intro _ _ ho; cases ho
  | brk => intro _ _ ho; cases ho
  | leave => intro _ _ ho; cases ho
  | loopDone => intro _ _ ho; cases ho
  | loopHalt => intro _ _ ho; cases ho
  | loopBreak => intro _ _ ho; cases ho

/-! ## Switch -/

theorem cases_hit {w : Bool} {v : Word} {cs : List (Word × List Stmt)} {d : Option (List Stmt)}
    {b : List Stmt} {c : CVar → Word} {st : St} {o : OutC St H}
    (hs : select v cs d = some b) (hsw : c .sw = v) (hb : ExecC O c st (.block (lowerL w b)) o) :
    ExecC O c st (lowerCases w cs (lowerOpt w d)) o := by
  induction cs with
  | nil => simp only [select] at hs; subst hs; simpa [lowerCases, lowerOpt] using hb
  | cons p cs ih =>
    obtain ⟨u, b'⟩ := p
    simp only [select] at hs
    simp only [lowerCases]
    split at hs <;> rename_i hu
    · cases hs; exact .ifEqYes (hsw.trans hu.symm) hb
    · exact .ifEqNo (fun h => hu (h.symm.trans hsw)) (ih hs)

theorem cases_miss {w : Bool} {v : Word} {cs : List (Word × List Stmt)} {d : Option (List Stmt)}
    {c : CVar → Word} {st : St}
    (hs : select v cs d = none) (hsw : c .sw = v) :
    ExecC O c st (lowerCases w cs (lowerOpt w d)) (.normal c st) := by
  induction cs with
  | nil => simp only [select] at hs; subst hs; simp only [lowerCases, lowerOpt]; exact .blockNil
  | cons p cs ih =>
    obtain ⟨u, b'⟩ := p
    simp only [select] at hs
    simp only [lowerCases]
    split at hs <;> rename_i hu
    · cases hs
    · exact .ifEqNo (fun h => hu (h.symm.trans hsw)) (ih hs)

/-! ## Loops -/

theorem mkLoop_true (c : Expr) (bw bp p : List CStmt) :
    mkLoop c true bw bp p = .loop (.block (.ifZBrk c :: .vloop (.block (bw ++ [.brkv false])) :: .ifStopBrk :: p)) :=
  rfl

theorem mkLoop_false (c : Expr) (bw bp p : List CStmt) :
    mkLoop c false bw bp p = .loop (.block (.ifZBrk c :: (bp ++ p))) :=
  rfl

/-- A wrapped body that ends normally or with `continue` leaves the wrapper
with `break false`. -/
theorem wrapped_next {cc : CVar → Word} {st1 : St} {body : List Stmt} {ob : OutY St H}
    {oc : OutC St H} {y2 : Name → Word} {st2 : St}
    (eb : ExecC O cc st1 (.block (lowerL true body)) oc) (rb : Rel true ob oc) (hn : ob.next y2 st2) :
    ∃ c2, proj c2 = y2 ∧ ExecC O cc st1 (.block (lowerL true body ++ [.brkv false])) (.brkv false c2 st2) := by
  obtain ⟨c2, hp, h⟩ := rel_next rb hn
  rcases h with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
  · exact ⟨c2, hp, blk_app eb (blk_single .brkv)⟩
  · cases h
  · exact ⟨c2, hp, blk_app_abrupt eb (by simp [OutC.abrupt])⟩

/-- An unwrapped body (no `continue`) after which `post` runs ended normally. -/
theorem direct_next {y : Name → Word} {st1 : St} {body : List Stmt} {ob : OutY St H}
    {y2 : Name → Word} {st2 : St}
    (hb : ExecY O y st1 (.block body) ob) (hn : ob.next y2 st2) (hcb : hasContL body = false) :
    ob = .normal y2 st2 := by
  cases ob with
  | normal => simp only [OutY.next] at hn; obtain ⟨rfl, rfl⟩ := hn; rfl
  | cont =>
    simp only [OutY.next] at hn; obtain ⟨rfl, rfl⟩ := hn
    have h := cont_has hb _ _ rfl
    simp [hasCont, hcb] at h
  | brk => simp [OutY.next] at hn
  | leave => simp [OutY.next] at hn
  | halt => simp [OutY.next] at hn

/-! ## Main theorem -/

theorem lower_correct {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY O y st s o) :
    ∀ (w : Bool) (c : CVar → Word), proj c = y →
      ∃ oc, ExecC O c st (lowerS w s) oc ∧ Rel w o oc := by
  induction h with
  | blockNil =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS, lowerL]; exact .blockNil, by simp [Rel]⟩
  | blockCons _ _ ih1 ih2 =>
    intro w c hc
    obtain ⟨oc1, e1, r1⟩ := ih1 w c hc
    obtain ⟨c1, rfl, hp1⟩ := rel_normal r1
    obtain ⟨oc2, e2, r2⟩ := ih2 w c1 hp1
    refine ⟨oc2, ?_, r2⟩
    simp only [lowerS, lowerL] at e2 ⊢
    exact .blockCons e1 e2
  | blockAbrupt _ hab ih =>
    intro w c hc
    obtain ⟨oc, e, r⟩ := ih w c hc
    exact ⟨oc, by simp only [lowerS, lowerL]; exact .blockAbrupt e (rel_abrupt hab r), r⟩
  | letSome he hl =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .letSome he (by simp [hl]), by simp [Rel, proj_upd_user]⟩
  | letNone =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .letNone,
      by simp [Rel, proj_upd_user, List.map_map, Function.comp_def]⟩
  | letHalt he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .letHalt he, by simp [Rel]⟩
  | assign he hl =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .assign he (by simp [hl]), by simp [Rel, proj_upd_user]⟩
  | assignHalt he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .assignHalt he, by simp [Rel]⟩
  | expr he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .expr he, by simp [Rel]⟩
  | exprHalt he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .exprHalt he, by simp [Rel]⟩
  | ifFalse he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .ifNZFalse he, by simp [Rel]⟩
  | ifTrue he hv _ ih =>
    intro w c hc; subst hc
    obtain ⟨oc, e, r⟩ := ih w c rfl
    refine ⟨oc, ?_, r⟩
    simp only [lowerS] at e ⊢
    exact .ifNZTrue he hv e
  | ifHalt he =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .ifNZHalt he, by simp [Rel]⟩
  | @switchHit y st st1 e cs d v b o he hs _ ih =>
    intro w c hc; subst hc
    have hp : proj (upd c [CVar.sw] [v]) = proj c := proj_upd_sw c [v]
    have hsw : (upd c [CVar.sw] [v]) CVar.sw = v := by simp [upd]
    obtain ⟨oc, eb, r⟩ := ih w (upd c [CVar.sw] [v]) hp
    refine ⟨oc, ?_, r⟩
    simp only [lowerS] at eb ⊢
    exact .blockCons (.letSome he rfl) (blk_single (cases_hit hs hsw eb))
  | @switchMiss y st st1 e cs d v he hs =>
    intro w c hc; subst hc
    have hp : proj (upd c [CVar.sw] [v]) = proj c := proj_upd_sw c [v]
    have hsw : (upd c [CVar.sw] [v]) CVar.sw = v := by simp [upd]
    refine ⟨.normal (upd c [CVar.sw] [v]) st1, ?_, by simp [Rel, hp]⟩
    simp only [lowerS]
    exact .blockCons (.letSome he rfl) (blk_single (cases_miss hs hsw))
  | @switchHalt y st st1 e cs d hh he =>
    intro w c hc; subst hc
    refine ⟨.halt st1 hh, ?_, by simp [Rel]⟩
    simp only [lowerS]
    exact .blockAbrupt (.letHalt he) (by simp [OutC.abrupt])
  | brk =>
    intro w c hc; subst hc
    cases w
    · exact ⟨_, by simp [lowerS]; exact .brk, by simp [Rel]⟩
    · exact ⟨_, by simp [lowerS]; exact .brkv, by simp [Rel]⟩
  | cont =>
    intro w c hc; subst hc
    cases w
    · exact ⟨_, by simp [lowerS]; exact .cont, by simp [Rel]⟩
    · exact ⟨_, by simp [lowerS]; exact .brkv, by simp [Rel]⟩
  | leave =>
    intro w c hc; subst hc
    exact ⟨_, by simp only [lowerS]; exact .ret, by simp [Rel]⟩
  | for_ _ _ ihi ihl =>
    intro w c hc
    obtain ⟨oc1, e1, r1⟩ := ihi w c hc
    obtain ⟨c1, rfl, hp1⟩ := rel_normal r1
    obtain ⟨oc, e2, r⟩ := ihl w c1 hp1
    refine ⟨oc, ?_, r⟩
    simp only [lowerS] at e1 e2 ⊢
    exact blk_app e1 (blk_single e2)
  | forExit _ hx ih =>
    intro w c hc
    obtain ⟨oc, e, r⟩ := ih w c hc
    refine ⟨oc, ?_, r⟩
    simp only [lowerS] at e ⊢
    exact blk_app_abrupt e (exit_abrupt (rel_exit hx r))
  | @loopDone y st st1 cnd post body he =>
    intro w c hc; subst hc
    refine ⟨.normal c st1, ?_, by simp [Rel]⟩
    simp only [lowerS]
    cases hasContL body
    · rw [mkLoop_false]; exact .loopBrk (.blockAbrupt (.ifZBrkYes he) (by simp [OutC.abrupt]))
    · rw [mkLoop_true]; exact .loopBrk (.blockAbrupt (.ifZBrkYes he) (by simp [OutC.abrupt]))
  | @loopHalt y st st1 cnd post body hh he =>
    intro w c hc; subst hc
    refine ⟨.halt st1 hh, ?_, by simp [Rel]⟩
    simp only [lowerS]
    cases hasContL body
    · rw [mkLoop_false]
      exact .loopExit (.blockAbrupt (.ifZBrkHalt he) (by simp [OutC.abrupt])) (by simp [OutC.exit])
    · rw [mkLoop_true]
      exact .loopExit (.blockAbrupt (.ifZBrkHalt he) (by simp [OutC.abrupt])) (by simp [OutC.exit])
  | @loopNext y st st1 y2 st2 y3 st3 cnd post body v ob o he hv hb hn _ _ ihb ihp ihl =>
    intro w cc hcc; subst hcc
    simp only [lowerS] at ihl ⊢
    cases hcb : hasContL body
    · -- no `continue`: the body runs directly in the loop
      have hob := direct_next hb hn hcb
      subst hob
      obtain ⟨ob', eb, rb⟩ := ihb false cc rfl
      obtain ⟨c2, rfl, hp2⟩ := rel_normal rb
      obtain ⟨op', ep, rp⟩ := ihp false c2 hp2
      obtain ⟨c3, rfl, hp3⟩ := rel_normal rp
      obtain ⟨oc, el, rl⟩ := ihl w c3 hp3
      refine ⟨oc, ?_, rl⟩
      rw [hcb, mkLoop_false] at el
      rw [mkLoop_false]
      simp only [lowerS] at eb ep
      exact .loopNext (.blockCons (.ifZBrkNo he hv) (blk_app eb ep)) el
    · -- with `continue`: the body runs in the value loop
      obtain ⟨ob', eb, rb⟩ := ihb true cc rfl
      simp only [lowerS] at eb
      obtain ⟨c2, hp2, ew⟩ := wrapped_next eb rb hn
      have hp2' : proj (upd c2 [CVar.stop] [boolWord false]) = y2 := by rw [proj_upd_stop]; exact hp2
      have h0 : (upd c2 [CVar.stop] [boolWord false]) CVar.stop = 0 := by simp [upd, boolWord]
      obtain ⟨op', ep, rp⟩ := ihp false _ hp2'
      obtain ⟨c3, rfl, hp3⟩ := rel_normal rp
      obtain ⟨oc, el, rl⟩ := ihl w c3 hp3
      refine ⟨oc, ?_, rl⟩
      rw [hcb, mkLoop_true] at el
      rw [mkLoop_true]
      simp only [lowerS] at ep
      exact .loopNext (.blockCons (.ifZBrkNo he hv) (.blockCons (.vloopVal ew) (.blockCons (.stopNo h0) ep))) el
  | @loopBreak y st st1 y2 st2 cnd post body v he hv hb ihb =>
    intro w cc hcc; subst hcc
    simp only [lowerS]
    cases hcb : hasContL body
    · obtain ⟨ob', eb, rb⟩ := ihb false cc rfl
      simp only [lowerS] at eb
      obtain ⟨c2, hp2, hob⟩ := rel_brk rb
      rcases hob with ⟨_, rfl⟩ | ⟨h, _⟩
      · refine ⟨.normal c2 st2, ?_, by simp [Rel, hp2]⟩
        rw [mkLoop_false]
        exact .loopBrk (.blockCons (.ifZBrkNo he hv) (blk_app_abrupt eb (by simp [OutC.abrupt])))
      · cases h
    · obtain ⟨ob', eb, rb⟩ := ihb true cc rfl
      simp only [lowerS] at eb
      obtain ⟨c2, hp2, hob⟩ := rel_brk rb
      rcases hob with ⟨h, _⟩ | ⟨_, rfl⟩
      · cases h
      · have hp2' : proj (upd c2 [CVar.stop] [boolWord true]) = y2 := by rw [proj_upd_stop]; exact hp2
        have h1 : (upd c2 [CVar.stop] [boolWord true]) CVar.stop ≠ 0 := by simp [upd, boolWord]
        refine ⟨.normal (upd c2 [CVar.stop] [boolWord true]) st2, ?_, by simp [Rel, hp2']⟩
        rw [mkLoop_true]
        have ew : ExecC O cc st1 (.block (lowerL true body ++ [.brkv false])) (.brkv true c2 st2) :=
          blk_app_abrupt eb (by simp [OutC.abrupt])
        exact .loopBrk (.blockCons (.ifZBrkNo he hv)
          (.blockCons (.vloopVal ew) (.blockAbrupt (.stopYes h1) (by simp [OutC.abrupt]))))
  | @loopBodyExit y st st1 cnd post body v o he hv hb hx ihb =>
    intro w cc hcc; subst hcc
    simp only [lowerS]
    cases hcb : hasContL body
    · obtain ⟨ob', eb, rb⟩ := ihb false cc rfl
      simp only [lowerS] at eb
      have hx' := rel_exit hx rb
      refine ⟨ob', ?_, rel_exit_w hx rb⟩
      rw [mkLoop_false]
      exact .loopExit (.blockCons (.ifZBrkNo he hv) (blk_app_abrupt eb (exit_abrupt hx'))) hx'
    · obtain ⟨ob', eb, rb⟩ := ihb true cc rfl
      simp only [lowerS] at eb
      have hx' := rel_exit hx rb
      refine ⟨ob', ?_, rel_exit_w hx rb⟩
      rw [mkLoop_true]
      exact .loopExit (.blockCons (.ifZBrkNo he hv)
        (.blockAbrupt (.vloopExit (blk_app_abrupt eb (exit_abrupt hx')) hx') (exit_abrupt hx'))) hx'
  | @loopPostExit y st st1 y2 st2 cnd post body v ob o he hv hb hn hp hx ihb ihp =>
    intro w cc hcc; subst hcc
    simp only [lowerS]
    cases hcb : hasContL body
    · have hob := direct_next hb hn hcb
      subst hob
      obtain ⟨ob', eb, rb⟩ := ihb false cc rfl
      obtain ⟨c2, rfl, hp2⟩ := rel_normal rb
      obtain ⟨op', ep, rp⟩ := ihp false c2 hp2
      have hx' := rel_exit hx rp
      refine ⟨op', ?_, rel_exit_w hx rp⟩
      rw [mkLoop_false]
      simp only [lowerS] at eb ep
      exact .loopExit (.blockCons (.ifZBrkNo he hv) (blk_app eb ep)) hx'
    · obtain ⟨ob', eb, rb⟩ := ihb true cc rfl
      simp only [lowerS] at eb
      obtain ⟨c2, hp2, ew⟩ := wrapped_next eb rb hn
      have hp2' : proj (upd c2 [CVar.stop] [boolWord false]) = y2 := by rw [proj_upd_stop]; exact hp2
      have h0 : (upd c2 [CVar.stop] [boolWord false]) CVar.stop = 0 := by simp [upd, boolWord]
      obtain ⟨op', ep, rp⟩ := ihp false _ hp2'
      have hx' := rel_exit hx rp
      refine ⟨op', ?_, rel_exit_w hx rp⟩
      rw [mkLoop_true]
      simp only [lowerS] at ep
      exact .loopExit (.blockCons (.ifZBrkNo he hv)
        (.blockCons (.vloopVal ew) (.blockCons (.stopNo h0) ep))) hx'

end Hyperdrive
