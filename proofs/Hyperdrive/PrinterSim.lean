import Hyperdrive.PrinterMain

/-!
# `print_ok`
-/

namespace Hyperdrive.Surface

variable {St H : Type}

theorem relS_n {c : CVar → Word} {σ : Ident → Word} {st : St} (h : Agree c σ) :
    RelS (H := H) (.normal c st) (.normal σ st) := by simp [RelS, h]

theorem relS_halt {st : St} {h : H} {k : Kind} : RelS (.halt st h) (.halt st h k) := by simp [RelS]

theorem relS_brk_inv {c : CVar → Word} {st : St} {os : OutS St H} (r : RelS (.brk c st) os) :
    ∃ σ, os = .brk σ st ∧ Agree c σ := by
  cases os with
  | brk σ st' => simp only [RelS] at r; obtain ⟨h, rfl⟩ := r; exact ⟨σ, rfl, h⟩
  | _ => simp [RelS] at r

theorem relS_cont_inv {c : CVar → Word} {st : St} {os : OutS St H} (r : RelS (.cont c st) os) :
    ∃ σ, os = .cont σ st ∧ Agree c σ := by
  cases os with
  | cont σ st' => simp only [RelS] at r; obtain ⟨h, rfl⟩ := r; exact ⟨σ, rfl, h⟩
  | _ => simp [RelS] at r

theorem relS_brkv_inv {b : Bool} {c : CVar → Word} {st : St} {os : OutS St H} (r : RelS (.brkv b c st) os) :
    ∃ σ, os = .brkv b σ st ∧ Agree c σ := by
  cases os with
  | brkv b' σ st' => simp only [RelS] at r; obtain ⟨rfl, h, rfl⟩ := r; exact ⟨σ, rfl, h⟩
  | _ => simp [RelS] at r

theorem agree_sw {c : CVar → Word} {σ : Ident → Word} (h : Agree c σ) (k : Nat) (vs : List Word) :
    Agree (upd c [.sw] vs) (upd σ [.sw k] vs) := by
  rw [agree_iff] at h ⊢
  rw [vproj_upd_ne _ _ (by intro x; simp), proj_upd_sw, h]

theorem agree_stop {c : CVar → Word} {σ : Ident → Word} (h : Agree c σ) (k : Nat) (vs : List Word) :
    Agree (upd c [.stop] vs) (upd σ [.stop k] vs) := by
  rw [agree_iff] at h ⊢
  rw [vproj_upd_ne _ _ (by intro x; simp), proj_upd_stop, h]

theorem not_sw (ys : List Name) : ¬ (ys.map CVar.user = [CVar.sw]) := by
  intro h; cases ys with
  | nil => simp at h
  | cons y ys => simp at h

theorem abr_halt {st : St} {h : H} {k : Kind} : (OutS.halt st h k : OutS St H).abrupt := trivial

theorem print_ok {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H} (h : ExecC O c st s o) : Goal C SO c st s o := by
  induction h with
  | blockNil =>
    apply goal_of_g2
    intro ss hss a b p σ _ hi
    cases hss
    exact ⟨_, by simp only [printL]; exact .blockNil, relS_n hi.1⟩
  | @blockCons c st c1 st1 s ss o hs hss ih1 ih2 =>
    apply goal_of_g2
    intro ss' hss' a b p σ hok hi
    cases hss'
    simp only [printL]
    cases hok with
    | cons hok1 hokr =>
      obtain ⟨os1, e1, r1⟩ := ih1.1 hok1 p σ hi.1
      obtain ⟨σ1, rfl, ha1⟩ := relS_normal r1
      obtain ⟨os, e2, r2⟩ := ih2.2.1 ss rfl false false _ σ1 hokr (inv_clr ha1)
      exact ⟨os, sblk_app e1 e2, r2⟩
    | @letsw _ _ e _ hokr =>
      cases hs with
      | @letSome _ _ _ _ _ vs he hl =>
        obtain ⟨σ', st', e0, hr, hf⟩ := flat_ok hy he p.n σ hi.1
        match vs, hl with
        | [v], _ =>
        have e1 : ExecS SO σ st (.block (printS C (.letv [.sw] (some e)) p).1)
            (.normal (upd σ' [.sw ((flatE C e p.n).2.2 + 1)] [v]) st1) := by
          simp only [printS, ↓reduceIte]
          exact sblk_app e0 (sblk_single (.let_ hr rfl))
        have hinv : Inv true false (printS C (.letv [.sw] (some e)) p).2 (upd c [.sw] [v])
            (upd σ' [.sw ((flatE C e p.n).2.2 + 1)] [v]) := by
          refine ⟨agree_sw (agree_frame hi.1 hf) _ _, fun _ => ⟨(flatE C e p.n).2.2 + 1, ?_, ?_⟩, by simp⟩
          · simp [printS]
          · simp [upd]
        obtain ⟨os, e2, r2⟩ := ih2.2.1 ss rfl true false _ _ hokr hinv
        exact ⟨os, sblk_app e1 e2, r2⟩
    | chain hch hokr =>
      obtain ⟨k, hk, hsw⟩ := hi.2.1 rfl
      obtain ⟨os1, e1, r1⟩ := ih1.2.2.1 hch p σ k hk hi.1 hsw
      obtain ⟨σ1, rfl, ha1⟩ := relS_normal r1
      obtain ⟨os, e2, r2⟩ := ih2.2.1 ss rfl false false _ σ1 hokr (inv_clr ha1)
      exact ⟨os, sblk_app e1 e2, r2⟩
    | @vloop _ _ body _ hb hokr =>
      obtain ⟨os1, e1, r1, hpost⟩ := ih1.2.2.2 _ rfl hb p σ hi.1
      obtain ⟨σ1, rfl, ha1⟩ := relS_normal r1
      have hst := hpost _ _ _ _ rfl rfl
      obtain ⟨os, e2, r2⟩ := ih2.2.1 ss rfl false true (printS C (.vloop body) p).2 σ1 hokr
        ⟨ha1, by simp, fun _ => ⟨p.n + 1, by simp [printS], hst⟩⟩
      exact ⟨os, sblk_app e1 e2, r2⟩
    | stopbrk hokr =>
      cases hs with
      | stopNo h0 =>
        obtain ⟨k, hk, hst⟩ := hi.2.2 rfl
        have e1 : ExecS SO σ st (.block (printS C .ifStopBrk p).1) (.normal σ st) := by
          simp only [printS, hk, Option.getD_some]
          exact sblk_single (.stopNo (by rw [hst, h0]))
        obtain ⟨os, e2, r2⟩ := ih2.2.1 ss rfl false false _ σ hokr (inv_clr hi.1)
        exact ⟨os, sblk_app e1 e2, r2⟩
  | @blockAbrupt c st s ss o hs hab ih1 =>
    apply goal_of_g2
    intro ss' hss' a b p σ hok hi
    cases hss'
    simp only [printL]
    cases hok with
    | cons hok1 _ =>
      obtain ⟨os1, e1, r1⟩ := ih1.1 hok1 p σ hi.1
      exact ⟨os1, sblk_app_abrupt e1 (relS_abrupt r1 hab), r1⟩
    | @letsw _ _ e _ _ =>
      cases hs with
      | letSome => simp [OutC.abrupt] at hab
      | letHalt he =>
        rcases flat_ok hy he p.n σ hi.1 with ⟨k, e0⟩ | ⟨σ', st', k, e0, hr, _⟩
        · refine ⟨_, sblk_app_abrupt ?_ abr_halt, relS_halt (k := k)⟩
          simp only [printS, ↓reduceIte]
          exact sblk_app_abrupt e0 abr_halt
        · refine ⟨_, sblk_app_abrupt ?_ abr_halt, relS_halt (k := k)⟩
          simp only [printS, ↓reduceIte]
          exact sblk_app e0 (sblk_single (.letHalt hr))
    | chain hch _ =>
      obtain ⟨k, hk, hsw⟩ := hi.2.1 rfl
      obtain ⟨os1, e1, r1⟩ := ih1.2.2.1 hch p σ k hk hi.1 hsw
      exact ⟨os1, sblk_app_abrupt e1 (relS_abrupt r1 hab), r1⟩
    | vloop hb _ =>
      obtain ⟨os1, e1, r1, _⟩ := ih1.2.2.2 _ rfl hb p σ hi.1
      exact ⟨os1, sblk_app_abrupt e1 (relS_abrupt r1 hab), r1⟩
    | stopbrk _ =>
      cases hs with
      | stopYes h1 =>
        obtain ⟨k, hk, hst⟩ := hi.2.2 rfl
        refine ⟨.brk σ st, sblk_app_abrupt ?_ trivial, by simp [RelS, hi.1]⟩
        simp only [printS, hk, Option.getD_some]
        exact sblk_single (.stopYes (by rw [hst]; exact h1))
      | stopNo => simp [OutC.abrupt] at hab
  | @letSome c st st1 xs e vs he hl =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | @letv ys =>
      obtain ⟨σ', st', e0, hr, hf⟩ := flat_ok hy he p.n σ ha
      refine ⟨_, ?_, relS_n (agree_upd (agree_frame ha hf) ys vs)⟩
      simp only [printS, not_sw, ↓reduceIte]
      exact sblk_app e0 (sblk_single (.let_ hr (by simpa using hl)))
  | @letNone c st xs =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | @letv ys =>
      obtain ⟨σ', e0, hp⟩ := zeros_ok (SO := SO) ys σ st
      refine ⟨_, by simp only [printS]; exact e0, relS_n ?_⟩
      rw [agree_iff] at ha ⊢
      rw [hp, proj_upd_user, List.map_map]
      funext z
      have : ((fun _ => (0 : Word)) ∘ CVar.user) = fun (_ : Name) => (0 : Word) := rfl
      rw [this, upd_zeros, ha]
  | @letHalt c st st1 xs e hh he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | @letv ys =>
      rcases flat_ok hy he p.n σ ha with ⟨k, e0⟩ | ⟨σ', st', k, e0, hr, _⟩
      · refine ⟨_, ?_, relS_halt (k := k)⟩
        simp only [printS, not_sw, ↓reduceIte]
        exact sblk_app_abrupt e0 abr_halt
      · refine ⟨_, ?_, relS_halt (k := k)⟩
        simp only [printS, not_sw, ↓reduceIte]
        exact sblk_app e0 (sblk_single (.letHalt hr))
  | @assign c st st1 xs e vs he hl =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | @assign ys _ hnd =>
      obtain ⟨σ', st', e0, hr, hf⟩ := flat_ok hy he p.n σ ha
      have ha' := agree_frame ha hf
      simp only [printS]
      split
      · rename_i h1
        match ys, vs, hl, h1 with
        | [y], [v], _, _ =>
          refine ⟨_, sblk_app e0 (sblk_single (.set hr)), relS_n ?_⟩
          have := agree_upd ha' [y] [v]
          simpa [idOf] using this
      · rename_i h1
        generalize hm : (flatE C e p.n).2.2 = m at *
        have hlen : (temps (m + 1) (List.map CVar.user ys).length).length = vs.length := by
          rw [temps_length]; exact hl
        have elet : ExecS SO σ' st' (.let_ (temps (m + 1) (ys.map CVar.user).length) (flatE C e p.n).2.1)
            (.normal (upd σ' (temps (m + 1) (ys.map CVar.user).length) vs) st1) := .let_ hr hlen
        obtain ⟨σ2, ems, hp⟩ := multiSet_ok (SO := SO) ys vs (m + 1)
          (upd σ' (temps (m + 1) (ys.map CVar.user).length) vs) st1 hnd (by simpa using hl)
          (fun i hi => upd_temps σ' _ (m + 1) vs hl.symm i (by omega))
        refine ⟨_, sblk_app (sblk_app e0 (sblk_single elet)) ems, relS_n ?_⟩
        rw [agree_iff] at ha' ⊢
        rw [hp, upd_temps_v, ha', proj_upd_user]
  | @assignHalt c st st1 xs e hh he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | @assign ys _ hnd =>
      simp only [printS]
      rcases flat_ok hy he p.n σ ha with ⟨k, e0⟩ | ⟨σ', st', k, e0, hr, _⟩
      · split
        · exact ⟨_, sblk_app_abrupt e0 abr_halt, relS_halt (k := k)⟩
        · exact ⟨_, sblk_app_abrupt (sblk_app_abrupt e0 abr_halt) abr_halt, relS_halt (k := k)⟩
      · split
        · exact ⟨_, sblk_app e0 (sblk_single (.setHalt hr)), relS_halt (k := k)⟩
        · exact ⟨_, sblk_app_abrupt (sblk_app e0 (sblk_single (.letHalt hr))) abr_halt, relS_halt (k := k)⟩
  | @expr c st st1 e he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    obtain ⟨σ', st', e0, hr, hf⟩ := flat_ok hy he p.n σ ha
    exact ⟨_, by simp only [printS]; exact sblk_app e0 (sblk_single (.exec hr)), relS_n (agree_frame ha hf)⟩
  | @exprHalt c st st1 e hh he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    rcases flat_ok hy he p.n σ ha with ⟨k, e0⟩ | ⟨σ', st', k, e0, hr, _⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app_abrupt e0 abr_halt, relS_halt (k := k)⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app e0 (sblk_single (.execHalt hr)), relS_halt (k := k)⟩
  | @ifNZFalse c st st1 e t he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    obtain ⟨σ', st', e0, hc, hf⟩ := cond_ok hy e p.n σ st _ he ha 0 rfl
    refine ⟨_, ?_, relS_n (agree_frame ha hf)⟩
    simp only [printS]
    exact sblk_app e0 (sblk_single (.ifFalse (by simpa using hc)))
  | @ifNZTrue c st st1 e t v o he hv ht iht =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | ifNZ hokt =>
      obtain ⟨σ', st', e0, hc, hf⟩ := cond_ok hy e p.n σ st _ he ha v rfl
      obtain ⟨os, et, rt⟩ := iht.1 hokt ⟨(printCond C e p.n).2.2, none, none⟩ σ' (agree_frame ha hf)
      refine ⟨os, ?_, rt⟩
      simp only [printS]
      have hc' : EvC SO σ' st' (printCond C e p.n).2.1 (.val st1 true) := by simpa [hv] using hc
      exact sblk_app e0 (sblk_single (.ifTrue hc' et))
  | @ifNZHalt c st st1 e t hh he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    rcases cond_ok hy e p.n σ st _ he ha with ⟨k, e0⟩ | ⟨σ', st', k, e0, hc, _⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app_abrupt e0 abr_halt, relS_halt (k := k)⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app e0 (sblk_single (.ifHalt hc)), relS_halt (k := k)⟩
  | @ifZBrkYes c st st1 e he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    obtain ⟨σ', st', e0, hc, hf⟩ := cond_ok hy e p.n σ st _ he ha 0 rfl
    refine ⟨.brk σ' st1, ?_, by simp [RelS, agree_frame ha hf]⟩
    simp only [printS]
    exact sblk_app e0 (sblk_single (.brkUnlessYes (by simpa using hc)))
  | @ifZBrkNo c st st1 e v he hv =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    obtain ⟨σ', st', e0, hc, hf⟩ := cond_ok hy e p.n σ st _ he ha v rfl
    refine ⟨_, ?_, relS_n (agree_frame ha hf)⟩
    simp only [printS]
    exact sblk_app e0 (sblk_single (.brkUnlessNo (by simpa [hv] using hc)))
  | @ifZBrkHalt c st st1 e hh he =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    rcases cond_ok hy e p.n σ st _ he ha with ⟨k, e0⟩ | ⟨σ', st', k, e0, hc, _⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app_abrupt e0 abr_halt, relS_halt (k := k)⟩
    · exact ⟨_, by simp only [printS]; exact sblk_app e0 (sblk_single (.brkUnlessHalt hc)), relS_halt (k := k)⟩
  | @ifEqYes c st v t e o hsw ht iht =>
    refine ⟨(fun hok => by cases hok), g2_nb (by intros; simp), ?_, g4_nv (by intros; simp)⟩
    intro hch p σ k hk ha hsk
    cases hch with
    | ifEq hokt _ =>
      obtain ⟨os, et, rt⟩ := iht.1 hokt (clr p) σ ha
      refine ⟨os, ?_, rt⟩
      simp only [printS, hk, Option.getD_some]
      exact sblk_single (.ifEqYes (by rw [hsk, hsw]) et)
    | last hok => cases hok
  | @ifEqNo c st v t e o hsw he ihe =>
    refine ⟨(fun hok => by cases hok), g2_nb (by intros; simp), ?_, g4_nv (by intros; simp)⟩
    intro hch p σ k hk ha hsk
    cases hch with
    | ifEq _ hche =>
      obtain ⟨os, ee, re⟩ := ihe.2.2.1 hche ⟨(printS C t (clr p)).2.n, p.sw, none⟩ σ k hk ha hsk
      refine ⟨os, ?_, re⟩
      rw [hk] at ee
      simp only [printS, hk, Option.getD_some]
      exact sblk_single (.ifEqNo (by rw [hsk]; exact hsw) ee)
    | last hok => cases hok
  | @loopNext c st c1 st1 b o hb hl ihb ihl =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | loop hokb =>
      obtain ⟨os1, e1, r1⟩ := ihb.1 hokb (clr p) σ ha
      obtain ⟨σ1, rfl, ha1⟩ := relS_normal r1
      obtain ⟨os, el, rl⟩ := ihl.1 (.loop hokb) p σ1 ha1
      refine ⟨os, ?_, rl⟩
      simp only [printS] at el ⊢
      exact sblk_single (.loopNext e1 (sblk_single_inv el))
  | @loopCont c st c1 st1 b o hb hl ihb ihl =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | loop hokb =>
      obtain ⟨os1, e1, r1⟩ := ihb.1 hokb (clr p) σ ha
      obtain ⟨σ1, rfl, ha1⟩ := relS_cont_inv r1
      obtain ⟨os, el, rl⟩ := ihl.1 (.loop hokb) p σ1 ha1
      refine ⟨os, ?_, rl⟩
      simp only [printS] at el ⊢
      exact sblk_single (.loopCont e1 (sblk_single_inv el))
  | @loopBrk c st c1 st1 b hb ihb =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | loop hokb =>
      obtain ⟨os1, e1, r1⟩ := ihb.1 hokb (clr p) σ ha
      obtain ⟨σ1, rfl, ha1⟩ := relS_brk_inv r1
      refine ⟨_, ?_, relS_n ha1⟩
      simp only [printS]
      exact sblk_single (.loopBrk e1)
  | @loopExit c st b o hb hx ihb =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro hok p σ ha
    cases hok with
    | loop hokb =>
      obtain ⟨os1, e1, r1⟩ := ihb.1 hokb (clr p) σ ha
      refine ⟨os1, ?_, r1⟩
      simp only [printS]
      exact sblk_single (.loopExit e1 (relS_exit r1 hx))
  | @vloopNext c st c1 st1 b o hb hl ihb ihl =>
    refine ⟨(fun hok => by cases hok), g2_nb (by intros; simp),
      (fun hch => by cases hch with | last hok => cases hok), ?_⟩
    intro b' hbe hokb p σ ha
    cases hbe
    obtain ⟨os1, e1, r1⟩ := ihb.1 hokb ⟨p.n + 1, none, none⟩ σ ha
    obtain ⟨σ1, rfl, ha1⟩ := relS_normal r1
    obtain ⟨os, el, rl, hpost⟩ := ihl.2.2.2 b rfl hokb p σ1 ha1
    refine ⟨os, ?_, rl, hpost⟩
    simp only [printS] at el ⊢
    exact sblk_single (.vloopNext e1 (sblk_single_inv el))
  | @vloopVal c st c1 st1 b v hb ihb =>
    refine ⟨(fun hok => by cases hok), g2_nb (by intros; simp),
      (fun hch => by cases hch with | last hok => cases hok), ?_⟩
    intro b' hbe hokb p σ ha
    cases hbe
    obtain ⟨os1, e1, r1⟩ := ihb.1 hokb ⟨p.n + 1, none, none⟩ σ ha
    obtain ⟨σ1, rfl, ha1⟩ := relS_brkv_inv r1
    refine ⟨_, ?_, relS_n (agree_stop ha1 (p.n + 1) _), ?_⟩
    · simp only [printS]
      exact sblk_single (.vloopVal e1)
    · intro c' st' σ' st'' ho hos
      cases ho; cases hos
      simp [upd]
  | @vloopExit c st b o hb hx ihb =>
    refine ⟨(fun hok => by cases hok), g2_nb (by intros; simp),
      (fun hch => by cases hch with | last hok => cases hok), ?_⟩
    intro b' hbe hokb p σ ha
    cases hbe
    obtain ⟨os1, e1, r1⟩ := ihb.1 hokb ⟨p.n + 1, none, none⟩ σ ha
    refine ⟨os1, ?_, r1, ?_⟩
    · simp only [printS]
      exact sblk_single (.vloopExit e1 (relS_exit r1 hx))
    · intro c' st' σ' st'' ho _
      subst ho; simp [OutC.exit] at hx
  | stopYes =>
    exact ⟨(fun hok => by cases hok), g2_nb (by intros; simp),
      (fun hch => by cases hch with | last hok => cases hok), g4_nv (by intros; simp)⟩
  | stopNo =>
    exact ⟨(fun hok => by cases hok), g2_nb (by intros; simp),
      (fun hch => by cases hch with | last hok => cases hok), g4_nv (by intros; simp)⟩
  | brk =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    exact ⟨_, by simp only [printS]; exact sblk_single .brk, by simp [RelS, ha]⟩
  | cont =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    exact ⟨_, by simp only [printS]; exact sblk_single .cont, by simp [RelS, ha]⟩
  | brkv =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    exact ⟨_, by simp only [printS]; exact sblk_single .brkv, by simp [RelS, ha]⟩
  | ret =>
    apply goal_of_g1 (by intros; simp) (by intros; simp) (by intros; simp)
    intro _ p σ ha
    exact ⟨_, by simp only [printS]; exact sblk_single .ret, by simp [RelS, ha]⟩

end Hyperdrive.Surface
