import Hyperdrive.PrinterQ

/-!
# Printed functions and programs

A Yul function prints as
`fn f_<name>(ref ctx: Ctx, v_<param>: u256, ..) -> Result<(u256, ..), Halt> {
let v_<ret>: u256 = 0; .. body ..; Ok((v_<ret>, ..)) }` (without `Result`
when `Cfg.q` is false for it). `printFun_correct`: the printed function
returns what the Cairo-Core function returns, or halts the same way.
`program_printed_correct`: for a whole program, Yul executions are
simulated by the printed Cairo, at every call depth, composing
`program_correct` with `print_ok`.
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-- The printed function body: return variables set to 0, then the body. -/
def printFun (C : Cfg) (fd : FunDef) : List SStmt :=
  (fd.rets.map CVar.user).map (fun x => .zero (idOf x)) ++ (printL C (lowerL false fd.body) ⟨0, none, none⟩).1

/-- Parameters bound on entry. -/
def frameS (fd : FunDef) (vs : List Word) : Ident → Word := upd (fun _ => 0) (fd.params.map .v) vs

/-- Calling a printed function. -/
inductive CallS (C : Cfg) (SO : SOracle St H) (fd : FunDef) : List Word → St → SRes St H → Prop where
  | done {vs st σ st'} :
      ExecS SO (frameS fd vs) st (.block (printFun C fd)) (.normal σ st') →
      CallS C SO fd vs st (.ok st' (fd.rets.map (vproj σ)))
  | ret {vs st σ st'} :
      ExecS SO (frameS fd vs) st (.block (printFun C fd)) (.ret σ st') →
      CallS C SO fd vs st (.ok st' (fd.rets.map (vproj σ)))
  | err {vs st st' h} :
      ExecS SO (frameS fd vs) st (.block (printFun C fd)) (.halt st' h .err) → CallS C SO fd vs st (.err st' h)
  | panic {vs st st' h} :
      ExecS SO (frameS fd vs) st (.block (printFun C fd)) (.halt st' h .panic) → CallS C SO fd vs st (.panic st' h)

/-- Functions as Yul has them: distinct assignment targets; no parameter is
also a return variable. -/
def FunOk (fd : FunDef) : Prop := NodupL fd.body ∧ ∀ x ∈ fd.params, x ∉ fd.rets

theorem upd_not_mem {α : Type} [DecidableEq α] (g : α → Word) (z : α) :
    ∀ (xs : List α) (vs : List Word), z ∉ xs → upd g xs vs z = g z
  | [], _, _ => by simp [upd]
  | x :: xs, [], _ => rfl
  | x :: xs, v :: vs, h => by
    have h1 : z ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [upd, h1, ↓reduceIte]
    exact upd_not_mem g z xs vs (fun m => h (List.mem_cons_of_mem _ m))

theorem printFun_correct {C : Cfg} {O : Oracle St H} {SO : SOracle St H} (hy : Hyp C O SO)
    {fd : FunDef} (hf : FunOk fd) {vs : List Word} {st : St} {r : Res St H} (h : CallC O fd vs st r) :
    match r with
    | .val st' ws => CallS C SO fd vs st (.ok st' ws)
    | .halt st' hh => CallS C SO fd vs st (.err st' hh) ∨ CallS C SO fd vs st (.panic st' hh) := by
  obtain ⟨σ1, ez, hz⟩ := zeros_ok (SO := SO) fd.rets (frameS fd vs) st
  have ha : Agree (frameC fd vs) σ1 := by
    rw [agree_iff, proj_frame, hz]
    funext z
    have hv : vproj (frameS fd vs) = upd (fun _ => 0) fd.params vs := by
      unfold frameS; rw [vproj_upd_v]; rfl
    rw [hv]
    unfold frameY zeros
    have h0 : upd (fun _ => (0 : Word)) fd.rets (fd.rets.map fun _ => 0) = fun _ => 0 := by
      funext x; rw [upd_zeros]; split <;> rfl
    rw [h0]
    split
    · rename_i hm
      rw [upd_not_mem _ _ _ _ (fun hp => hf.2 z hp hm)]
    · rfl
  have hok := okl_of_all (lowerL_ok false fd.body hf.1) false false
  have run : ∀ {oc : OutC St H},
      ExecC O (frameC fd vs) st (.block (lowerL false fd.body)) oc →
      ∃ os, ExecS SO (frameS fd vs) st (.block (printFun C fd)) os ∧ RelS oc os := by
    intro oc ec
    obtain ⟨os, es, rs⟩ := (print_ok hy ec).2.1 _ rfl false false ⟨0, none, none⟩ σ1 hok (inv_clr ha)
    exact ⟨os, sblk_app ez es, rs⟩
  cases h with
  | @done c st' ec =>
    obtain ⟨os, es, rs⟩ := run ec
    obtain ⟨σ, rfl, hσ⟩ := relS_normal rs
    have : fd.rets.map (proj c) = fd.rets.map (vproj σ) := by rw [(agree_iff.mp hσ)]
    simp only
    rw [this]; exact .done es
  | @ret c st' ec =>
    obtain ⟨os, es, rs⟩ := run ec
    cases os with
    | ret σ st'' =>
      simp only [RelS] at rs; obtain ⟨hσ, rfl⟩ := rs
      have : fd.rets.map (proj c) = fd.rets.map (vproj σ) := by rw [(agree_iff.mp hσ)]
      simp only
      rw [this]; exact .ret es
    | _ => simp [RelS] at rs
  | @halt st' hh ec =>
    obtain ⟨os, es, rs⟩ := run ec
    cases os with
    | halt st'' h' k =>
      simp only [RelS] at rs; obtain ⟨rfl, rfl⟩ := rs
      cases k
      · exact Or.inl (.err es)
      · exact Or.inr (.panic es)
    | _ => simp [RelS] at rs

/-! ## Programs -/

/-- The printed program's semantics up to call depth `n`: runtime builtins
`SB` for names without a definition, printed functions otherwise. -/
def ProgS (C : Cfg) (SB : SOracle St H) (fs : Name → Option FunDef) : Nat → SOracle St H
  | 0 => fun f vs st r => fs f = none ∧ SB f vs st r
  | n + 1 => fun f vs st r =>
      (fs f = none ∧ SB f vs st r) ∨ ∃ fd, fs f = some fd ∧ CallS C (ProgS C SB fs n) fd vs st r

/-- What the printed program assumes of the runtime builtins `SB`, against
their Yul meaning `B`: values and halts agree; builtins printed without `?`
never return `Err` (they do not return `Result`); `lt`/`gt`/`eq`/`iszero`
are the EVM's. -/
structure BHyp (C : Cfg) (B : Oracle St H) (SB : SOracle St H) (fs : Name → Option FunDef) : Prop where
  val : ∀ f, fs f = none → ∀ vs st st' ws, B f vs st (.val st' ws) → SB f vs st (.ok st' ws)
  halt : ∀ f, fs f = none → ∀ vs st st' h, B f vs st (.halt st' h) → SB f vs st (.err st' h) ∨ SB f vs st (.panic st' h)
  noErr : ∀ f, fs f = none → C.q f = false → ∀ vs st st' h, ¬ SB f vs st (.err st' h)
  cmp : ∀ f, fs f = none → isCmp f = true → ∀ x y st r, B f [x, y] st r → r = .val st [boolWord (cmpOp f x y)]
  isz : fs "iszero" = none → ∀ x st r, B "iszero" [x] st r → r = .val st [boolWord (decide (x = 0))]

/-- The program as the printer sees it: `Cfg.user` names the defined
functions; every function is well formed; and a function printed without
`Result` calls nothing printed with `?` (the closure halts.rs computes). -/
structure ProgOk (C : Cfg) (fs : Name → Option FunDef) : Prop where
  user : ∀ f, C.user f = (fs f).isSome
  funs : ∀ f fd, fs f = some fd → FunOk fd
  closed : ∀ f fd, fs f = some fd → C.q f = false → qL C fd.body = false

theorem printFun_q {C : Cfg} {fd : FunDef} (h : qL C fd.body = false) : anyQL (printFun C fd) = false := by
  simp only [printFun, anyQL_append, zeros_q, Bool.false_or]
  exact printL_q C _ _ (lowerL_q C false fd.body h)

theorem prog_hyp {C : Cfg} {B : Oracle St H} {SB : SOracle St H} {fs : Name → Option FunDef}
    (hB : BHyp C B SB fs) (hP : ProgOk C fs) : ∀ n, Hyp C (ProgC B fs n) (ProgS C SB fs n)
  | 0 => {
      val := fun f vs st st' ws h => ⟨h.1, hB.val f h.1 _ _ _ _ h.2⟩
      halt := fun f vs st st' hh h => (hB.halt f h.1 _ _ _ _ h.2).imp (fun x => ⟨h.1, x⟩) (fun x => ⟨h.1, x⟩)
      noErr := fun f hq vs st st' hh h => hB.noErr f h.1 hq _ _ _ _ h.2
      cmp := fun f hu hc x y st r h => hB.cmp f (by simpa [hP.user] using hu) hc x y st r h.2
      isz := fun hu x st r h => hB.isz (by simpa [hP.user] using hu) x st r h.2 }
  | n + 1 => by
    have ih := prog_hyp hB hP n
    have none_of : ∀ f, C.user f = false → fs f = none := fun f hu => by simpa [hP.user] using hu
    exact {
      val := fun f vs st st' ws h => by
        rcases h with ⟨hn, hb⟩ | ⟨fd, hfd, hc⟩
        · exact Or.inl ⟨hn, hB.val f hn _ _ _ _ hb⟩
        · exact Or.inr ⟨fd, hfd, printFun_correct ih (hP.funs f fd hfd) hc⟩
      halt := fun f vs st st' hh h => by
        rcases h with ⟨hn, hb⟩ | ⟨fd, hfd, hc⟩
        · exact (hB.halt f hn _ _ _ _ hb).imp (fun x => Or.inl ⟨hn, x⟩) (fun x => Or.inl ⟨hn, x⟩)
        · exact (printFun_correct ih (hP.funs f fd hfd) hc).imp
            (fun x => Or.inr ⟨fd, hfd, x⟩) (fun x => Or.inr ⟨fd, hfd, x⟩)
      noErr := fun f hq vs st st' hh h => by
        rcases h with ⟨hn, hb⟩ | ⟨fd, hfd, hc⟩
        · exact hB.noErr f hn hq _ _ _ _ hb
        · cases hc with
          | err es =>
            exact exec_noErr es (by simp only [anyQ]; exact printFun_q (hP.closed f fd hfd hq)) _ _ rfl
      cmp := fun f hu hc x y st r h => by
        rcases h with ⟨_, hb⟩ | ⟨fd, hfd, _⟩
        · exact hB.cmp f (none_of f hu) hc x y st r hb
        · rw [none_of f hu] at hfd; cases hfd
      isz := fun hu x st r h => by
        rcases h with ⟨_, hb⟩ | ⟨fd, hfd, _⟩
        · exact hB.isz (none_of _ hu) x st r hb
        · rw [none_of _ hu] at hfd; cases hfd }

/-- **Yul to printed Cairo, whole programs.** For a program of user
functions `fs` over Yul builtins `B`, realised by runtime functions `SB`:
every execution of a Yul statement under the program's semantics (any call
depth) is matched by an execution of its printed Cairo under the printed
program's semantics, ending in the same world state with a corresponding
outcome, Yul variables held in their mangled names. -/
theorem program_printed_correct {C : Cfg} {B : Oracle St H} {SB : SOracle St H} {fs : Name → Option FunDef}
    (hB : BHyp C B SB fs) (hP : ProgOk C fs) {n : Nat} {y : Name → Word} {st : St} {s : Stmt} {o : OutY St H}
    (h : ExecY (ProgY B fs n) y st s o) (hs : NodupS s) (σ : Ident → Word) (hσ : vproj σ = y) (p : PS) :
    ∃ os, ExecS (ProgS C SB fs n) σ st (.block (printS C (lowerS false s) p).1) os ∧ RelY o os := by
  obtain ⟨oc, ec, rc⟩ := program_correct h (liftEnv y) rfl
  have ha : Agree (liftEnv y) σ := by intro x; simp [liftEnv, ← hσ, vproj]
  obtain ⟨os, es, rs⟩ := (print_ok (prog_hyp hB hP n) ec).1 (lower_ok false s hs) p σ ha
  exact ⟨os, es, relY_of rc rs⟩

end Hyperdrive.Surface
