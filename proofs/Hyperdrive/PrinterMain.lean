import Hyperdrive.PrinterCorrect

/-!
# `print_ok`: printed statements simulate Cairo-Core
-/

namespace Hyperdrive.Surface

variable {St H : Type}

/-- The incoming flags hold: `sw<k>` / `stop<k>` carry `.sw` / `.stop`. -/
def Inv (a b : Bool) (p : PS) (c : CVar → Word) (σ : Ident → Word) : Prop :=
  Agree c σ ∧ (a = true → ∃ k, p.sw = some k ∧ σ (.sw k) = c .sw) ∧
    (b = true → ∃ k, p.stop = some k ∧ σ (.stop k) = c .stop)

def PostStop (k : Nat) (o : OutC St H) (os : OutS St H) : Prop :=
  ∀ c' st' σ' st'', o = .normal c' st' → os = .normal σ' st'' → σ' (.stop k) = c' .stop

def G1 (C : Cfg) (SO : SOracle St H) (c : CVar → Word) (st : St) (s : CStmt) (o : OutC St H) : Prop :=
  Ok s → ∀ p σ, Agree c σ → ∃ os, ExecS SO σ st (.block (printS C s p).1) os ∧ RelS o os

def G2 (C : Cfg) (SO : SOracle St H) (c : CVar → Word) (st : St) (s : CStmt) (o : OutC St H) : Prop :=
  ∀ ss, s = .block ss → ∀ a b p σ, OkL a b ss → Inv a b p c σ →
    ∃ os, ExecS SO σ st (.block (printL C ss p).1) os ∧ RelS o os

def G3 (C : Cfg) (SO : SOracle St H) (c : CVar → Word) (st : St) (s : CStmt) (o : OutC St H) : Prop :=
  Chain s → ∀ p σ k, p.sw = some k → Agree c σ → σ (.sw k) = c .sw →
    ∃ os, ExecS SO σ st (.block (printS C s p).1) os ∧ RelS o os

def G4 (C : Cfg) (SO : SOracle St H) (c : CVar → Word) (st : St) (s : CStmt) (o : OutC St H) : Prop :=
  ∀ b, s = .vloop b → Ok b → ∀ p σ, Agree c σ →
    ∃ os, ExecS SO σ st (.block (printS C s p).1) os ∧ RelS o os ∧ PostStop (p.n + 1) o os

def Goal (C : Cfg) (SO : SOracle St H) (c : CVar → Word) (st : St) (s : CStmt) (o : OutC St H) : Prop :=
  G1 C SO c st s o ∧ G2 C SO c st s o ∧ G3 C SO c st s o ∧ G4 C SO c st s o

/-! ## Flags after a statement -/

theorem ok_flags {C : Cfg} {s : CStmt} (h : Ok s) (p : PS) :
    (printS C s p).2.sw = none ∧ (printS C s p).2.stop = none := by
  cases h with
  | letv =>
    rename_i ys e
    cases e with
    | none => simp [printS, clr]
    | some e =>
      have : ¬ (ys.map CVar.user = [CVar.sw]) := by
        intro h; cases ys with
        | nil => simp at h
        | cons y ys => simp at h
      simp [printS, this]
  | assign =>
    simp only [printS]; split <;> simp
  | _ => simp [printS, clr]

theorem chain_flags {C : Cfg} {s : CStmt} (h : Chain s) (p : PS) :
    (printS C s p).2.sw = none ∧ (printS C s p).2.stop = none := by
  cases h with
  | ifEq => simp [printS, clr]
  | last h => exact ok_flags h p

theorem inv_clr {c : CVar → Word} {σ : Ident → Word} {p : PS} (h : Agree c σ) : Inv false false p c σ :=
  ⟨h, by simp, by simp⟩

/-! ## Derived goals -/

theorem g1_of_g2 {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {ss : List CStmt} {o : OutC St H}
    (h2 : G2 C SO c st (.block ss) o) : G1 C SO c st (.block ss) o := by
  intro hok p σ ha
  cases hok with
  | block hl =>
    obtain ⟨os, e, r⟩ := h2 ss rfl false false (clr p) σ hl (inv_clr ha)
    refine ⟨os, ?_, r⟩
    simp only [printS, wrap]
    split
    · exact sblk_single (.seq e)
    · exact sblk_single e

theorem g3_of_g1 {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H}
    (hs : ∀ v t e, s ≠ .ifEqSw v t e) (h1 : G1 C SO c st s o) : G3 C SO c st s o := by
  intro hch p σ k _ ha _
  cases hch with
  | ifEq => exact absurd rfl (hs _ _ _)
  | last hok => exact h1 hok p σ ha

theorem g2_nb {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H}
    (hs : ∀ ss, s ≠ .block ss) : G2 C SO c st s o := by
  intro ss h; exact absurd h (hs ss)

theorem g4_nv {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H}
    (hs : ∀ b, s ≠ .vloop b) : G4 C SO c st s o := by
  intro b h; exact absurd h (hs b)

/-- Goals for a statement that is neither a block, a chain head nor a
value loop, from its `G1`. -/
theorem goal_of_g1 {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {s : CStmt} {o : OutC St H}
    (hb : ∀ ss, s ≠ .block ss) (he : ∀ v t e, s ≠ .ifEqSw v t e) (hv : ∀ b, s ≠ .vloop b)
    (h1 : G1 C SO c st s o) : Goal C SO c st s o :=
  ⟨h1, g2_nb hb, g3_of_g1 he h1, g4_nv hv⟩

theorem goal_of_g2 {C : Cfg} {SO : SOracle St H} {c : CVar → Word} {st : St} {ss : List CStmt} {o : OutC St H}
    (h2 : G2 C SO c st (.block ss) o) : Goal C SO c st (.block ss) o :=
  ⟨g1_of_g2 h2, h2, g3_of_g1 (by intros; simp) (g1_of_g2 h2), g4_nv (by intros; simp)⟩

end Hyperdrive.Surface
