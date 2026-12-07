/-!
# Bounded iteration reaches a fixed point

The analyses before the lowering (halts.rs, memfwd.rs `summaries`,
scratch.rs) are loops that repeat a round until it changes nothing. Lean
runs a bounded number of rounds. `stable_after` is the argument that the
bound suffices: every round that is not yet stable raises a potential
(the number of facts collected so far) by at least one, the potential never
exceeds `bound`, and once a round is stable every later one is. So after
`bound` rounds the state is stable, and an early-exit loop with more fuel
than that exits at a stable state (`stops_before`).
-/

namespace Hyperdrive.PipelineProof.Fix

/-- `k` rounds of `G` from `x`. -/
def itr {α : Type} (G : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => G (itr G k x)

theorem itr_succ' {α : Type} (G : α → α) : ∀ (k : Nat) (x : α), itr G (k + 1) x = itr G k (G x)
  | 0, _ => rfl
  | k + 1, x => by
    show G (itr G (k + 1) x) = G (itr G k (G x))
    rw [itr_succ' G k x]

/-- Some round up to `bound` is stable. -/
theorem exists_stable {α : Type} (G : α → α) (Fix : α → Prop) (pot : α → Nat) (bound : Nat) (x0 : α)
    (hlt : ∀ x, ¬ Fix x → pot x < pot (G x)) (hb : ∀ k, pot (itr G k x0) ≤ bound) :
    ∃ k, k ≤ bound ∧ Fix (itr G k x0) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ k, k ≤ bound → ¬ Fix (itr G k x0) := fun k hk hf => hno ⟨k, hk, hf⟩
  have grow : ∀ k, k ≤ bound + 1 → k ≤ pot (itr G k x0) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hlt _ (hall k (by omega))
      show k + 1 ≤ pot (G (itr G k x0))
      omega
  have := grow (bound + 1) (Nat.le_refl _)
  have := hb (bound + 1)
  omega

/-- Stability persists. -/
theorem stable_from {α : Type} (G : α → α) (Fix : α → Prop) (x0 : α) (hfix : ∀ x, Fix x → Fix (G x))
    {k : Nat} (hk : Fix (itr G k x0)) : ∀ m, k ≤ m → Fix (itr G m x0) := by
  intro m hm
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact hk
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact hk
    · exact hfix _ (ih (by omega))

/-- **The bound suffices.** After `bound` or more rounds the state is stable. -/
theorem stable_after {α : Type} (G : α → α) (Fix : α → Prop) (pot : α → Nat) (bound : Nat) (x0 : α)
    (hlt : ∀ x, ¬ Fix x → pot x < pot (G x)) (hb : ∀ k, pot (itr G k x0) ≤ bound)
    (hfix : ∀ x, Fix x → Fix (G x)) : ∀ m, bound ≤ m → Fix (itr G m x0) := by
  intro m hm
  obtain ⟨k, hk, hf⟩ := exists_stable G Fix pot bound x0 hlt hb
  exact stable_from G Fix x0 hfix hf m (by omega)

/-- An early-exit loop: run a round; if it reports a change, go on; else
return its result. `step x = (G x, changed)`. -/
def loop {α : Type} (step : α → α × Bool) : Nat → α → α
  | 0, x => x
  | k + 1, x => if (step x).2 then loop step k (step x).1 else (step x).1

/-- **Early exit.** If round `k` is the first that reports no change and the
loop has more fuel than `k`, it returns the state after `k` rounds (an
unchanged round returns its input). -/
theorem loop_exit {α : Type} (step : α → α × Bool) (hsame : ∀ x, (step x).2 = false → (step x).1 = x) :
    ∀ (k : Nat) (x : α), (step (itr (fun y => (step y).1) k x)).2 = false →
      (∀ j, j < k → (step (itr (fun y => (step y).1) j x)).2 = true) →
      ∀ fuel, k < fuel → loop step fuel x = itr (fun y => (step y).1) k x
  | 0, x, hk, _, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [itr] at hk ⊢
    simp only [loop, hk]
    exact hsame x hk
  | k + 1, x, hk, hbefore, fuel, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : (step x).2 = true := hbefore 0 (by omega)
    simp only [loop, h0, ↓reduceIte]
    rw [itr_succ']
    apply loop_exit step hsame k (step x).1
    · rw [← itr_succ']; exact hk
    · intro j hj
      have := hbefore (j + 1) (by omega)
      rw [itr_succ'] at this
      exact this
    · omega

/-- **The bound suffices for an early-exit loop.** With a potential that a
changing round raises and that stays below `bound`, the loop with `bound + 1`
or more fuel returns a state at which a round reports no change, and the
same state for every such fuel. -/
theorem loop_stable {α : Type} (step : α → α × Bool) (pot : α → Nat) (bound : Nat) (x0 : α)
    (hsame : ∀ x, (step x).2 = false → (step x).1 = x)
    (hlt : ∀ x, (step x).2 = true → pot x < pot (step x).1)
    (hb : ∀ k, pot (itr (fun y => (step y).1) k x0) ≤ bound) :
    ∃ k, k ≤ bound ∧ (step (itr (fun y => (step y).1) k x0)).2 = false ∧
      ∀ fuel, bound < fuel → loop step fuel x0 = itr (fun y => (step y).1) k x0 := by
  -- the first stable round
  have hex := exists_stable (fun y => (step y).1) (fun y => (step y).2 = false) pot bound x0
    (fun x hx => hlt x (by simpa using hx)) hb
  have hmin : ∀ n, (∃ k, k ≤ n ∧ (step (itr (fun y => (step y).1) k x0)).2 = false) →
      ∃ k, k ≤ n ∧ (step (itr (fun y => (step y).1) k x0)).2 = false ∧
        ∀ j, j < k → (step (itr (fun y => (step y).1) j x0)).2 = true := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, h⟩
      have : k = 0 := by omega
      subst this
      exact ⟨0, Nat.le_refl _, h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      rintro ⟨k, hk, h⟩
      by_cases hn : ∃ k, k ≤ n ∧ (step (itr (fun y => (step y).1) k x0)).2 = false
      · obtain ⟨k', hk', h', hb'⟩ := ih hn
        exact ⟨k', by omega, h', hb'⟩
      · refine ⟨k, hk, h, fun j hj => ?_⟩
        cases hs : (step (itr (fun y => (step y).1) j x0)).2
        · exact absurd ⟨j, by omega, hs⟩ hn
        · rfl
  obtain ⟨k, hk, h, hbefore⟩ := hmin bound hex
  exact ⟨k, hk, h, fun fuel hf => loop_exit step hsame k x0 h hbefore fuel (by omega)⟩

/-- `loop_stable` with an invariant: the potential and the "no change
leaves the state alone" facts are needed only at states satisfying `Inv`,
which the rounds keep. -/
theorem loop_stable_inv {α : Type} (step : α → α × Bool) (Inv : α → Prop) (pot : α → Nat) (bound : Nat)
    (x0 : α) (h0 : Inv x0) (hinv : ∀ x, Inv x → Inv (step x).1)
    (hsame : ∀ x, Inv x → (step x).2 = false → (step x).1 = x)
    (hlt : ∀ x, Inv x → (step x).2 = true → pot x < pot (step x).1)
    (hb : ∀ x, Inv x → pot x ≤ bound) :
    ∃ k, k ≤ bound ∧ (step (itr (fun y => (step y).1) k x0)).2 = false ∧
      ∀ fuel, bound < fuel → loop step fuel x0 = itr (fun y => (step y).1) k x0 := by
  let β := { x : α // Inv x }
  let step' : β → β × Bool := fun x => (⟨(step x.1).1, hinv x.1 x.2⟩, (step x.1).2)
  have hitr : ∀ k (x : β), (itr (fun y => (step' y).1) k x).1 = itr (fun y => (step y).1) k x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; show (step (itr _ k x).1).1 = (step (itr _ k x.1)).1; rw [ih]
  have hloop : ∀ fuel (x : β), (loop step' fuel x).1 = loop step fuel x.1 := by
    intro fuel
    induction fuel with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      show (if (step' x).2 then loop step' k (step' x).1 else (step' x).1).1 =
        (if (step x.1).2 then loop step k (step x.1).1 else (step x.1).1)
      show (if (step x.1).2 then loop step' k (step' x).1 else (step' x).1).1 = _
      split
      · exact ih _
      · rfl
  obtain ⟨k, hk, hs, hl⟩ := loop_stable step' (fun x => pot x.1) bound ⟨x0, h0⟩
    (fun x h => Subtype.ext (hsame x.1 x.2 h)) (fun x h => hlt x.1 x.2 h) (fun k => hb _ (itr (fun y => (step' y).1) k ⟨x0, h0⟩).2)
  refine ⟨k, hk, ?_, fun fuel hf => ?_⟩
  · have := hitr k ⟨x0, h0⟩
    simp only at this
    rw [← this]; exact hs
  · rw [← hloop fuel ⟨x0, h0⟩, hl fuel hf, hitr]

/-! ## Counting -/

/-- `countP` grows with the predicate, strictly if some element gains it. -/
theorem countP_le {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := countP_le l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    (∃ x ∈ l, p x = false ∧ q x = true) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hpx, hqx⟩ => by
    have hle := countP_le l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    have ha := h a List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hpx, hqx]; omega
    · have ih := countP_lt l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx, hpx, hqx⟩
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- A sum over a list of a pointwise larger function is larger, strictly if
some term is. -/
def sumL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumL f l

theorem sumL_le {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → sumL f l ≤ sumL g l
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have := sumL_le l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    simp only [sumL]; omega

theorem sumL_lt {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) →
    (∃ x ∈ l, f x < g x) → sumL f l < sumL g l
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hlt⟩ => by
    have hle := sumL_le l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [sumL]; omega
    · have := sumL_lt l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx, hlt⟩
      simp only [sumL]; omega

theorem sumL_bound {α : Type} {f : α → Nat} {c : Nat} : ∀ (l : List α), (∀ x ∈ l, f x ≤ c) →
    sumL f l ≤ c * l.length
  | [], _ => by simp [sumL]
  | a :: l, h => by
    have := sumL_bound l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    simp only [sumL, List.length_cons, Nat.mul_succ]; omega

end Hyperdrive.PipelineProof.Fix
