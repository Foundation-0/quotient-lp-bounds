/-
The composition theorem for a concrete transition system seen through a finite
quotient, and the zero-excursion theorem it generalizes.
-/
import ExcursionDeficit.UniformBound

namespace ExcursionDeficit

/-- Valid finite action sequence of a deterministic partial transition system.
Same definition as `Mcproof.TransitionBounds.ValidPath`. -/
inductive ValidPath {S A : Type} (step : S → A → Option S) : S → List A → S → Prop where
  | nil (s : S) : ValidPath step s [] s
  | cons {s s' g : S} {a : A} {as : List A} :
      step s a = some s' → ValidPath step s' as g → ValidPath step s (a :: as) g

section
variable {S A V K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- Quotient edges used along an action sequence. -/
def labels (step : S → A → Option S) (lab : S → A → Edge V K) : S → List A → List (Edge V K)
  | _, [] => []
  | s, a :: as =>
    match step s a with
    | none => []
    | some s' => lab s a :: labels step lab s' as

/-- Total cost along an action sequence. -/
def pathCost (step : S → A → Option S) (cost : S → A → K) : S → List A → K
  | _, [] => 0
  | s, a :: as =>
    match step s a with
    | none => 0
    | some s' => cost s a + pathCost step cost s' as

/-- Each concrete step sits over a quotient edge whose weight is at most the
step's slack `cost - (H s - H s')`. -/
def ProjectsTo (step : S → A → Option S) (cost : S → A → K) (H : S → K) (κ : S → V)
    (E : Edge V K → Prop) (lab : S → A → Edge V K) : Prop :=
  ∀ s a s', step s a = some s' →
    E (lab s a) ∧ (lab s a).src = κ s ∧ (lab s a).dst = κ s' ∧
      (lab s a).wt ≤ cost s a - (H s - H s')

omit [DecidableLT K] in
theorem walk_of_path {step : S → A → Option S} {cost : S → A → K} {H : S → K} {κ : S → V}
    {E : Edge V K → Prop} {lab : S → A → Edge V K} (hP : ProjectsTo step cost H κ E lab)
    {s g : S} {as : List A} (h : ValidPath step s as g) :
    IsWalk E (κ s) (labels step lab s as) (κ g) ∧
      weight (labels step lab s as) ≤ pathCost step cost s as - (H s - H g) := by
  induction h with
  | nil s => exact ⟨rfl, by simp only [labels, weight, pathCost]; grind⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hP _ _ _ hs
    simp only [labels, hs, pathCost, weight]
    refine ⟨⟨h1, h2, by rw [h3]; exact ih.1⟩, ?_⟩
    have := ih.2
    grind

/-- **Excursion deficit composition.** Let `H` be any candidate bound on the states,
allowed to break one-step consistency, and let `φ` solve the `L`-step program on the
quotient with `φ ≥ 0` on goal classes. Then the corrected bound `H s - φ (κ s, i)`

1. is at most `H` on goal states,
2. is one-step consistent on states paired with the excursion counter, and
3. is at most the cost of every path to a goal whose quotient image never takes more
   than `L` negative edges in a row.

The number of states `S` and the path length do not enter. -/
theorem excursion_deficit_composition
    (step : S → A → Option S) (cost : S → A → K) (isGoal : S → Prop) (H : S → K)
    (κ : S → V) (E : Edge V K → Prop) (lab : S → A → Edge V K) (L : Nat) (φ : V × Nat → K)
    (hproj : ProjectsTo step cost H κ E lab)
    (hφ : IsExcursionPotential L E φ)
    (hgoal : ∀ g, isGoal g → H g ≤ 0 ∧ ∀ i, i ≤ L → 0 ≤ φ (κ g, i)) :
    (∀ g i, isGoal g → i ≤ L → H g - φ (κ g, i) ≤ H g) ∧
    (∀ s a s' i, step s a = some s' → i ≤ L → bump i (lab s a).wt ≤ L →
      H s - φ (κ s, i) ≤ H s' - φ (κ s', bump i (lab s a).wt) + cost s a) ∧
    (∀ s as g, ValidPath step s as g → isGoal g → ExcursionBounded L (labels step lab s as) →
      H s - φ (κ s, 0) ≤ pathCost step cost s as) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g i hg hi
    have := (hgoal g hg).2 i hi
    grind
  · intro s a s' i hs hi hb
    obtain ⟨h1, h2, h3, h4⟩ := hproj s a s' hs
    have := hφ ⟨(κ s, i), (lab s a).wt, (κ s', bump i (lab s a).wt)⟩
      ⟨by simp only [proj, ← h2, ← h3]; exact h1, hi, hb, rfl⟩
    simp only at this
    grind
  · intro s as g h hg hb
    obtain ⟨h1, h2⟩ := walk_of_path hproj h
    obtain ⟨j, hj, h3⟩ := excursion_walk_bound hφ h1 hb
    obtain ⟨h4, h5⟩ := hgoal g hg
    have := h5 j hj
    grind

end

/-! ### The zero-excursion theorem as the case `L = 0` -/

/-- Pullback of a quotient heuristic (as in `Mcproof.TransitionBounds`). -/
def quotientHeuristic {S Q : Type} (pi : S → Q) (hQ : Q → Nat) (s : S) : Nat :=
  hQ (pi s)

/-- Remaining target deficit `max(0, K - mVal)` in `Nat` (as in `Mcproof.TransitionBounds`). -/
def deficitNat (K mVal : Nat) : Nat :=
  K - mVal

/-- Quotient value plus deficit (as in `Mcproof.TransitionBounds`). -/
def composedDeficitHeuristic {S Q : Type} (pi : S → Q) (hQ : Q → Nat) (K : Nat) (m : S → Nat)
    (s : S) : Nat :=
  quotientHeuristic pi hQ s + deficitNat K (m s)

theorem pathCost_one {S A : Type} {step : S → A → Option S} {s g : S} {as : List A}
    (h : ValidPath step s as g) :
    pathCost step (fun _ _ => (1 : Int)) s as = (as.length : Int) := by
  induction h with
  | nil s => rfl
  | cons hs _ ih => simp only [pathCost, hs, ih, List.length_cons]; omega

/-- The published zero-self-loop theorem, statement unchanged, obtained from
`excursion_deficit_composition` with `L = 0`, `φ = 0` and the quotient map `pi`. -/
theorem zeroSelfLoop_deficit_composition
    {S A Q : Type} (step : S → A → Option S) (isGoal : S → Prop) (isExt : A → Bool)
    (pi : S → Q) (hQ : Q → Nat) (K : Nat) (m : S → Nat)
    (hext_loop : ∀ s a s', step s a = some s' → isExt a = true → pi s' = pi s ∧ m s' ≤ m s + 1)
    (hint_step : ∀ s a s', step s a = some s' → isExt a = false → hQ (pi s) ≤ hQ (pi s') + 1 ∧ m s' ≤ m s)
    (hgoal : ∀ g, isGoal g → hQ (pi g) = 0 ∧ K ≤ m g) :
    (∀ g, isGoal g → composedDeficitHeuristic pi hQ K m g = 0) ∧
    (∀ s a s', step s a = some s' →
      composedDeficitHeuristic pi hQ K m s ≤ composedDeficitHeuristic pi hQ K m s' + 1) ∧
    (∀ s acts g, ValidPath step s acts g → isGoal g →
      composedDeficitHeuristic pi hQ K m s ≤ acts.length) := by
  have hgoal0 : ∀ g, isGoal g → composedDeficitHeuristic pi hQ K m g = 0 := by
    intro g hg
    have := hgoal g hg
    simp only [composedDeficitHeuristic, quotientHeuristic, deficitNat]
    omega
  let E : Edge Q Int → Prop := fun e => ¬ e.wt < 0
  let lab : S → A → Edge Q Int := fun s a =>
    match step s a with
    | none => ⟨pi s, 0, pi s⟩
    | some s' => ⟨pi s, 0, pi s'⟩
  have hw : ∀ s a, (lab s a).wt = 0 := by
    intro s a
    show (match step s a with | none => _ | some s' => _ : Edge Q Int).wt = 0
    cases step s a <;> rfl
  have hproj : ProjectsTo step (fun _ _ => (1 : Int))
      (fun s => (composedDeficitHeuristic pi hQ K m s : Int)) pi E lab := by
    intro s a s' hs
    have hl : lab s a = ⟨pi s, 0, pi s'⟩ := by
      show (match step s a with | none => _ | some s' => _ : Edge Q Int) = _
      rw [hs]
    rw [hl]
    refine ⟨by show ¬ ((0 : Int) < 0); omega, rfl, rfl, ?_⟩
    simp only [composedDeficitHeuristic, quotientHeuristic, deficitNat]
    cases he : isExt a with
    | true =>
      obtain ⟨h1, h2⟩ := hext_loop s a s' hs he
      rw [h1]; omega
    | false =>
      obtain ⟨h1, h2⟩ := hint_step s a s' hs he
      omega
  obtain ⟨_, h2, h3⟩ := excursion_deficit_composition step (fun _ _ => (1 : Int)) isGoal
    (fun s => (composedDeficitHeuristic pi hQ K m s : Int)) pi E lab 0 (fun _ => 0) hproj
    (zero_horizon_feasible E)
    (fun g hg => ⟨by rw [hgoal0 g hg]; decide, fun _ _ => Int.le_refl _⟩)
  refine ⟨hgoal0, ?_, ?_⟩
  · intro s a s' hs
    have := h2 s a s' 0 hs (Nat.le_refl 0) (by rw [hw]; decide)
    omega
  · intro s acts g hp hg
    have hb : ExcursionBounded 0 (labels step lab s acts) := by
      rw [excursionBounded_zero_iff]
      exact fun e he => isWalk_mem (walk_of_path hproj hp).1 e he
    have := h3 s acts g hp hg hb
    rw [pathCost_one hp] at this
    omega

end ExcursionDeficit
