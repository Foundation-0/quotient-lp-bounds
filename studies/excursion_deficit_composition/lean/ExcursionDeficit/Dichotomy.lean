/-
The exact alternative for walks with bounded excursions: an `L`-excursion
potential, or a refuting cycle with at most `(L + 1) * |V|` edges.
-/
import ExcursionDeficit.Lift

namespace ExcursionDeficit

/-- `k` copies of `c`, one after the other. -/
def rep {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, c => c ++ rep k c

section
variable {V K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- The `L`-step linear program: one unknown per class and counter, one
inequality per lifted edge. -/
def IsExcursionPotential (L : Nat) (E : Edge V K → Prop) (φ : V × Nat → K) : Prop :=
  IsPotential (LiftRel L E) φ

/-- A closed walk of negative weight that can be repeated forever without ever
taking more than `L` negative edges in a row. -/
def RefutingCycle (L : Nat) (E : Edge V K → Prop) (u : V) (c : List (Edge V K)) : Prop :=
  IsWalk E u c u ∧ c ≠ [] ∧ weight c < 0 ∧ ∀ k, ExcursionBounded L (rep k c)

/-- Soundness. The bound depends on the end classes only, not on the walk length. -/
theorem excursion_walk_bound {L : Nat} {E : Edge V K → Prop} {φ : V × Nat → K}
    (hφ : IsExcursionPotential L E φ) {a b : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) (hb : ExcursionBounded L es) :
    ∃ j, j ≤ L ∧ φ (b, j) ≤ φ (a, 0) + weight es := by
  obtain ⟨j, hj, hr⟩ := excursionBounded_iff.mp hb
  obtain ⟨fs, h1, h2⟩ := lift_of_walk (Nat.zero_le L) h hr
  refine ⟨j, hj, ?_⟩
  have := potential_le_walk hφ h1
  rwa [← h2, weight_map_proj]

omit [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
theorem isWalk_rep {E : Edge V K → Prop} {u : V} {c : List (Edge V K)}
    (h : IsWalk E u c u) (k : Nat) : IsWalk E u (rep k c) u := by
  induction k with
  | zero => rfl
  | succ k ih => exact isWalk_append h ih

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- A negative closed walk in the lifted graph is a refuting cycle downstairs. -/
theorem refutingCycle_of_lift {L : Nat} {E : Edge V K → Prop} {x : V × Nat}
    {fs : List (Edge (V × Nat) K)} (h : IsWalk (LiftRel L E) x fs x) (hne : fs ≠ [])
    (hw : weight fs < 0) : RefutingCycle L E x.1 (fs.map proj) := by
  obtain ⟨h1, h2⟩ := walk_of_lift h
  have hi : x.2 ≤ L := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons f fs => rw [← h.2.1]; exact h.1.2.1
  refine ⟨h1, by simpa using hne, by rw [weight_map_proj]; exact hw, ?_⟩
  intro k
  have : RunOK L x.2 (rep k (fs.map proj)) x.2 := by
    induction k with
    | zero => rfl
    | succ k ih => exact runOK_append h2 ih
  exact bounded_of_runOK hi this

omit [LE K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem exists_nonneg_of_bounded_reps {L : Nat} {c : List (Edge V K)} (hne : c ≠ [])
    (hb : ∀ k, ExcursionBounded L (rep k c)) : ∃ e ∈ c, ¬ e.wt < 0 := by
  classical
  apply Classical.byContradiction
  intro hno
  have hall : ∀ e ∈ c, e.wt < 0 := fun e he =>
    Classical.byContradiction fun h => hno ⟨e, he, h⟩
  have hallk : ∀ k, ∀ e ∈ rep k c, e.wt < 0 := by
    intro k
    induction k with
    | zero => intro e he; cases he
    | succ k ih =>
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hall e he
      · exact ih e he
  have hlen : ∀ k, k ≤ (rep k c).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have : 0 < c.length := List.length_pos_iff.mpr hne
      simp only [rep, List.length_append]; omega
  have := hb (L + 1) [] (rep (L + 1) c) [] (by simp) (hallk _)
  have := hlen (L + 1)
  omega

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- Every refuting cycle closes up in the lifted graph. -/
theorem lift_of_refutingCycle {L : Nat} {E : Edge V K → Prop} {u : V}
    {c : List (Edge V K)} (h : RefutingCycle L E u c) :
    ∃ i fs, i ≤ L ∧ IsWalk (LiftRel L E) (u, i) fs (u, i) ∧ fs.map proj = c := by
  obtain ⟨h1, h2, _, h4⟩ := h
  have hx := exists_nonneg_of_bounded_reps h2 h4
  obtain ⟨k, hk, hr⟩ := excursionBounded_iff.mp (h4 2)
  obtain ⟨j, r1, r2⟩ := runOK_split hr
  have r2' : RunOK L j c k := by simpa [rep] using r2
  have hjk : j = k := runOK_end_unique hx r1 r2'
  subst hjk
  obtain ⟨fs, g1, g2⟩ := lift_of_walk hk h1 r2'
  exact ⟨j, fs, hk, g1, g2⟩

/-- A potential and a refuting cycle cannot both exist. -/
theorem not_refutingCycle_of_potential {L : Nat} {E : Edge V K → Prop} {φ : V × Nat → K}
    (hφ : IsExcursionPotential L E φ) (u : V) (c : List (Edge V K)) :
    ¬ RefutingCycle L E u c := by
  intro h
  obtain ⟨i, fs, _, h1, h2⟩ := lift_of_refutingCycle h
  have h3 := no_negCycle_of_potential hφ h1
  have h4 := h.2.2.1
  rw [← h2, weight_map_proj] at h4
  grind

/-- **Excursion dichotomy.** On a finite graph either the `L`-step linear program
has a solution, or there is a refuting cycle with at most `(L + 1) * |V|` edges. -/
theorem excursion_dichotomy (L : Nat) {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) :
    (∃ φ : V × Nat → K, IsExcursionPotential L (· ∈ E) φ) ∨
      ∃ u c, RefutingCycle L (· ∈ E) u c ∧ c.length ≤ (L + 1) * vs.length := by
  rcases potential_or_negCycle (liftList_endsIn (L := L) hE) with ⟨φ, h⟩ | ⟨x, fs, h1, h2, h3, h4⟩
  · exact Or.inl ⟨φ, fun f hf => h f (mem_liftList.mpr hf)⟩
  · right
    have h1' : IsWalk (LiftRel L (· ∈ E)) x fs x :=
      isWalk_mono h1 fun f hf => mem_liftList.mp (isWalk_mem h1 f hf)
    refine ⟨x.1, fs.map proj, refutingCycle_of_lift h1' h2 h4, ?_⟩
    rw [List.length_map, ← length_liftVerts]
    exact h3

/-- The dichotomy as an equivalence: the program is infeasible exactly when a
short refuting cycle exists. -/
theorem infeasible_iff_short_refutingCycle (L : Nat) {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) :
    (¬ ∃ φ : V × Nat → K, IsExcursionPotential L (· ∈ E) φ) ↔
      ∃ u c, RefutingCycle L (· ∈ E) u c ∧ c.length ≤ (L + 1) * vs.length := by
  constructor
  · intro h
    rcases excursion_dichotomy L hE with h' | h'
    · exact absurd h' h
    · exact h'
  · rintro ⟨u, c, h, _⟩ ⟨φ, hφ⟩
    exact not_refutingCycle_of_potential hφ u c h

/-- **Attained bound (no gap).** If the program is feasible, the least weight of
an `L`-bounded walk with endpoints in `R` is reached by a walk with fewer than
`(L + 1) * |V|` edges. -/
theorem excursion_bound_attained (L : Nat) {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) {φ : V × Nat → K} (hφ : IsExcursionPotential L (· ∈ E) φ)
    (R : V → V → Prop)
    (hex : ∃ a es b, R a b ∧ IsWalk (· ∈ E) a es b ∧ ExcursionBounded L es) :
    ∃ a es b, R a b ∧ IsWalk (· ∈ E) a es b ∧ ExcursionBounded L es ∧
      es.length ≤ (L + 1) * vs.length - 1 ∧
      ∀ a' es' b', R a' b' → IsWalk (· ∈ E) a' es' b' → ExcursionBounded L es' →
        weight es ≤ weight es' := by
  have hφ' : IsPotential (· ∈ liftList L E) φ := fun f hf => hφ f (mem_liftList.mp hf)
  have up : ∀ {a es b}, IsWalk (· ∈ E) a es b → ExcursionBounded L es →
      ∃ j fs, IsWalk (· ∈ liftList L E) (a, 0) fs (b, j) ∧ fs.map proj = es := by
    intro a es b h hb
    obtain ⟨j, hj, hr⟩ := excursionBounded_iff.mp hb
    obtain ⟨fs, h1, h2⟩ := lift_of_walk (Nat.zero_le L) h hr
    exact ⟨j, fs, isWalk_mono h1 fun f hf => mem_liftList.mpr (isWalk_mem h1 f hf), h2⟩
  obtain ⟨a0, es0, b0, hR0, h0, hb0⟩ := hex
  obtain ⟨j0, fs0, g0, _⟩ := up h0 hb0
  obtain ⟨x, fs, y, ⟨hR, hx⟩, h1, h2, h3⟩ :=
    exists_least_walk (liftList_endsIn (L := L) hE)
      (fun x c hc _ _ => no_negCycle_of_potential hφ' hc)
      (fun x y => R x.1 y.1 ∧ x.2 = 0) ⟨_, fs0, _, ⟨hR0, rfl⟩, g0⟩
  have h1' : IsWalk (LiftRel L (· ∈ E)) x fs y :=
    isWalk_mono h1 fun f hf => mem_liftList.mp (isWalk_mem h1 f hf)
  obtain ⟨w1, w2⟩ := walk_of_lift h1'
  refine ⟨x.1, fs.map proj, y.1, hR, w1, bounded_of_runOK (by omega) w2, ?_, ?_⟩
  · rw [List.length_map, ← length_liftVerts]; exact h2
  · intro a' es' b' hR' h' hb'
    obtain ⟨j', fs', g1, g2⟩ := up h' hb'
    have := h3 _ fs' _ ⟨hR', rfl⟩ g1
    rw [weight_map_proj, ← g2, weight_map_proj]
    exact this

/-! ### How the horizon `L` and the unrestricted graph relate -/

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- A solution for a longer horizon solves every shorter horizon. -/
theorem excursionPotential_antitone {L L' : Nat} (hL : L ≤ L') {E : Edge V K → Prop}
    {φ : V × Nat → K} (h : IsExcursionPotential L' E φ) : IsExcursionPotential L E φ := by
  intro f hf
  exact h f ⟨hf.1, Nat.le_trans hf.2.1 hL, Nat.le_trans hf.2.2.1 hL, hf.2.2.2⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- An ordinary potential solves every horizon. -/
theorem excursionPotential_of_potential (L : Nat) {E : Edge V K → Prop} {φ : V → K}
    (h : IsPotential E φ) : IsExcursionPotential L E fun x => φ x.1 :=
  fun f hf => h (proj f) hf.1

/-- At `L = 0` the zero function always solves the program: negative edges have no
lifted copy. What can fail at `L = 0` is coverage, not feasibility. -/
theorem zero_horizon_feasible (E : Edge V K → Prop) :
    IsExcursionPotential 0 E fun _ => (0 : K) := by
  intro f hf
  have h1 := hf.2.2.1
  rw [hf.2.2.2] at h1
  have : ¬ f.wt < 0 := by
    intro hw
    simp [bump, hw] at h1
  show (0 : K) ≤ 0 + f.wt
  grind

omit [LE K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
/-- `L = 0` coverage means no negative edge is ever taken. -/
theorem excursionBounded_zero_iff {es : List (Edge V K)} :
    ExcursionBounded 0 es ↔ ∀ e ∈ es, ¬ e.wt < 0 := by
  constructor
  · intro h e he hw
    obtain ⟨p, s, hs⟩ := List.append_of_mem he
    have := h p [e] s (by simp [hs]) (by intro x hx; simp at hx; rw [hx]; exact hw)
    simp at this
  · intro h p r s hs hr
    cases r with
    | nil => simp
    | cons e r =>
      exact absurd (hr e (List.mem_cons_self ..)) (h e (by simp [hs]))

omit [DecidableLT K] in
theorem weight_neg_of_all_neg {c : List (Edge V K)} (hne : c ≠ [])
    (h : ∀ e ∈ c, e.wt < 0) : weight c < 0 := by
  induction c with
  | nil => exact absurd rfl hne
  | cons e c ih =>
    have h1 := h e (List.mem_cons_self ..)
    by_cases hc : c = []
    · subst hc; simp only [weight]; grind
    · have := ih hc fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [weight]; grind

omit [DecidableLT K] in
/-- **Long excursions close a cycle.** If a walk breaks the excursion bound `L`
and `|V| ≤ L + 1`, the graph has a closed walk made of negative edges only, with at
most `|V|` edges. This is where the bound `|V|` is valid. -/
theorem long_excursion_closes_cycle {L : Nat} {E : Edge V K → Prop} {vs : List V}
    (hE : EndsIn E vs) (hL : vs.length ≤ L + 1) {a b : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) (hb : ¬ ExcursionBounded L es) :
    ∃ u c, IsWalk E u c u ∧ c ≠ [] ∧ c.length ≤ vs.length ∧
      (∀ e ∈ c, e.wt < 0) ∧ weight c < 0 := by
  simp only [ExcursionBounded, Classical.not_forall] at hb
  obtain ⟨p, r, s, he, hr, hlen⟩ := hb
  rw [he, List.append_assoc] at h
  obtain ⟨x, _, h2⟩ := isWalk_split h
  obtain ⟨y, h3, _⟩ := isWalk_split h2
  have hne : r ≠ [] := by intro h0; simp [h0] at hlen
  obtain ⟨p', c, s', u, g1, g2, g3, _, g5, _⟩ := short_closed_of_long hE h3 hne (by omega)
  have hall : ∀ e ∈ c, e.wt < 0 := fun e he => hr e (by rw [g1]; simp [he])
  exact ⟨u, c, g5, g2, g3, hall, weight_neg_of_all_neg g2 hall⟩

/-- If every walk of the graph obeys the bound, the lift adds nothing: the
`L`-step program is feasible exactly when an ordinary potential exists. -/
theorem potential_iff_of_covered (L : Nat) {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs)
    (hcov : ∀ a es b, IsWalk (· ∈ E) a es b → ExcursionBounded L es) :
    (∃ φ : V → K, IsPotential (· ∈ E) φ) ↔
      ∃ φ : V × Nat → K, IsExcursionPotential L (· ∈ E) φ := by
  constructor
  · rintro ⟨φ, h⟩; exact ⟨_, excursionPotential_of_potential L h⟩
  · rintro ⟨φ, h⟩
    rcases potential_or_negCycle hE with h' | ⟨u, c, h1, h2, _, h4⟩
    · exact h'
    · exact absurd ⟨h1, h2, h4, fun k => hcov _ _ _ (isWalk_rep h1 k)⟩
        (not_refutingCycle_of_potential h u c)

/-- Once `L + 1 ≥ |V|`, an ordinary potential exists exactly when the `L`-step
program is feasible and every walk obeys the bound. -/
theorem potential_iff_long_horizon {L : Nat} {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) (hL : vs.length ≤ L + 1) :
    (∃ φ : V → K, IsPotential (· ∈ E) φ) ↔
      (∃ φ : V × Nat → K, IsExcursionPotential L (· ∈ E) φ) ∧
        ∀ a es b, IsWalk (· ∈ E) a es b → ExcursionBounded L es := by
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨⟨_, excursionPotential_of_potential L h⟩, ?_⟩
    intro a es b hw
    apply Classical.byContradiction
    intro hb
    obtain ⟨u, c, h1, _, _, _, h5⟩ := long_excursion_closes_cycle hE hL hw hb
    have := no_negCycle_of_potential h h1
    grind
  · rintro ⟨h, hcov⟩
    exact (potential_iff_of_covered L hE hcov).mpr h

end
end ExcursionDeficit
