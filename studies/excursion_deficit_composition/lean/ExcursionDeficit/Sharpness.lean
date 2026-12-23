/-
The length bound `(L + 1) * |V|` for refuting cycles cannot be lowered to `|V|`:
one vertex with two loops already needs `L + 1` edges, for every `L ≥ 1`.
-/
import ExcursionDeficit.Dichotomy

namespace ExcursionDeficit

/-- The loop of weight `-1`. -/
def downLoop : Edge Unit Int := ⟨(), -1, ()⟩
/-- The loop of weight `L - 1`. -/
def upLoop (L : Nat) : Edge Unit Int := ⟨(), (L : Int) - 1, ()⟩
/-- One vertex, two loops. -/
def twoLoops (L : Nat) : List (Edge Unit Int) := [downLoop, upLoop L]

theorem runOK_down {L : Nat} : ∀ (n i : Nat), i + n ≤ L →
    RunOK L i (List.replicate n downLoop) (i + n) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    have hb : bump i downLoop.wt = i + 1 := by simp [bump, downLoop]
    refine ⟨by rw [hb]; omega, ?_⟩
    rw [hb]
    have := ih (i + 1) (by omega)
    rwa [show i + 1 + n = i + (n + 1) by omega] at this

theorem walk_down (L n : Nat) :
    IsWalk (· ∈ twoLoops L) () (List.replicate n downLoop) () := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨by simp [twoLoops], rfl, ih⟩

theorem weight_down (n : Nat) : weight (List.replicate n downLoop) = -(n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : downLoop.wt = -1 := rfl
    simp only [List.replicate_succ, weight, ih, hw]
    omega

theorem twoLoops_weight (L : Nat) (hL : 1 ≤ L) (c : List (Edge Unit Int))
    (h : ∀ e ∈ c, e ∈ twoLoops L) :
    -(c.length : Int) ≤ weight c ∧
      ((∃ e ∈ c, ¬ e.wt < 0) → (L : Int) - c.length ≤ weight c) := by
  induction c with
  | nil => exact ⟨by simp [weight], fun ⟨e, he, _⟩ => by cases he⟩
  | cons x c ih =>
    obtain ⟨h1, h2⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hx := h x (List.mem_cons_self ..)
    simp only [twoLoops, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [weight, List.length_cons]
    rcases hx with hx | hx
    · have hw : x.wt = -1 := by rw [hx]; rfl
      refine ⟨by omega, ?_⟩
      rintro ⟨e, he, hew⟩
      rcases List.mem_cons.mp he with he | he
      · rw [he, hw] at hew; omega
      · have := h2 ⟨e, he, hew⟩; omega
    · have hw : x.wt = (L : Int) - 1 := by rw [hx]; rfl
      exact ⟨by omega, fun _ => by omega⟩

/-- **The length bound is attained.** For every `L ≥ 1` the one-vertex graph with
loops `-1` and `L - 1` has a refuting cycle with `L + 1 = (L + 1) * 1` edges and none
shorter. A bound of `|V| = 1` edges is therefore false. -/
theorem refutingCycle_length_tight (L : Nat) (hL : 1 ≤ L) :
    (∃ c, RefutingCycle L (· ∈ twoLoops L) () c ∧ c.length = L + 1) ∧
      ∀ u c, RefutingCycle L (· ∈ twoLoops L) u c → L + 1 ≤ c.length := by
  constructor
  · have hb : bump L (upLoop L).wt = 0 := by
      have hw : ¬ (upLoop L).wt < 0 := by
        show ¬ ((L : Int) - 1 < 0)
        omega
      simp [bump, hw]
    have hr : RunOK L L (upLoop L :: List.replicate L downLoop) L := by
      refine ⟨by rw [hb]; omega, ?_⟩
      rw [hb]
      have := runOK_down (L := L) L 0 (by omega)
      rwa [Nat.zero_add] at this
    have hwk : IsWalk (· ∈ twoLoops L) () (upLoop L :: List.replicate L downLoop) () :=
      ⟨by simp [twoLoops], rfl, walk_down L L⟩
    obtain ⟨fs, h1, h2⟩ := lift_of_walk (Nat.le_refl L) hwk hr
    have hne : fs ≠ [] := by intro h0; simp [h0] at h2
    have hw : weight fs < 0 := by
      rw [← weight_map_proj, h2]
      have hu : (upLoop L).wt = (L : Int) - 1 := rfl
      simp only [weight, weight_down, hu]
      omega
    refine ⟨upLoop L :: List.replicate L downLoop, ?_, by simp⟩
    have := refutingCycle_of_lift h1 hne hw
    rwa [h2] at this
  · intro u c h
    have hx := exists_nonneg_of_bounded_reps h.2.1 h.2.2.2
    have h1 := (twoLoops_weight L hL c (isWalk_mem h.1)).2 hx
    have h2 := h.2.2.1
    omega

end ExcursionDeficit
