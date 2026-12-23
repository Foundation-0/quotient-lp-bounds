/-
Two exact rational instances, checked by the kernel.

`dipEdges`: six classes with a two-step dip of `-1/4` each. The quotient merges two
dip states into one class, so it has a negative loop and no ordinary potential. The
program with `L = 2` has a solution, and its bound `-1/2` is attained.

`badTriangle`: a 3-cycle with weights `-1, -1, 1`, where `L = 2` has no solution.
-/
import ExcursionDeficit.Composition

namespace ExcursionDeficit

/-- Classes: start, approach, dip, recovery, bridge, goal. -/
inductive Cls where
  | C | A | D | R | B | G
  deriving DecidableEq

open Cls

def dipEdges : List (Edge Cls Rat) :=
  [⟨C, 0, A⟩, ⟨A, -1/4, D⟩, ⟨D, -1/4, D⟩, ⟨D, 1, R⟩, ⟨D, 0, G⟩,
   ⟨R, 0, B⟩, ⟨R, 4, A⟩, ⟨B, 0, A⟩, ⟨B, 0, G⟩]

/-- Solution of the `L = 2` program, equal to zero on the goal class. -/
def dipPotential : Cls × Nat → Rat
  | (G, _) => 0
  | (D, 0) => 1/2
  | (D, 1) => 1/4
  | (D, _) => 0
  | (A, 0) => 1/2
  | (A, 1) => 1/4
  | (A, _) => 0
  | (_, _) => 1/2

theorem dipPotential_ok : IsExcursionPotential 2 (· ∈ dipEdges) dipPotential := by
  have h : ∀ f ∈ liftList 2 dipEdges, dipPotential f.dst ≤ dipPotential f.src + f.wt := by
    decide +kernel
  exact fun f hf => h f (mem_liftList.mpr hf)

/-- The merged quotient has no ordinary potential. -/
theorem dip_no_potential : ¬ ∃ φ : Cls → Rat, IsPotential (· ∈ dipEdges) φ := by
  rintro ⟨φ, h⟩
  have h1 := no_negCycle_of_potential h (x := D) (c := [⟨D, -1/4, D⟩])
    ⟨by simp [dipEdges], rfl, rfl⟩
  exact absurd h1 (by decide +kernel)

/-- Every walk from any class to the goal with at most two negative edges in a row
has weight at least `-1/2`, whatever its length. -/
theorem dip_bound {a : Cls} {es : List (Edge Cls Rat)} (h : IsWalk (· ∈ dipEdges) a es G)
    (hb : ExcursionBounded 2 es) : -1/2 ≤ weight es := by
  obtain ⟨j, _, h1⟩ := excursion_walk_bound dipPotential_ok h hb
  have h2 : dipPotential (G, j) = 0 := rfl
  have h3 : dipPotential (a, 0) ≤ 1/2 := by cases a <;> decide +kernel
  grind

/-- The path approach, dip, dip, goal. -/
def dipWitness : List (Edge Cls Rat) := [⟨A, -1/4, D⟩, ⟨D, -1/4, D⟩, ⟨D, 0, G⟩]

/-- The bound `-1/2` is attained by a path that horizon `2` covers and `1` does not. -/
theorem dip_attained :
    IsWalk (· ∈ dipEdges) A dipWitness G ∧ weight dipWitness = -1/2 ∧
      ExcursionBounded 2 dipWitness ∧ ¬ ExcursionBounded 1 dipWitness := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · simp [dipWitness, IsWalk, dipEdges]
  · rw [excursionBounded_iff]
    refine ⟨0, by omega, ?_⟩
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    show bump _ _ = 0
    decide +kernel
  · intro h
    have := h [] [⟨A, -1/4, D⟩, ⟨D, -1/4, D⟩] [⟨D, 0, G⟩] rfl (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide +kernel)
    simp at this

/-- A triangle whose two losses exceed its gain. -/
def badTriangle : List (Edge (Fin 3) Rat) := [⟨0, -1, 1⟩, ⟨1, -1, 2⟩, ⟨2, 1, 0⟩]

/-- It is its own refuting cycle at `L = 2`, so the program has no solution. -/
theorem badTriangle_refutes : RefutingCycle 2 (· ∈ badTriangle) 0 badTriangle := by
  have hw : IsWalk (· ∈ badTriangle) 0 badTriangle 0 := by
    simp [badTriangle, IsWalk]
  have hr : RunOK 2 0 badTriangle 0 := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    show bump _ _ = 0
    decide +kernel
  obtain ⟨fs, h1, h2⟩ := lift_of_walk (Nat.zero_le 2) hw hr
  have hne : fs ≠ [] := by intro h0; simp [h0, badTriangle] at h2
  have := refutingCycle_of_lift h1 hne (by rw [← weight_map_proj, h2]; decide +kernel)
  rwa [h2] at this

theorem badTriangle_infeasible :
    ¬ ∃ φ : Fin 3 × Nat → Rat, IsExcursionPotential 2 (· ∈ badTriangle) φ := by
  rintro ⟨φ, h⟩
  exact not_refutingCycle_of_potential h _ _ badTriangle_refutes

/-- No uniform rational bound exists for the triangle. -/
theorem badTriangle_unbounded (β : Rat) :
    ∃ es, IsWalk (· ∈ badTriangle) 0 es 0 ∧ ExcursionBounded 2 es ∧ weight es < β :=
  refutingCycle_defeats_bound negArchimedean_rat badTriangle_refutes β

end ExcursionDeficit
