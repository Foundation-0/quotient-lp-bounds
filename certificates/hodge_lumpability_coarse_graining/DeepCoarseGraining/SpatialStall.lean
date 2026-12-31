import DeepCoarseGraining.Contraction

/-!
# Spatial quotients first stall on the 18-state chain
-/

namespace DeepCoarseGraining
namespace Chain

/-- The forward-only quotient of the chain is stable after one pass. -/
theorem star_forward : star (S1 false) varG2 = S1 false varG2 :=
  star_eq 1 (by decide +kernel) (by decide +kernel)

/-- Spatial quotients alone stall at 18 states (two-sided) and 12 states (forward-only). -/
theorem varG2_S : star (S1 true) varG2 = varG2 ∧ (star (S1 false) varG2).size = 12 := by
  refine ⟨star_eq 0 (by decide +kernel) (by decide +kernel), ?_⟩
  rw [star_forward]; decide +kernel

/-- Spatial then temporal stalls at 12 states (two-sided) and 6 states (forward-only). -/
theorem varG2_TS : (Tdet (star (S1 true) varG2)).size = 12 ∧
    (Tdet (star (S1 false) varG2)).size = 6 ∧
    (star (S1 true) varG2).meanLen = 3/2 ∧ (star (S1 false) varG2).meanLen = 3/2 := by
  rw [varG2_S.1, star_forward]
  decide +kernel

end Chain
end DeepCoarseGraining
