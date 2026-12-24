import DeepCoarseGraining.Contraction

/-!
# The alternating word reaches the two-state target
-/

namespace DeepCoarseGraining
namespace Chain

/-- Temporal, spatial, temporal reaches the two-state target exactly, with no loss in the spatial
step, and mean length `9/2`. -/
theorem varG2_TST (two : Bool) : Tdet (S1 two (Tdet varG2)) = G2 ∧
    (S1 two (Tdet varG2)).size = 6 ∧ (Tdet varG2).lossless two = true ∧
    varG2.meanLen * (S1 two (Tdet varG2)).meanLen = 9/2 := by
  cases two <;> decide +kernel

end Chain
end DeepCoarseGraining
