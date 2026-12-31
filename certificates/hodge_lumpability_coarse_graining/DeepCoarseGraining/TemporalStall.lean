import DeepCoarseGraining.Contraction

/-!
# Temporal contraction alone stalls on the 18-state chain
-/

namespace DeepCoarseGraining
namespace Chain

theorem varG2_valid : varG2.valid = true ∧ varG2.size = 18 := by decide +kernel

/-- Temporal contraction alone stalls at 12 states. -/
theorem varG2_T : (Tdet varG2).size = 12 ∧ Tdet (Tdet varG2) = Tdet varG2 ∧
    varG2.meanLen = 3/2 := by decide +kernel

end Chain
end DeepCoarseGraining
