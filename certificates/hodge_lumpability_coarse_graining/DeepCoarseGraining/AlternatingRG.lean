import DeepCoarseGraining.TemporalStall
import DeepCoarseGraining.SpatialStall
import DeepCoarseGraining.AlternatingReach

/-!
# Strict separation of the contraction words on the 18-state chain

`Contraction` holds the operators and the general theorems. The three imported files evaluate them on
the chain.
-/

namespace DeepCoarseGraining
namespace Chain

/-- **Strict separation.** None of the shorter words reaches the size of the alternating word. -/
theorem strict_separation (two : Bool) :
    (Tdet (S1 two (Tdet varG2))).size = 2 ∧ 2 < varG2.size ∧
    2 < (Tdet varG2).size ∧ 2 < (Tdet (Tdet varG2)).size ∧
    2 < (star (S1 two) varG2).size ∧ 2 < (Tdet (star (S1 two) varG2)).size := by
  have h1 := varG2_valid.2
  have h2 := varG2_T
  have h3 := varG2_S
  have h4 := varG2_TS
  refine ⟨by rw [(varG2_TST two).1]; rfl, by omega, by omega, by rw [h2.2.1]; omega, ?_, ?_⟩
  · cases two
    · omega
    · rw [h3.1]; omega
  · cases two <;> omega

end Chain
end DeepCoarseGraining
