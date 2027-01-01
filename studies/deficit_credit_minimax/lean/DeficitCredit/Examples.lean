import DeficitCredit.StreakReset
import DeficitCredit.Minimax
import DeficitCredit.Entry

/-!
# Exact numbers

The original weights: a fast step costs `7/4`, a probe `5/4`, a safe step `1`.
-/

namespace DeficitCredit

open Machine

/-- Never cooling down: worst case `7/4`. -/
theorem alwaysFast_std : (alwaysFast std).WorstRatio 4 (7 / 4) := by
  have h := alwaysFast_worstRatio (W := std) (by decide)
  have e : 1 + (std.fast : Rat) / std.q = 7 / 4 := by simp [std]; grind
  rwa [e] at h

/-- The bait ratio at the original weights is `7 L / (4 (L + 1))`. -/
theorem baitRatio_std (L : Nat) : baitRatio std L = 7 * L / (4 * (L + 1)) := by
  simp only [baitRatio, std, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
  grind

/-- Threshold `4`: worst case exactly `7/5`, for every cooldown length. -/
theorem streak_std (R : Nat) (hR : 1 ≤ R) : (streak std 4 R).WorstRatio 4 (7 / 5) := by
  have hR' := Rat.natCast_le_natCast.2 hR
  simp only [Rat.natCast_ofNat] at hR'
  have e1 : baitPeak std 4 = 8 / 5 := by simp [baitPeak, std]; grind
  have h := streak_worstRatio_bait (W := std) (L := 4) (R := R) (by decide) hR (by decide)
    (by decide) (by rw [e1]; simp only [std]; grind)
  have e2 : baitRatio std 4 = 7 / 5 := by rw [baitRatio_std]; simp; grind
  rwa [e2] at h

/-- The floor at the original weights is `1 + 1 / (4 R + 4)`. -/
theorem floor_std_closed (R : Nat) : floorRatio 4 1 R = 1 + 1 / (4 * R + 4) := by
  have hR' : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have h1 : (R : Rat) + 1 ≠ 0 := by grind
  have h2 : (4 * R + 4 : Rat) ≠ 0 := by grind
  simp only [floorRatio, Rat.natCast_ofNat]
  grind

/-- For all `D, R >= 1`, the deficit counter with entry `D - 1` has worst case exactly
`1 + 1 / (4 R + 4)`, and no causal controller with cooldowns of at most `R` steps does better. -/
theorem minimax_std (D R : Nat) (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (deficit std D R (D - 1)).WorstRatio 4 (1 + 1 / (4 * R + 4)) ∧
    ∀ (σ : Type u) (M : Machine σ), M.OverheadAtLeast 1 → M.CooldownAtMost R →
      ∀ r, M.Guarantees 4 r → (1 + 1 / (4 * R + 4) : Rat) ≤ r := by
  have h := minimax_value.{u} (W := std) (D := D) (R := R) (by decide) (by decide) (by decide)
    (by decide) hD hR (by simp only [std]; omega)
  have e : floorRatio std.q std.probe R = 1 + 1 / (4 * R + 4) := floor_std_closed R
  rw [e] at h
  exact ⟨h.2.2.2, h.1⟩

/-- `R = 8`: exactly `37/36`, for every threshold. -/
theorem deficit_std_eight (D : Nat) (hD : 1 ≤ D) :
    (deficit std D 8 (D - 1)).WorstRatio 4 (37 / 36) := by
  have h := (minimax_std.{0} D 8 hD (by decide)).1
  have e : (1 + 1 / (4 * (8 : Nat) + 4) : Rat) = 37 / 36 := by simp; grind
  rwa [e] at h

/-- `R = 16`: exactly `69/68`, for every threshold. -/
theorem deficit_std_sixteen (D : Nat) (hD : 1 ≤ D) :
    (deficit std D 16 (D - 1)).WorstRatio 4 (69 / 68) := by
  have h := (minimax_std.{0} D 16 hD (by decide)).1
  have e : (1 + 1 / (4 * (16 : Nat) + 4) : Rat) = 69 / 68 := by simp; grind
  rwa [e] at h

/-- Entry `D - 2` also gives exactly `37/36` at `R = 8`. -/
theorem entry_two_below (D : Nat) (hD : 2 ≤ D) :
    (deficit std D 8 (D - 2)).Guarantees 4 (37 / 36) := by
  have h := (sharp_entry_iff (D := D) (R := 8) (e := D - 2) (by decide) (by omega)).2
    (Or.inl (by omega))
  have e : floorRatio 4 1 8 = 37 / 36 := by rw [floor_std_closed]; simp; grind
  rwa [e] at h

/-- Entry `D - 3` does not, once `D >= 4`. -/
theorem entry_three_below (D : Nat) (hD : 4 ≤ D) :
    ¬ (deficit std D 8 (D - 3)).Guarantees 4 (37 / 36) := by
  intro h
  have e : floorRatio 4 1 8 = 37 / 36 := by rw [floor_std_closed]; simp; grind
  rw [← e] at h
  have := (sharp_entry_iff (D := D) (R := 8) (e := D - 3) (by decide) (by omega)).1 h
  omega

/-- Wide fast steps: extra cost `5/4`, up to five extra units, same probe. -/
def wide : Weights := ⟨4, 5, 5, 1, 1⟩

/-- With wide fast steps the short pass through fast mode is the worst loop. At `R = 8` the exact
ratio is `23/22`, above `37/36`, and no entry deficit repairs it. -/
theorem wide_std (D : Nat) (hD : 1 ≤ D) :
    (deficit wide D 8 (D - 1)).WorstRatio 4 (23 / 22) ∧
    ∀ e, e < D → ¬ (deficit wide D 8 e).Guarantees 4 (37 / 36) := by
  have e1 : peak wide 8 = 2 / 11 := by simp [peak, wide]; grind
  have h := deficit_worstRatio (W := wide) (D := D) (R := 8) (by decide) (by decide) (by decide)
    hD (by decide)
  have e2 : 1 + peak wide 8 / wide.q = 23 / 22 := by rw [e1]; simp only [wide]; simp; grind
  rw [e2] at h
  refine ⟨h, fun e he hg => ?_⟩
  have := h.2 _ (entry_pred_optimal (W := wide) (by decide) (by decide) (by decide) (by decide)
    he hg)
  grind

end DeficitCredit
