import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuotientFiberDiameter

variable {X Y : Type*}

/-- Soundness on both inputs forces shortfall at least their full separation. -/
theorem oneSidedQuotientLowerBound (S : X → Y) (F : X → ℝ) (L : Y → ℝ)
    (sound : ∀ z, L (S z) ≤ F z) {x x' : X} (h : S x = S x') :
    |F x - F x'| ≤ max (F x - L (S x)) (F x' - L (S x')) := by
  have hx := sound x
  have hx' := sound x'
  rw [h] at hx ⊢
  rcases le_total (F x') (F x) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (sub_le_sub_left hx' (F x)).trans (le_max_left _ _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hgap : -(F x - F x') ≤ F x' - L (S x') := by linarith
    exact hgap.trans (le_max_right _ _)

/-- Any uniform cap on shortfall bounds the diameter, including on infinite
fibers where the endpoints need not be attained. -/
theorem diameterOfSoundBound (S : X → Y) (F : X → ℝ) (L : Y → ℝ)
    (sound : ∀ z, L (S z) ≤ F z) (y : Y) (d : ℝ)
    (shortfall : ∀ z, S z = y → F z - L y ≤ d)
    (inhabited : ∃ x, S x = y) :
    sSup {a : ℝ | ∃ x x', S x = y ∧ S x' = y ∧ a = |F x - F x'|} ≤ d := by
  obtain ⟨z, hz⟩ := inhabited
  refine csSup_le ?_ ?_
  · exact ⟨0, z, z, hz, hz, by simp⟩
  · rintro a ⟨x, x', hx, hx', rfl⟩
    have h := oneSidedQuotientLowerBound S F L sound (hx.trans hx'.symm)
    rw [hx, hx'] at h
    exact h.trans (max_le (shortfall x hx) (shortfall x' hx'))

/-- The minimum attains the diameter when both endpoints are attained.
The same endpoints show that soundness forbids any smaller worst shortfall. -/
theorem attainedFiberShortfall {lo hi b : ℝ} (sound : b ≤ lo) (ordered : lo ≤ hi) :
    hi - lo ≤ max (lo - b) (hi - b) ∧ max (lo - lo) (hi - lo) = hi - lo := by
  rw [max_eq_right (by linarith : lo - b ≤ hi - b),
    max_eq_right (by linarith : lo - lo ≤ hi - lo)]
  exact ⟨by linarith, rfl⟩

abbrev Point := ℝ × ℝ × ℝ

def inCube (x : Point) : Prop := |x.1| ≤ 1 ∧ |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1

def summary (x : Point) : ℝ := 7 + x.1 + x.2.1 + x.2.2

def target (x : Point) : ℝ := 2 + 3 * x.1 + x.2.1 - 2 * x.2.2

/-- A two-copy dual certificate. The equality multiplier is 1, with signed
cube-face weights 2 and 3 for each copy. -/
theorem affineCubeDualBound {x y : Point} (hx : inCube x) (hy : inCube y)
    (same : summary x = summary y) : target x - target y ≤ 10 := by
  have hx1 := (abs_le.mp hx.1).2
  have hx3 := (abs_le.mp hx.2.2).1
  have hy1 := (abs_le.mp hy.1).1
  have hy3 := (abs_le.mp hy.2.2).2
  unfold summary at same
  unfold target
  linarith

/-- Opposite points of the central slice match the dual bound, so the gap is zero. -/
theorem affineCubeZeroGap :
    ∃ x y : Point, inCube x ∧ inCube y ∧ summary x = summary y ∧ target x - target y = 10 := by
  refine ⟨(1, 0, -1), (-1, 0, 1), ?_⟩
  norm_num [inCube, summary, target]

end QuotientFiberDiameter
