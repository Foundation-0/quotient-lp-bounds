import PsdCorrCompletion.CycleElliptope
import PsdCorrCompletion.LocalGlobalObstructions

/-!
# When a hidden correlation must be negative

All observed correlations are nonnegative. With three variables the hidden one can always be chosen
nonnegative. With four variables it can be forced below zero, even if everything observed is
strictly positive.
-/

namespace PsdCorrCompletion

/-- Order three, only `(0,2)` hidden. -/
def endMask3 : Mask 3 := fun i j => !(i.1 + 2 == j.1 || j.1 + 2 == i.1)
/-- Order four, only `(0,3)` hidden. -/
def endMask4 : Mask 4 := fun i j => !(i.1 + 3 == j.1 || j.1 + 3 == i.1)

/-- Order four with `r` at distance one, `e` at distance two and `y` at distance three. -/
def band (r e y : Rat) : Mat 4 := c4Matrix r r r y e e

/-- Three variables: the product of the two observed correlations completes the matrix. -/
theorem n3_nonneg_always_completable {a b : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    IsCompletion endMask3 (tri3 a 0 b) (tri3 a (a * b) b) ∧ 0 ≤ a * b := by
  refine ⟨⟨⟨tri3_isSym _ _ _, fun v => ?_⟩, tri3_isUnitDiag _ _ _, ?_⟩, Rat.mul_nonneg ha0 hb0⟩
  · have h1 := sq_nonneg (a * v 0 + v 1 + b * v 2)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 - a * a by have := sq_le_sq ha0 ha1; grind)
      (sq_nonneg (v 0))
    have h3 := Rat.mul_nonneg (show 0 ≤ 1 - b * b by have := sq_le_sq hb0 hb1; grind)
      (sq_nonneg (v 2))
    rw [quadForm_tri3]; grind
  · refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> intro h <;>
      first | rfl | exact absurd h (by decide)

theorem eq_band {r e : Rat} {X : Mat 4} (hs : IsSym X) (h : Agrees endMask4 (band r e 0) X) :
    X = band r e (X 0 3) := by
  funext i j
  revert i j
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;>
    first | rfl | exact h _ _ (by decide) | exact hs 3 0

/-- **Exact range of the hidden cell.** For `-1 < r < 1` the band matrix is positive semidefinite
exactly when `(r+e)² ≤ (1+r)(1+y)` and `(r-e)² ≤ (1-r)(1-y)`. -/
theorem band_psd_iff {r : Rat} (h1 : -1 < r) (h2 : r < 1) (e y : Rat) :
    IsPsd (band r e y) ↔ (r + e) * (r + e) ≤ (1 + y) * (1 + r) ∧
      (r - e) * (r - e) ≤ (1 - y) * (1 - r) := by
  constructor
  · intro h
    constructor
    · refine discriminant fun t s => ?_
      have := h.2 (vec [t, s, s, t])
      rw [band, quadForm_c4] at this
      simp [vec] at this; grind
    · refine discriminant fun t s => ?_
      have := h.2 (vec [t, s, -s, -t])
      rw [band, quadForm_c4] at this
      simp [vec] at this; grind
  · intro ⟨h3, h4⟩
    refine ⟨c4Matrix_isSym _ _ _ _ _ _, fun v => ?_⟩
    have key : ∀ {p q c S T : Rat}, 0 < q → c * c ≤ p * q →
        0 ≤ p * (S * S) + 2 * c * (S * T) + q * (T * T) := fun {p q c S T} hq hc => by
      refine nonneg_of_mul_nonneg hq ?_
      have k1 := sq_nonneg (q * T + c * S)
      have k2 := Rat.mul_nonneg (show 0 ≤ p * q - c * c by grind) (sq_nonneg S)
      grind
    have k1 := key (S := v 0 + v 3) (T := v 1 + v 2) (show 0 < 1 + r by grind) h3
    have k2 := key (S := v 0 - v 3) (T := v 1 - v 2) (show 0 < 1 - r by grind) h4
    rw [band, quadForm_c4]; grind

/-- For any completion of the band pattern with `r < 1`, `(1-r) X₀₃ ≤ 1 - r - (r-e)²`. -/
theorem band_upper_bound {r e : Rat} {X : Mat 4} (hX : IsPsd X)
    (hA : Agrees endMask4 (band r e 0) X) :
    (1 - r) * X 0 3 ≤ 1 - r - (r - e) * (r - e) := by
  rw [eq_band hX.1 hA] at hX
  have : (r - e) * (r - e) ≤ (1 - X 0 3) * (1 - r) := by
    refine discriminant fun t s => ?_
    have := hX.2 (vec [t, s, -s, -t])
    rw [band, quadForm_c4] at this
    simp [vec] at this; grind
  grind

/-- **A hidden correlation that must be negative.** Three variables never force it. Four variables
do: at `r = 2/3, e = 0` every completion has `X₀₃ ≤ -1/3`, while at `r = 3/5` zero is allowed. With
all five observed entries strictly positive (`2/3` and `1/24`) every completion has
`X₀₃ ≤ -11/64`, and this value is attained. For two uncorrelated blocks of three and cross entries
`3/5`, the hidden cells average at most `-1/5`, also attained. -/
theorem mandatory_negativity_sharp_dim4 :
    (∀ a b : Rat, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      IsCompletion endMask3 (tri3 a 0 b) (tri3 a (a * b) b) ∧ 0 ≤ a * b) ∧
    (∀ (r e : Rat) (X : Mat 4), r < 1 → IsPsd X → Agrees endMask4 (band r e 0) X →
      (1 - r) * X 0 3 ≤ 1 - r - (r - e) * (r - e) ∧
        (1 - r < (r - e) * (r - e) → X 0 3 < 0)) ∧
    IsPd (band (3 / 5) 0 0) ∧
    (IsPd (band (2 / 3) 0 (-8 / 15)) ∧ IsPsd (band (2 / 3) 0 (-1 / 3)) ∧
      ∀ X, IsPsd X → Agrees endMask4 (band (2 / 3) 0 0) X → X 0 3 ≤ -1 / 3) ∧
    (IsPd (band (2 / 3) (1 / 24) (-1 / 3)) ∧ IsPsd (band (2 / 3) (1 / 24) (-11 / 64)) ∧
      ∀ X, IsPsd X → Agrees endMask4 (band (2 / 3) (1 / 24) 0) X → X 0 3 ≤ -11 / 64) ∧
    (IsPsd (block (equi 0) (symCross (3 / 5) (-1 / 5) (-1 / 5) (-1 / 5)) (equi 0)) ∧
      ∀ X, Agrees offMask (symCross (3 / 5) 0 0 0) X → IsPsd (block (equi 0) X (equi 0)) →
        (X 0 0 + X 1 1 + X 2 2) / 3 ≤ -1 / 5) := by
  refine ⟨fun a b h1 h2 h3 h4 => n3_nonneg_always_completable h1 h2 h3 h4,
    fun r e X hr hX hA => ⟨band_upper_bound hX hA, fun h => ?_⟩, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, fun X hX hA => ?_⟩,
    ⟨by decide +kernel, by decide +kernel, fun X hX hA => ?_⟩,
    by decide +kernel, fun X hA hP => ?_⟩
  · have h1 := band_upper_bound hX hA
    apply Classical.byContradiction
    intro h2
    have := Rat.mul_nonneg (show 0 ≤ 1 - r by grind) (show 0 ≤ X 0 3 by grind)
    grind
  · have := band_upper_bound hX hA; grind
  · have := band_upper_bound hX hA; grind
  · rw [eq_symCross hA] at hP
    have := hP.2 (join (vec [1, 1, 1]) (vec [-1, -1, -1]))
    rw [quadForm_block_join, bilin_symCross, equi, quadForm_tri3, quadForm_tri3] at this
    simp [vec] at this; grind

end PsdCorrCompletion
