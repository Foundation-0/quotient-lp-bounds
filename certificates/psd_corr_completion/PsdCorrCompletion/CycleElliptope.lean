import PsdCorrCompletion.ExactTest

/-!
# Cycles of length four and five

The observed off-diagonal cells form a cycle. For length four the exact completion criterion is
polynomial, so no square roots or angles are needed. For length five a sum of three squares refutes
the frustrated cycle `(r, r, r, r, -r)` above the golden ratio threshold `4r² - 2r - 1 = 0`.
-/

namespace PsdCorrCompletion

/-! ## Length four -/

/-- The cycle `0-1-2-3-0`: only the chords `(0,2)` and `(1,3)` are hidden. -/
def c4Mask : Mask 4 := fun i j => !(i.1 + 2 == j.1 || j.1 + 2 == i.1)

/-- The matrix with edges `a, b, c, d` around the cycle and chords `x, y`. -/
def c4Matrix (a b c d x y : Rat) : Mat 4 :=
  mat [[1, a, x, d], [a, 1, b, y], [x, b, 1, c], [d, y, c, 1]]

/-- The observed cells, with zeros on the hidden chords. -/
def c4Partial (a b c d : Rat) : Mat 4 := c4Matrix a b c d 0 0

/-- `Φ = 2 + 2abcd - a² - b² - c² - d²`. -/
def c4Phi (a b c d : Rat) : Rat := 2 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)
/-- `Δ = 4(1-a²)(1-b²)(1-c²)(1-d²) - Φ²`. -/
def c4Delta (a b c d : Rat) : Rat :=
  4 * (1 - a * a) * (1 - b * b) * (1 - c * c) * (1 - d * d) - c4Phi a b c d * c4Phi a b c d

theorem quadForm_c4 (a b c d x y : Rat) (v : Vec 4) :
    quadForm (c4Matrix a b c d x y) v =
      v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 +
        2 * (a * v 0 * v 1 + b * v 1 * v 2 + c * v 2 * v 3 + d * v 0 * v 3 +
          x * v 0 * v 2 + y * v 1 * v 3) := by
  simp [quadForm, fsum_four, c4Matrix, mat]; grind

theorem c4Matrix_isSym (a b c d x y : Rat) : IsSym (c4Matrix a b c d x y) := by
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> rfl

theorem c4Matrix_isUnitDiag (a b c d x y : Rat) : IsUnitDiag (c4Matrix a b c d x y) := by
  refine fin4 ?_ ?_ ?_ ?_ <;> rfl

theorem c4Matrix_agrees (a b c d x y : Rat) :
    Agrees c4Mask (c4Partial a b c d) (c4Matrix a b c d x y) := by
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> intro h <;>
    first | rfl | exact absurd h (by decide)

/-- The gap between the two chord intervals is `-Φ` after the degree four terms cancel. -/
theorem c4_poly_identity (a b c d : Rat) :
    (a * b - c * d) * (a * b - c * d) - (1 - a * a) * (1 - b * b) - (1 - c * c) * (1 - d * d) =
      -(2 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)) := by grind

/-- The second chord that makes vertices 1 and 3 conditionally independent given 0 and 2. -/
def c4Chord (a b c d x : Rat) : Rat := (a * d + b * c - (a * c + b * d) * x) / (1 - x * x)

/-- **Explicit completion from one chord.** If `|x| < 1` and both triangles over the chord `x` have
nonnegative determinant, the rational chord `c4Chord a b c d x` completes the matrix. -/
theorem c4_primal_cond_indep_psd {a b c d x : Rat} (hx : x * x < 1)
    (h1 : 0 ≤ 1 + 2 * a * b * x - a * a - b * b - x * x)
    (h2 : 0 ≤ 1 + 2 * c * d * x - c * c - d * d - x * x) :
    IsCompletion c4Mask (c4Partial a b c d) (c4Matrix a b c d x (c4Chord a b c d x)) := by
  refine ⟨⟨c4Matrix_isSym _ _ _ _ _ _, fun v => ?_⟩, c4Matrix_isUnitDiag _ _ _ _ _ _,
    c4Matrix_agrees _ _ _ _ _ _⟩
  have hp : 0 < 1 - x * x := by grind
  have hy : c4Chord a b c d x * (1 - x * x) = a * d + b * c - (a * c + b * d) * x := by
    rw [c4Chord]; grind
  refine nonneg_of_mul_nonneg hp ?_
  rw [quadForm_c4]
  have e : (1 - x * x) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 +
        2 * (a * v 0 * v 1 + b * v 1 * v 2 + c * v 2 * v 3 + d * v 0 * v 3 +
          x * v 0 * v 2 + c4Chord a b c d x * v 1 * v 3)) =
      (1 - x * x) * ((v 0 + a * v 1 + x * v 2 + d * v 3) * (v 0 + a * v 1 + x * v 2 + d * v 3)) +
      ((1 - x * x) * v 2 + (b - a * x) * v 1 + (c - d * x) * v 3) *
        ((1 - x * x) * v 2 + (b - a * x) * v 1 + (c - d * x) * v 3) +
      (1 + 2 * a * b * x - a * a - b * b - x * x) * (v 1 * v 1) +
      (1 + 2 * c * d * x - c * c - d * d - x * x) * (v 3 * v 3) := by grind
  rw [e]
  have h3 := Rat.mul_nonneg (show 0 ≤ 1 - x * x by grind)
    (sq_nonneg (v 0 + a * v 1 + x * v 2 + d * v 3))
  have h4 := sq_nonneg ((1 - x * x) * v 2 + (b - a * x) * v 1 + (c - d * x) * v 3)
  have h5 := Rat.mul_nonneg h1 (sq_nonneg (v 1))
  have h6 := Rat.mul_nonneg h2 (sq_nonneg (v 3))
  grind

theorem sq_le_one {a : Rat} (h1 : 0 ≤ 1 - a) (h2 : 0 ≤ 1 + a) : a * a ≤ 1 := by
  have := Rat.mul_nonneg h1 h2
  grind

/-- Any completion satisfies the polynomial criterion. -/
theorem c4_necessary {a b c d : Rat} (h : Completable c4Mask (c4Partial a b c d)) :
    (a * a ≤ 1 ∧ b * b ≤ 1 ∧ c * c ≤ 1 ∧ d * d ≤ 1) ∧
      (0 ≤ c4Phi a b c d ∨ 0 ≤ c4Delta a b c d) := by
  obtain ⟨X, hX⟩ := h
  have hE : X = c4Matrix a b c d (X 0 2) (X 1 3) := by
    funext i j
    match i, j with
    | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 2 | 3, 3 =>
      exact hX.agrees _ _ rfl
    | 0, 2 | 1, 3 => rfl
    | 2, 0 => exact hX.psd.1 2 0
    | 3, 1 => exact hX.psd.1 3 1
  generalize X 0 2 = x at hE
  generalize X 1 3 = y at hE
  have hq : ∀ v0 v1 v2 v3 : Rat, 0 ≤ v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 +
        2 * (a * v0 * v1 + b * v1 * v2 + c * v2 * v3 + d * v0 * v3 +
          x * v0 * v2 + y * v1 * v3) := fun v0 v1 v2 v3 => by
    have h1 := hX.psd.2 (vec [v0, v1, v2, v3])
    rw [hE, quadForm_c4] at h1
    exact h1
  refine ⟨⟨sq_le_one ?_ ?_, sq_le_one ?_ ?_, sq_le_one ?_ ?_, sq_le_one ?_ ?_⟩, ?_⟩
  · have := hq 1 (-1) 0 0; grind
  · have := hq 1 1 0 0; grind
  · have := hq 0 1 (-1) 0; grind
  · have := hq 0 1 1 0; grind
  · have := hq 0 0 1 (-1); grind
  · have := hq 0 0 1 1; grind
  · have := hq 1 0 0 (-1); grind
  · have := hq 1 0 0 1; grind
  have h1 : (x - a * b) * (x - a * b) ≤ (1 - a * a) * (1 - b * b) :=
    discriminant fun t s => by
      have := hq t (-(a * t + b * s)) s 0; grind
  have h2 : (x - c * d) * (x - c * d) ≤ (1 - d * d) * (1 - c * c) :=
    discriminant fun t s => by
      have := hq t 0 s (-(d * t + c * s)); grind
  by_cases h0 : 0 ≤ c4Phi a b c d
  · exact Or.inl h0
  · refine Or.inr ?_
    have h3 := sq_nonneg (x - a * b)
    have h4 := sq_nonneg (x - c * d)
    have h5 := sq_nonneg ((x - a * b) + (x - c * d))
    -- `-Φ ≤ 2 |p q|` for `p = x - ab`, `q = x - cd`, and `p² q² ≤ P Q`
    have h6 : -c4Phi a b c d ≤ -(2 * ((x - a * b) * (x - c * d))) := by
      have := c4_poly_identity a b c d
      simp only [c4Phi]; grind
    have h7 := sq_le_sq (show 0 ≤ -c4Phi a b c d by grind) h6
    have h8 : ((x - a * b) * (x - a * b)) * ((x - c * d) * (x - c * d)) ≤
        ((1 - a * a) * (1 - b * b)) * ((1 - d * d) * (1 - c * c)) := by
      have h9 := Rat.mul_nonneg h3 (show 0 ≤ (1 - d * d) * (1 - c * c) -
        (x - c * d) * (x - c * d) by grind)
      have h10 := Rat.mul_nonneg (show 0 ≤ (1 - a * a) * (1 - b * b) -
        (x - a * b) * (x - a * b) by grind)
        (show 0 ≤ (1 - d * d) * (1 - c * c) by grind)
      grind
    simp only [c4Delta]; grind

/-- A rational point in the intersection of `|x - p| ≤ √P` and `|x - q| ≤ √Q`, found without square
roots. When the intervals overlap only partly it is the point where both have the same defect. -/
theorem common_point {p q P Q : Rat} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (p - q) * (p - q) - P - Q ≤ 0 ∨
      ((p - q) * (p - q) - P - Q) * ((p - q) * (p - q) - P - Q) ≤ 4 * P * Q) :
    ∃ x, (x - p) * (x - p) ≤ P ∧ (x - q) * (x - q) ≤ Q := by
  by_cases hD : q - p = 0
  · exact ⟨p, by grind, by grind⟩
  by_cases h1 : ((p - q) * (p - q) - P - Q) * ((p - q) * (p - q) - P - Q) ≤ 4 * P * Q
  · have h2 : 0 < 4 * ((q - p) * (q - p)) := by have := sq_pos hD; grind
    refine ⟨p + ((q - p) * (q - p) + P - Q) / (2 * (q - p)), ?_, ?_⟩
    all_goals
      have h3 : ((q - p) * (q - p) + P - Q) / (2 * (q - p)) * (2 * (q - p)) =
        (q - p) * (q - p) + P - Q := by grind
      generalize ((q - p) * (q - p) + P - Q) / (2 * (q - p)) = z at h3
      apply Classical.byContradiction
      intro h4
    · have h5 := Rat.mul_pos h2 (show 0 < (p + z - p) * (p + z - p) - P by grind)
      have h6 : 4 * ((q - p) * (q - p)) * ((p + z - p) * (p + z - p) - P) =
          (z * (2 * (q - p))) * (z * (2 * (q - p))) - 4 * ((q - p) * (q - p)) * P := by grind
      rw [h6, h3] at h5; grind
    · have h5 := Rat.mul_pos h2 (show 0 < (p + z - q) * (p + z - q) - Q by grind)
      have h6 : 4 * ((q - p) * (q - p)) * ((p + z - q) * (p + z - q) - Q) =
          (z * (2 * (q - p)) - 2 * ((q - p) * (q - p))) *
            (z * (2 * (q - p)) - 2 * ((q - p) * (q - p))) - 4 * ((q - p) * (q - p)) * Q := by
        grind
      rw [h6, h3] at h5; grind
  · have h2 : (p - q) * (p - q) - P - Q ≤ 0 := h.resolve_right h1
    by_cases hPQ : P ≤ Q
    · refine ⟨p, by grind, ?_⟩
      apply Classical.byContradiction
      intro h3
      have h4 := sq_le_sq (x := P + Q - (p - q) * (p - q)) (y := P) (by grind) (by grind)
      have h5 := Rat.mul_nonneg hP (show 0 ≤ Q - P by grind)
      have h6 := Rat.mul_nonneg hP hP
      grind
    · refine ⟨q, ?_, by grind⟩
      apply Classical.byContradiction
      intro h3
      have h4 := sq_le_sq (x := P + Q - (p - q) * (p - q)) (y := Q) (by grind) (by grind)
      have h5 := Rat.mul_nonneg hQ (show 0 ≤ P - Q by grind)
      have h6 := Rat.mul_nonneg hQ hQ
      grind

/-- A chord with `|x - ab| ≤ √((1-a²)(1-b²))` has `|x| ≤ 1`. -/
theorem chord_sq_le_one {a b x : Rat} (ha : a * a ≤ 1) (hb : b * b ≤ 1)
    (h : (x - a * b) * (x - a * b) ≤ (1 - a * a) * (1 - b * b)) : x * x ≤ 1 := by
  by_cases h0 : b * b = 1
  · have h1 : (x - a * b) * (x - a * b) ≤ 0 := by rw [h0] at h; grind
    have h2 : x - a * b = 0 := Classical.byContradiction fun h2 => by
      have := sq_pos h2; grind
    have h3 : x = a * b := by grind
    have h4 : x * x = a * a * (b * b) := by rw [h3]; grind
    rw [h4, h0]; grind
  · have h1 := sq_nonneg (a - b * x)
    have h2 : 0 ≤ (1 - b * b) * (1 - x * x) := by grind
    have := nonneg_of_mul_nonneg (show 0 < 1 - b * b by grind) h2
    grind

/-- When a chord is `±1` its triangle forces `a = b x`. -/
theorem chord_unit {a b x : Rat} (hx : x * x = 1)
    (h : (x - a * b) * (x - a * b) ≤ (1 - a * a) * (1 - b * b)) : a = b * x := by
  have h2 : a - b * x = 0 := Classical.byContradiction fun h2 => by
    have h3 := sq_pos h2
    have h4 : (a - b * x) * (a - b * x) = a * a - 2 * a * b * x + b * b * (x * x) := by grind
    rw [hx] at h4; grind
  grind

/-- **Exact criterion for the four cycle.** A rational correlation completion exists exactly when
all edges lie in `[-1, 1]` and `Φ ≥ 0` or `Δ ≥ 0`. Completions stay rational even on the boundary. -/
theorem c4_completable_iff (a b c d : Rat) :
    Completable c4Mask (c4Partial a b c d) ↔
      (a * a ≤ 1 ∧ b * b ≤ 1 ∧ c * c ≤ 1 ∧ d * d ≤ 1) ∧
        (0 ≤ c4Phi a b c d ∨ 0 ≤ c4Delta a b c d) := by
  refine ⟨c4_necessary, fun ⟨⟨ha, hb, hc, hd⟩, h⟩ => ?_⟩
  have hP := Rat.mul_nonneg (show 0 ≤ 1 - a * a by grind) (show 0 ≤ 1 - b * b by grind)
  have hQ := Rat.mul_nonneg (show 0 ≤ 1 - d * d by grind) (show 0 ≤ 1 - c * c by grind)
  have hPhi : (a * b - d * c) * (a * b - d * c) - (1 - a * a) * (1 - b * b) -
      (1 - d * d) * (1 - c * c) = -c4Phi a b c d := by simp only [c4Phi]; grind
  obtain ⟨x, h1, h2⟩ := common_point (p := a * b) (q := d * c) hP hQ (by
    rw [hPhi]
    refine h.imp (fun h => by grind) (fun h => ?_)
    simp only [c4Delta] at h; grind)
  by_cases hx : x * x < 1
  · exact ⟨_, c4_primal_cond_indep_psd hx (by grind) (by grind)⟩
  · have hx1 : x * x = 1 := by have := chord_sq_le_one ha hb h1; grind
    have e1 : a = b * x := chord_unit hx1 h1
    have e2 : d = c * x := chord_unit hx1 h2
    refine ⟨c4Matrix a b c d x (b * c), ⟨c4Matrix_isSym _ _ _ _ _ _, fun v => ?_⟩,
      c4Matrix_isUnitDiag _ _ _ _ _ _,
    c4Matrix_agrees _ _ _ _ _ _⟩
    have h3 := sq_nonneg (v 2 + x * v 0 + b * v 1 + c * v 3)
    have h4 := Rat.mul_nonneg (show 0 ≤ 1 - b * b by grind) (sq_nonneg (v 1))
    have h5 := Rat.mul_nonneg (show 0 ≤ 1 - c * c by grind) (sq_nonneg (v 3))
    have h6 : (v 2 + x * v 0 + b * v 1 + c * v 3) * (v 2 + x * v 0 + b * v 1 + c * v 3) =
      v 2 * v 2 + (x * x) * (v 0 * v 0) + b * b * (v 1 * v 1) + c * c * (v 3 * v 3) +
        2 * (x * v 0 * v 2 + b * v 1 * v 2 + c * v 2 * v 3 + (b * x) * v 0 * v 1 +
          (c * x) * v 0 * v 3 + b * c * v 1 * v 3) := by grind
    rw [hx1, ← e1, ← e2] at h6
    rw [quadForm_c4]; grind

/-! ### The frustrated four cycle `(r, r, r, -r)` -/

/-- The two squares `(q, -1, q, 0)` and `(-q, 0, q, -1)`. -/
def c4Terms (q : Rat) : List (Rat × Vec 4) := [(1, vec [q, -1, q, 0]), (1, vec [-q, 0, q, -1])]

theorem c4Terms_weighted (q : Rat) : Weighted (c4Terms q) := by
  intro t ht
  simp only [c4Terms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact show (0 : Rat) ≤ 1 by decide +kernel

theorem c4Terms_supported (q : Rat) : Supported c4Mask (sosMat (c4Terms q)) := by
  refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> intro h <;>
    first | exact absurd h (by decide) | (simp [c4Terms, sosMat, vec]; try grind)

theorem c4Terms_pairing (r q : Rat) :
    frobInner (sosMat (c4Terms q)) (c4Partial r r r (-r)) = 2 * (1 + 2 * (q * q) - 4 * q * r) := by
  simp only [c4Terms, frobInner_sosMat_cons, frobInner_sosMat_nil, c4Partial, quadForm_c4]
  simp [vec]; grind

theorem c4Terms_trace (q : Rat) : trace (sosMat (c4Terms q)) = 2 * (1 + 2 * (q * q)) := by
  simp [trace, fsum_four, c4Terms, sosMat, vec]; grind

/-- **Two squares refute the frustrated four cycle.** The first part holds for every `r` and `q`.
At `r = 3/4` there is no completion, and shrinking all edges by `s` can only help when `s ≤ 17/18`
(from `q = 3/4`) and `s ≤ 33/35` (from `q = 7/10`). -/
theorem c4_frustrated_dual_family :
    (∀ r q : Rat, IsPsd (sosMat (c4Terms q)) ∧ Supported c4Mask (sosMat (c4Terms q)) ∧
      frobInner (sosMat (c4Terms q)) (c4Partial r r r (-r)) =
        2 * (1 + 2 * (q * q) - 4 * q * r)) ∧
    frobInner (sosMat (c4Terms (3 / 4))) (c4Partial (3 / 4) (3 / 4) (3 / 4) (-(3 / 4))) = -1 / 4 ∧
    ¬ Completable c4Mask (c4Partial (3 / 4) (3 / 4) (3 / 4) (-(3 / 4))) ∧
    ∀ s, Completable c4Mask (shrink s (c4Partial (3 / 4) (3 / 4) (3 / 4) (-(3 / 4)))) →
      s ≤ 17 / 18 ∧ s ≤ 33 / 35 := by
  have key : ∀ q : Rat, 2 * (1 + 2 * (q * q) - 4 * q * (3 / 4)) < 0 →
      ∀ s, Completable c4Mask (shrink s (c4Partial (3 / 4) (3 / 4) (3 / 4) (-(3 / 4)))) →
        s * (2 * (1 + 2 * (q * q)) - 2 * (1 + 2 * (q * q) - 4 * q * (3 / 4))) ≤
          2 * (1 + 2 * (q * q)) := fun q hq s hs => by
    have := (dual_frob_and_shrinkage_bounds (c4Terms_weighted q) (c4Terms_supported q)
      (c4Matrix_isUnitDiag (3 / 4) (3 / 4) (3 / 4) (-(3 / 4)) 0 0)
      (by rw [← c4Partial, c4Terms_pairing]; exact hq)).2 s hs
    rwa [← c4Partial, c4Terms_pairing, c4Terms_trace] at this
  refine ⟨fun r q => ⟨sosMat_isPsd (c4Terms_weighted q), c4Terms_supported q,
    c4Terms_pairing r q⟩, by rw [c4Terms_pairing]; grind,
    not_completable (c4Terms_weighted (3 / 4)) (c4Terms_supported (3 / 4))
      (by rw [c4Terms_pairing]; grind), fun s hs => ⟨?_, ?_⟩⟩
  · have := key (3 / 4) (by grind) s hs; grind
  · have := key (7 / 10) (by grind) s hs; grind

/-- The exact threshold for the frustrated four cycle is `r² = 1/2`. -/
theorem c4_frustrated_iff (r : Rat) :
    Completable c4Mask (c4Partial r r r (-r)) ↔ 2 * (r * r) ≤ 1 := by
  rw [c4_completable_iff]
  have hD : c4Delta r r r (-r) = 16 * ((r * r) * (r * r)) * (1 - 2 * (r * r)) := by
    simp only [c4Delta, c4Phi]; grind
  have hP : c4Phi r r r (-r) = 2 - 4 * (r * r) - 2 * ((r * r) * (r * r)) := by
    simp only [c4Phi]; grind
  rw [hD, hP]
  have h0 := sq_nonneg (r * r)
  constructor
  · intro ⟨_, h⟩
    rcases h with h | h
    · grind
    · apply Classical.byContradiction
      intro h1
      have h2 : r * r ≠ 0 := by grind
      have := Rat.mul_pos (sq_pos h2) (show 0 < 2 * (r * r) - 1 by grind)
      grind
  · intro h
    refine ⟨⟨by grind, by grind, by grind, by grind⟩, Or.inr ?_⟩
    have := Rat.mul_nonneg h0 (show 0 ≤ 1 - 2 * (r * r) by grind)
    grind

/-! ## Length five -/

/-- The cycle `0-1-2-3-4-0`; the five chords are hidden. -/
def c5Mask : Mask 5 := fun i j =>
  i == j || (i.1 + 1) % 5 == j.1 || (j.1 + 1) % 5 == i.1

/-- Edges `r, r, r, r` and a closing edge `-r`, with zeros on the hidden chords. -/
def c5Partial (r : Rat) : Mat 5 :=
  mat [[1, r, 0, 0, -r], [r, 1, r, 0, 0], [0, r, 1, r, 0], [0, 0, r, 1, r], [-r, 0, 0, r, 1]]

/-- Three squares, one for each triangle of the fan from vertex 0. -/
def c5Terms (r : Rat) : List (Rat × Vec 5) :=
  [(4 * (r * r) - 1, vec [1, -(2 * r), 1, 0, 0]),
   (1, vec [1, 0, -(4 * (r * r) - 1), 2 * r, 0]),
   (2 * r, vec [1, 0, 0, -1, 2 * r])]

theorem quadForm_c5 (r : Rat) (v : Vec 5) :
    quadForm (c5Partial r) v =
      v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 +
        2 * r * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 - v 0 * v 4) := by
  simp [quadForm, fsum_five, c5Partial, mat]; grind

theorem c5Terms_weighted {r : Rat} (hr : 1 / 2 ≤ r) : Weighted (c5Terms r) := by
  have h := sq_le_sq (show (0 : Rat) ≤ 1 / 2 by grind) hr
  intro t ht
  simp only [c5Terms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp only <;> grind

theorem c5Terms_supported (r : Rat) : Supported c5Mask (sosMat (c5Terms r)) := by
  refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin5 ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
    first | exact absurd h (by decide) | (simp [c5Terms, sosMat, vec]; try grind)

theorem c5Terms_pairing (r : Rat) :
    frobInner (sosMat (c5Terms r)) (c5Partial r) =
      -4 * r * (r + 1) * (4 * (r * r) - 2 * r - 1) := by
  simp only [c5Terms, frobInner_sosMat_cons, frobInner_sosMat_nil, quadForm_c5]
  simp [vec]; grind

/-- Five rational unit vectors in three dimensions. -/
def c5Gram : Fin 5 → Vec 3 := fun i => mat
  [[1, 0, 0], [4 / 5, 3 / 5, 0], [7 / 25, 24 / 25, 0], [-44 / 125, 117 / 125, 0],
   [-4 / 5, 36 / 65, 3 / 13]] i

/-- At `r = 4/5` the inner products of the five vectors `c5Gram` complete the cycle. -/
theorem c5_feasible_four_fifths :
    IsCompletion c5Mask (c5Partial (4 / 5)) fun i j => ∑ k, (c5Gram i k * c5Gram j k) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A path with three edges `e, f, g` in `(-1, 1)`: multiplying the edges between two vertices gives
a positive definite matrix. -/
theorem path_pos {e f g x y z w : Rat} (he : e * e < 1) (hf : f * f < 1) (hg : g * g < 1)
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    0 < x * x + y * y + z * z + w * w + 2 * (e * x * y + f * y * z + g * z * w +
      e * f * x * z + f * g * y * w + e * f * g * x * w) := by
  have e1 : x * x + y * y + z * z + w * w + 2 * (e * x * y + f * y * z + g * z * w +
      e * f * x * z + f * g * y * w + e * f * g * x * w) =
      (x + e * y + e * f * z + e * f * g * w) * (x + e * y + e * f * z + e * f * g * w) +
      (1 - e * e) * ((y + f * z + f * g * w) * (y + f * z + f * g * w)) +
      (1 - f * f) * ((z + g * w) * (z + g * w)) + (1 - g * g) * (w * w) := by grind
  rw [e1]
  have h1 := sq_nonneg (x + e * y + e * f * z + e * f * g * w)
  have h2 := Rat.mul_nonneg (show 0 ≤ 1 - e * e by grind) (sq_nonneg (y + f * z + f * g * w))
  have h3 := Rat.mul_nonneg (show 0 ≤ 1 - f * f by grind) (sq_nonneg (z + g * w))
  have h4 := Rat.mul_nonneg (show 0 ≤ 1 - g * g by grind) (sq_nonneg w)
  by_cases hw : w = 0
  · by_cases hz : z = 0
    · by_cases hy : y = 0
      · have hx : x ≠ 0 := by grind
        have := sq_pos hx
        subst hw hz hy; grind
      · have := Rat.mul_pos (show 0 < 1 - e * e by grind) (sq_pos hy)
        subst hw hz; grind
    · have := Rat.mul_pos (show 0 < 1 - f * f by grind) (sq_pos hz)
      subst hw; grind
  · have := Rat.mul_pos (show 0 < 1 - g * g by grind) (sq_pos hw)
    grind

/-- Completions of the five matrices left after deleting one vertex of the five cycle. Each hidden
entry is the product of the edges on the path that remains. -/
def c5Drop (r : Rat) : Fin 5 → Mat 4
  | 0 => mat [[1, r, r * r, r * r * r], [r, 1, r, r * r], [r * r, r, 1, r],
      [r * r * r, r * r, r, 1]]
  | 1 => mat [[1, -(r * r * r), -(r * r), -r], [-(r * r * r), 1, r, r * r], [-(r * r), r, 1, r],
      [-r, r * r, r, 1]]
  | 2 => mat [[1, r, -(r * r), -r], [r, 1, -(r * r * r), -(r * r)],
      [-(r * r), -(r * r * r), 1, r], [-r, -(r * r), r, 1]]
  | 3 => mat [[1, r, r * r, -r], [r, 1, r, -(r * r)], [r * r, r, 1, -(r * r * r)],
      [-r, -(r * r), -(r * r * r), 1]]
  | 4 => mat [[1, r, r * r, r * r * r], [r, 1, r, r * r], [r * r, r, 1, r],
      [r * r * r, r * r, r, 1]]

/-- Deleting any vertex leaves a completable matrix, for every `|r| < 1`. -/
theorem c5_drop_one_completable {r : Rat} (hr : r * r < 1) (a : Fin 5) :
    StrictlyCompletable (pick c5Mask (skip a)) (pick (c5Partial r) (skip a)) := by
  have hr' : -r * -r < 1 := by grind
  have h4 : ∀ v : Vec 4, (∃ i, v i ≠ 0) → v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 :=
    fun v ⟨i, hi⟩ => by
      revert i
      refine fin4 ?_ ?_ ?_ ?_ <;> intro h <;> simp [h]
  refine ⟨c5Drop r a, ⟨?_, fun v hv => ?_⟩, ?_, ?_⟩
  · revert a
    refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> rfl
  · have h := h4 v hv
    match a with
    | 0 =>
      have := path_pos (x := v 0) (y := v 1) (z := v 2) (w := v 3) hr hr hr (by grind)
      simp [quadForm, fsum_four, c5Drop, mat]; grind
    | 1 =>
      have := path_pos (x := v 1) (y := v 2) (z := v 3) (w := v 0) hr hr hr' (by grind)
      simp [quadForm, fsum_four, c5Drop, mat]; grind
    | 2 =>
      have := path_pos (x := v 2) (y := v 3) (z := v 0) (w := v 1) hr hr' hr (by grind)
      simp [quadForm, fsum_four, c5Drop, mat]; grind
    | 3 =>
      have := path_pos (x := v 3) (y := v 0) (z := v 1) (w := v 2) hr' hr hr (by grind)
      simp [quadForm, fsum_four, c5Drop, mat]; grind
    | 4 =>
      have := path_pos (x := v 0) (y := v 1) (z := v 2) (w := v 3) hr hr hr (by grind)
      simp [quadForm, fsum_four, c5Drop, mat]; grind
  · revert a
    refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> rfl
  · revert a
    refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;> refine fin4 ?_ ?_ ?_ ?_ <;>
      intro h <;> first | rfl | exact absurd h (by decide)

/-- **Three squares refute the frustrated five cycle.** For every `r ≥ 1/2` the certificate is a
nonnegative combination of squares, vanishes on all five chords and pairs with the observed cells
to `-4r(r+1)(4r²-2r-1)`. So no completion exists once `4r² - 2r - 1 > 0`. At `r = 5/6` the pairing
is `-55/81`, although every four of the five vertices can be completed. At `r = 4/5` the whole
cycle can be completed. -/
theorem c5_chebyshev_sos_refutation :
    (∀ r : Rat, 1 / 2 ≤ r → IsPsd (sosMat (c5Terms r)) ∧ Supported c5Mask (sosMat (c5Terms r)) ∧
      frobInner (sosMat (c5Terms r)) (c5Partial r) =
        -4 * r * (r + 1) * (4 * (r * r) - 2 * r - 1) ∧
      (0 < 4 * (r * r) - 2 * r - 1 → ¬ Completable c5Mask (c5Partial r))) ∧
    frobInner (sosMat (c5Terms (5 / 6))) (c5Partial (5 / 6)) = -55 / 81 ∧
    ¬ Completable c5Mask (c5Partial (5 / 6)) ∧
    (∀ a, StrictlyCompletable (pick c5Mask (skip a)) (pick (c5Partial (5 / 6)) (skip a))) ∧
    Completable c5Mask (c5Partial (4 / 5)) := by
  have h : ∀ r : Rat, 1 / 2 ≤ r → 0 < 4 * (r * r) - 2 * r - 1 →
      ¬ Completable c5Mask (c5Partial r) := fun r hr h0 => by
    refine not_completable (c5Terms_weighted hr) (c5Terms_supported r) ?_
    have h1 := Rat.mul_pos (Rat.mul_pos (show 0 < r by grind) (show 0 < r + 1 by grind)) h0
    rw [c5Terms_pairing]; grind
  exact ⟨fun r hr => ⟨sosMat_isPsd (c5Terms_weighted hr), c5Terms_supported r,
    c5Terms_pairing r, h r hr⟩, by rw [c5Terms_pairing]; grind, h _ (by grind) (by grind),
    c5_drop_one_completable (by grind), _, c5_feasible_four_fifths⟩

end PsdCorrCompletion
