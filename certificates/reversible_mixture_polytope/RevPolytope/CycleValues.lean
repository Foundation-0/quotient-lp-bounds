import RevPolytope.AsymmetricRank2Triangle

/-!
# Exact values on short cycles, and the number of terms needed

This file specializes the general laws to cycles of length three, four and five, rewrites the
two-term test in closed form, and proves that `k` terms are necessary and sufficient to approach
`1 - 1 / k` on the cycle of length `k`.
-/

namespace RevPolytope

section
variable {k : Nat}

/-! ## The two-term test in closed form -/

theorem div_pow' {x y : Rat} (hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  rw [Rat.div_def, mul_pow', inv_pow' hy, ← Rat.div_def]

/-- **Two terms, closed form.** With `n = k - 1`, the two-term value on the cycle of length `k` is
the root in `(1/2, 1)` of `nⁿ b (2 b - 1)ⁿ⁻¹ = (n - 1)ⁿ⁻¹ (1 - b)ⁿ`. -/
theorem test_closed (hk : 3 ≤ k) {b : Rat} (hb1 : b < 1) :
    rankTwoPoly (k - 1) (twoParam k b) < 1 ↔
      ((k - 1 : Nat) : Rat) ^ (k - 1) * b * (2 * b - 1) ^ (k - 2) <
        (((k - 1 : Nat) : Rat) - 1) ^ (k - 2) * (1 - b) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hn : (2 : Rat) ≤ (j + 3 - 1 : Nat) := by exact_mod_cast (show 2 ≤ j + 3 - 1 by omega)
  have hD : 0 < 1 - b := by grind
  unfold rankTwoPoly twoParam
  rw [show j + 3 - 1 = (j + 1) + 1 by omega, show j + 3 - 2 = j + 1 by omega,
    show j + 1 + 1 - 1 = j + 1 by omega] at *
  generalize ((j + 1 + 1 : Nat) : Rat) = n at *
  have hnD : 0 < (n - 1) * (1 - b) := Rat.mul_pos (by grind) hD
  rw [Rat.pow_succ (n * (2 * b - 1) / ((n - 1) * (1 - b))) (j + 1), Rat.pow_succ n (j + 1),
    Rat.pow_succ (1 - b) (j + 1), div_pow' (by grind), mul_pow' n, mul_pow' (n - 1)]
  have h1 := pow_pos' (show 0 < n - 1 by grind) (j + 1)
  have h2 := pow_pos' hD (j + 1)
  generalize n ^ (j + 1) = A at *
  generalize (2 * b - 1) ^ (j + 1) = B at *
  generalize (n - 1) ^ (j + 1) = C at *
  generalize (1 - b) ^ (j + 1) = E at *
  have hCE := Rat.mul_pos h1 h2
  have hall := Rat.mul_pos hCE hD
  have e : n * (A * B / (C * E)) + (n - 1) * (A * B / (C * E) *
      (n * (2 * b - 1) / ((n - 1) * (1 - b)))) = A * n * b * B / (C * E * (1 - b)) := by
    have f1 : (n - 1) * (A * B / (C * E) * (n * (2 * b - 1) / ((n - 1) * (1 - b)))) =
        A * B / (C * E) * (n * (2 * b - 1) / (1 - b)) := by
      have : n - 1 ≠ 0 := by grind
      grind
    have f2 : n * (A * B / (C * E)) + A * B / (C * E) * (n * (2 * b - 1) / (1 - b)) =
        A * B / (C * E) * (n * b / (1 - b)) := by grind
    rw [f1, f2]; grind
  rw [e, div_lt_iff' hall]
  constructor <;> intro h <;> grind

/-- The exact two-term criterion in closed form. -/
theorem two_term_closed (hk : 3 ≤ k) {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable k 2 a ∧ b < a) ↔
      ((k - 1 : Nat) : Rat) ^ (k - 1) * b * (2 * b - 1) ^ (k - 2) <
        (((k - 1 : Nat) : Rat) - 1) ^ (k - 2) * (1 - b) ^ (k - 1) :=
  (two_term_iff hk hb hb1).trans (test_closed hk hb1)

/-! ## How many terms are needed -/

/-- **Fewer than `k` terms leave a gap.** For `m < k` some bound strictly below `1 - 1 / k` holds
for every mixture of `m` terms. -/
theorem gap_of_few_terms (hk : 3 ≤ k) {m : Nat} (hmk : m < k) :
    ∃ θ, θ < 1 - 1 / (k : Rat) ∧ ∀ a, Realizable k m a → a < θ := by
  by_cases h4 : k = 3
  · subst h4
    refine ⟨5 / 9, by decide +kernel, fun a h => ?_⟩
    have h2 : Realizable 3 2 a := h.mono (by omega)
    have := two_term_upper (by omega) (s := 1 / 2) (by decide +kernel) (by decide +kernel) h2
    have e : (1 : Rat) - 1 / (2 + ((3 - 1 : Nat) - 1 : Rat) * (1 / 2) / (3 - 1 : Nat)) = 5 / 9 := by
      decide +kernel
    rwa [e] at this
  · refine ⟨1 - 1 / ((k - 1 : Nat) : Rat), ?_, fun a h =>
      (linear_range hk (by omega) (by omega)).1 a (h.mono (by omega))⟩
    have h1 : (0 : Rat) < (k - 1 : Nat) := by exact_mod_cast (show 0 < k - 1 by omega)
    have h2 : (k : Rat) = ((k - 1 : Nat) : Rat) + 1 := by
      exact_mod_cast (show k = k - 1 + 1 by omega)
    rw [h2]
    generalize ((k - 1 : Nat) : Rat) = x at *
    have : 1 / (x + 1) < 1 / x := by
      rw [div_lt_iff' (by grind)]
      have e : 1 / x * (x + 1) = (x + 1) / x := by grind
      rw [e, lt_div_iff' h1]; grind
    grind

/-- **Exactly `k` terms.** Mixtures of `m` terms approach `1 - 1 / k` if and only if `m ≥ k`. -/
theorem approach_iff (hk : 3 ≤ k) {m : Nat} :
    (∀ b, b < 1 - 1 / (k : Rat) → ∃ a, Realizable k m a ∧ b < a) ↔ k ≤ m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hm
    obtain ⟨θ, h1, h2⟩ := gap_of_few_terms hk (m := m) (by omega)
    obtain ⟨a, h3, h4⟩ := h θ h1
    have := h2 a h3; grind
  · intro h; exact (saturated_range hk h).2

end

/-! ## Length three -/

/-- One term on the triangle: exactly `1/2`. -/
theorem triangle_one {a : Rat} : Realizable 3 1 a ↔ a = 1 / 2 := one_term (by omega)

/-- Three or more terms on the triangle: the unattained value is `2/3`. -/
theorem triangle_saturated {m : Nat} (hm : 3 ≤ m) : IsUnattainedSup 3 m (2 / 3) := by
  have h := saturated_range (k := 3) (by omega) hm
  have e : (1 : Rat) - 1 / ((3 : Nat) : Rat) = 2 / 3 := by decide +kernel
  rwa [e] at h

/-- Weights of an explicit two-term mixture on the triangle. -/
def witW : Fin 2 → Rat := fun h =>
  if h = 0 then 22661022661022661022661 / 63046022661022660982276
  else 40384999999999999959615 / 63046022661022660982276

/-- Backward-to-forward ratios of the explicit two-term mixture. -/
def witZ : Fin 2 → Fin 3 → Rat := fun h i =>
  if h = 0 then (if i = 0 then 1000000000000 else 1 / 1000000)
  else if i = 0 then 144 / 841 else 29 / 12

/-- **An explicit two-term mixture above `204/373`.** Both matrices have positive entries on all six
arrows of the triangle. -/
theorem triangle_witness :
    Realizable 3 2 (1189000492000985 / 2174001681001477) ∧
      (204 : Rat) / 373 < 1189000492000985 / 2174001681001477 := by
  refine ⟨?_, by decide +kernel⟩
  have h := realizable_of_odds (k := 3) (by omega) (w := witW) (z := witZ)
    (d := 1 - 1189000492000985 / 2174001681001477) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : (1 : Rat) - (1 - 1189000492000985 / 2174001681001477) =
    1189000492000985 / 2174001681001477 := by decide +kernel
  rwa [e] at h

/-! ## Length four -/

/-- One term: exactly `1/2`. -/
theorem four_one {a : Rat} : Realizable 4 1 a ↔ a = 1 / 2 := one_term (by omega)

/-- The defining polynomial for two terms has the root `1/2`. -/
theorem four_factor (t : Rat) : 3 * t ^ 2 + 2 * t ^ 3 - 1 = (t + 1) ^ 2 * (2 * t - 1) := by grind

/-- Two terms: the unattained value is `4/7`. -/
theorem four_two : IsUnattainedSup 4 2 (4 / 7) := by
  have e : (1 : Rat) - 1 / (2 + ((4 - 1 : Nat) - 1 : Rat) * (1 / 2) / (4 - 1 : Nat)) = 4 / 7 := by
    decide +kernel
  refine ⟨fun a h => ?_, fun b hb => ?_⟩
  · have := two_term_upper (by omega) (s := 1 / 2) (by decide +kernel) (by decide +kernel) h
    rwa [e] at this
  · exact two_term_lower (by omega) (s := 1 / 2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rwa [e])

/-- Three terms: the unattained value is `2/3`. -/
theorem four_three : IsUnattainedSup 4 3 (2 / 3) := by
  have h := linear_range (k := 4) (m := 3) (by omega) (by omega) (by omega)
  have e : (1 : Rat) - 1 / ((3 : Nat) : Rat) = 2 / 3 := by decide +kernel
  rwa [e] at h

/-- Four or more terms: the unattained value is `3/4`. -/
theorem four_saturated {m : Nat} (hm : 4 ≤ m) : IsUnattainedSup 4 m (3 / 4) := by
  have h := saturated_range (k := 4) (by omega) hm
  have e : (1 : Rat) - 1 / ((4 : Nat) : Rat) = 3 / 4 := by decide +kernel
  rwa [e] at h

/-! ## Length five -/

/-- One term: exactly `1/2`. -/
theorem five_one {a : Rat} : Realizable 5 1 a ↔ a = 1 / 2 := one_term (by omega)

/-- The quartic whose root is the two-term value on the five-cycle. -/
def fiveQuartic (b : Rat) : Rat := 2021 * b ^ 4 - 2964 * b ^ 3 + 1374 * b ^ 2 - 148 * b - 27

/-- **Two terms on the five-cycle.** The value is the root of `fiveQuartic` above `1/2`. -/
theorem five_two_iff {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable 5 2 a ∧ b < a) ↔ fiveQuartic b < 0 := by
  refine (two_term_closed (by omega) hb hb1).trans ?_
  show (4 : Rat) ^ 4 * b * (2 * b - 1) ^ 3 < (4 - 1) ^ 3 * (1 - b) ^ 4 ↔ _
  unfold fiveQuartic
  constructor <;> intro h <;> grind

/-- The two-term value on the five-cycle to ten decimals. -/
theorem five_two_bracket : (∀ a, Realizable 5 2 a → a < 5868313646 / 10000000000) ∧
    ∃ a, Realizable 5 2 a ∧ 5868313645 / 10000000000 < a := by
  constructor
  · intro a h
    apply Classical.byContradiction
    intro hn
    by_cases he : a = 5868313646 / 10000000000
    · have ha1 : a < 1 := by rw [he]; decide +kernel
      have ha0 : 1 / 2 < a := by rw [he]; decide +kernel
      have h1 := (test_closed (by omega) ha1).1 (two_term_test (by omega) h ha0)
      rw [he] at h1
      exact absurd h1 (by decide +kernel)
    · have h1 := (five_two_iff (b := 5868313646 / 10000000000) (by decide +kernel)
        (by decide +kernel)).1 ⟨a, h, by grind⟩
      exact absurd h1 (by decide +kernel)
  · exact (five_two_iff (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)

/-- The defining polynomial for three terms on the five-cycle. -/
def fivePoly (s : Rat) : Rat := s ^ 6 + 3 * s ^ 3 + 3 * s

/-- The excess over three. At the root of `fivePoly s = 1` it equals
`(s² - 2 s³ - s⁵) / (1 + s³)`. -/
def fiveExcess (s : Rat) : Rat := s ^ 2 * (1 + 2 * s ^ 3) / 3

/-- The value for three terms on the five-cycle, as a function of the parameter. -/
def fiveValue (s : Rat) : Rat := 1 - 1 / (3 + fiveExcess s)

theorem fiveExcess_root {s : Rat} (hs : 0 < s) (h : fivePoly s = 1) :
    fiveExcess s = (s ^ 2 - 2 * s ^ 3 - s ^ 5) / (1 + s ^ 3) := by
  have h3 := pow_pos' hs 3
  have h4 : fiveExcess s * (1 + s ^ 3) = s ^ 2 - 2 * s ^ 3 - s ^ 5 := by
    unfold fiveExcess; unfold fivePoly at h; grind
  grind

/-- The value and slope of the comparison polynomial at `t = s²`, with a nonnegative remainder. -/
theorem five_expansion (s t : Rat) :
    3 * ((1 + t) * (3 * s * t - s ^ 3 + 2 * t ^ 3) -
      (t - fiveExcess s) * (1 + (3 * s * t - s ^ 3) + t ^ 3)) =
    (fivePoly s - 1) * (3 * (1 + 2 * s ^ 3) * t - s ^ 2 * (1 + 4 * s ^ 3)) +
      3 * ((t - s ^ 2) ^ 2 * ((t + s ^ 2) ^ 2 + 2 * s ^ 4 + (2 + fiveExcess s) * (t + 2 * s ^ 2))) := by
  unfold fiveExcess fivePoly; grind

/-- **The gain bound.** Every admissible pair for three terms on the five-cycle has gain at most
`fiveExcess s`, for each `s > 0` with `fivePoly s ≥ 1`. -/
theorem five_gain_le {s : Rat} (hs : 0 < s) (hp : 1 ≤ fivePoly s) {t : Rat} {ηs : List Rat}
    (hA : Adm 5 3 t ηs) : gain t ηs ≤ fiveExcess s := by
  obtain ⟨hlen, t0, t1, hη, hprod⟩ := hA
  match ηs, hlen with
  | [x, y], _ =>
  obtain ⟨x0, x1⟩ := hη x (by simp)
  obtain ⟨y0, y1⟩ := hη y (by simp)
  have hxy : x * y = t ^ 3 := by
    simp only [prod_cons, prod_nil] at hprod
    have : 5 - 3 + 1 = 3 := rfl
    rw [this] at hprod; grind
  have ht3 := pow_pos' t0 3
  have ht31 : t ^ 3 ≤ 1 := by
    have := pow_anti (Rat.le_of_lt t0) t1 (Nat.zero_le 3); simpa using this
  have hE : s ^ 2 ≤ 3 * fiveExcess s := by
    have := Rat.mul_nonneg (pow_nonneg' (Rat.le_of_lt hs) 2) (pow_nonneg' (Rat.le_of_lt hs) 3)
    unfold fiveExcess; grind
  have hE0 : 0 < fiveExcess s := by have := pow_pos' hs 2; grind
  -- the gain in terms of the sum of the two odds
  have hx' : 0 < 1 + x := by grind
  have hy' : 0 < 1 + y := by grind
  have hden : 0 < 1 + (x + y) + t ^ 3 := by grind
  have hg : gain t [x, y] * (1 + (x + y) + t ^ 3) =
      t * (1 + (x + y) + t ^ 3) - (1 + t) * ((x + y) + 2 * t ^ 3) := by
    have e1 : (x / (1 + x) + y / (1 + y)) * ((1 + x) * (1 + y)) = x + y + 2 * (x * y) := by grind
    have e2 : (1 + x) * (1 + y) = 1 + (x + y) + t ^ 3 := by grind
    unfold gain
    simp only [sum_cons, sum_nil]
    rw [← e2, ← hxy]
    have e3 : (t - (1 + t) * (x / (1 + x) + (y / (1 + y) + 0))) * ((1 + x) * (1 + y)) =
      t * ((1 + x) * (1 + y)) - (1 + t) * ((x / (1 + x) + y / (1 + y)) * ((1 + x) * (1 + y))) := by
      grind
    rw [e3, e1]
  have hgt : gain t [x, y] ≤ t := by
    have := Rat.mul_nonneg (a := 1 + t) (b := (x + y) + 2 * t ^ 3) (by grind) (by grind)
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (a := gain t [x, y] - t) (by grind) hden
    grind
  by_cases hte : t ≤ fiveExcess s
  · grind
  -- the tangent bound for the sum of the two odds
  have hsum : 3 * s * t - s ^ 3 ≤ x + y := by
    have h1 : 0 ≤ (x + y) * (x + y) - 4 * t ^ 3 := by
      have := sq_nonneg' (x - y); grind
    have h2 : 4 * t ^ 3 - (3 * s * t - s ^ 3) * (3 * s * t - s ^ 3) =
        (t - s ^ 2) * (t - s ^ 2) * (4 * t - s ^ 2) := by grind
    have h3 := Rat.mul_nonneg (sq_nonneg' (t - s ^ 2)) (b := 4 * t - s ^ 2) (by grind)
    apply Classical.byContradiction
    intro hn
    have h4 := Rat.mul_pos (a := 3 * s * t - s ^ 3 - (x + y)) (b := 3 * s * t - s ^ 3 + (x + y))
      (by grind) (by grind)
    grind
  have hF : 0 ≤ (1 + t) * (3 * s * t - s ^ 3 + 2 * t ^ 3) -
      (t - fiveExcess s) * (1 + (3 * s * t - s ^ 3) + t ^ 3) := by
    have e := five_expansion s t
    have hs3 := pow_pos' hs 3
    have p1 : 0 ≤ 3 * (1 + 2 * s ^ 3) * t - s ^ 2 * (1 + 4 * s ^ 3) := by
      have q1 := Rat.mul_nonneg (a := 1 + 2 * s ^ 3) (b := t - fiveExcess s) (by grind) (by grind)
      have q2 := Rat.mul_nonneg (pow_nonneg' (Rat.le_of_lt hs) 2)
        (Rat.mul_nonneg (Rat.le_of_lt hs3) (Rat.le_of_lt hs3))
      unfold fiveExcess at q1; grind
    have p2 := Rat.mul_nonneg (a := fivePoly s - 1) (by grind) p1
    have p3 : 0 ≤ (t - s ^ 2) ^ 2 * ((t + s ^ 2) ^ 2 + 2 * s ^ 4 +
        (2 + fiveExcess s) * (t + 2 * s ^ 2)) := by
      have r1 := pow_pos' hs 2
      have r2 := pow_pos' hs 4
      have r3 := Rat.mul_pos (a := 2 + fiveExcess s) (b := t + 2 * s ^ 2) (by grind) (by grind)
      have r4 := sq_nonneg' (t + s ^ 2)
      have r5 := sq_nonneg' (t - s ^ 2)
      have := Rat.mul_nonneg r5 (b := (t + s ^ 2) ^ 2 + 2 * s ^ 4 +
        (2 + fiveExcess s) * (t + 2 * s ^ 2)) (by grind)
      grind
    grind
  -- raising the sum of the odds only lowers the gain
  have hmono := Rat.mul_nonneg (a := x + y - (3 * s * t - s ^ 3)) (b := 1 + fiveExcess s)
    (by grind) (by grind)
  apply Classical.byContradiction
  intro hn
  have hlast := Rat.mul_pos (a := gain t [x, y] - fiveExcess s) (by grind) hden
  grind

/-- **Three terms on the five-cycle, upper half.** -/
theorem five_three_upper {s : Rat} (hs : 0 < s) (hp : 1 ≤ fivePoly s) {a : Rat}
    (h : Realizable 5 3 a) : a < fiveValue s := by
  have hE0 : 0 < fiveExcess s := by
    have := pow_pos' hs 2
    have := Rat.mul_pos (pow_pos' hs 2) (pow_pos' hs 3)
    unfold fiveExcess; grind
  exact upper_law (k := 5) (m := 3) (by omega) (by omega) (by omega) hE0
    (fun t ηs hA => five_gain_le hs hp hA) h

/-- **Three terms on the five-cycle, lower half.** -/
theorem five_three_lower {s : Rat} (hs : 0 < s) (hs1 : s ≤ 1) (hp : fivePoly s ≤ 1) {b : Rat}
    (hb : b < fiveValue s) : ∃ a, Realizable 5 3 a ∧ b < a := by
  have h2 := pow_pos' hs 2
  have h3 := pow_pos' hs 3
  have h31 : s ^ 3 ≤ 1 := by
    have := pow_anti (Rat.le_of_lt hs) hs1 (Nat.zero_le 3); simpa using this
  have h21 : s ^ 2 ≤ 1 := by
    have := pow_anti (Rat.le_of_lt hs) hs1 (Nat.zero_le 2); simpa using this
  have hA : Adm 5 3 (s ^ 2) [s ^ 3, s ^ 3] := by
    refine ⟨rfl, h2, h21, fun η hη => ?_, ?_⟩
    · simp at hη; subst hη; exact ⟨h3, h31⟩
    · simp only [prod_cons, prod_nil, show 5 - 3 + 1 = 3 from rfl]; grind
  have hle : fiveExcess s ≤ gain (s ^ 2) [s ^ 3, s ^ 3] := by
    have e : gain (s ^ 2) [s ^ 3, s ^ 3] * (1 + s ^ 3) = s ^ 2 - 2 * s ^ 3 - s ^ 5 := by
      unfold gain; simp only [sum_cons, sum_nil]; grind
    have e2 : 3 * (s ^ 2 - 2 * s ^ 3 - s ^ 5 - fiveExcess s * (1 + s ^ 3)) =
        2 * (s ^ 2 * (1 - fivePoly s)) := by unfold fiveExcess fivePoly; grind
    have e3 := Rat.mul_nonneg (Rat.le_of_lt h2) (b := 1 - fivePoly s) (by grind)
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (a := fiveExcess s - gain (s ^ 2) [s ^ 3, s ^ 3]) (b := 1 + s ^ 3)
      (by grind) (by grind)
    grind
  have hE0 : 0 < fiveExcess s := by
    have := Rat.mul_pos h2 h3
    unfold fiveExcess; grind
  refine lower_law (k := 5) (m := 3) (by omega) (by omega) (by omega) hA ?_
  unfold fiveValue at hb
  have h3c : ((3 : Nat) : Rat) = 3 := rfl
  rw [h3c]
  generalize fiveExcess s = c at *
  generalize gain (s ^ 2) [s ^ 3, s ^ 3] = g at *
  have : 1 / (3 + g) ≤ 1 / (3 + c) := by
    rw [div_le_iff' (by grind)]
    have e : 1 / (3 + c) * (3 + g) = (3 + g) / (3 + c) := by grind
    rw [e, le_div_iff' (by grind)]; grind
  grind

theorem fivePoly_mono {s t : Rat} (hs : 0 ≤ s) (h : s ≤ t) : fivePoly s ≤ fivePoly t := by
  have := pow_le_pow' hs h 6
  have := pow_le_pow' hs h 3
  unfold fivePoly; grind

/-- The value changes by at most four times the change of the parameter. -/
theorem fiveValue_step {s δ : Rat} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (h1 : s + δ ≤ 1) :
    fiveValue (s + δ) ≤ fiveValue s + 4 * δ := by
  have q1 := pow_step hs hδ h1 2
  have q2 := pow_step hs hδ h1 5
  have c2 : ((2 : Nat) : Rat) = 2 := rfl
  have c5 : ((5 : Nat) : Rat) = 5 := rfl
  rw [c2] at q1; rw [c5] at q2
  have hx0 : 0 ≤ fiveExcess s := by
    have := pow_nonneg' hs 2; have := pow_nonneg' hs 5; unfold fiveExcess; grind
  have hy0 : 0 ≤ fiveExcess (s + δ) := by
    have := pow_nonneg' (a := s + δ) (by grind) 2
    have := pow_nonneg' (a := s + δ) (by grind) 5; unfold fiveExcess; grind
  have hxy : fiveExcess (s + δ) ≤ fiveExcess s + 4 * δ := by unfold fiveExcess; grind
  unfold fiveValue
  generalize fiveExcess s = x at *
  generalize fiveExcess (s + δ) = y at *
  have hp := Rat.mul_pos (a := 3 + x) (b := 3 + y) (by grind) (by grind)
  have e : 1 / (3 + x) - 1 / (3 + y) = (y - x) / ((3 + x) * (3 + y)) := by grind
  have : (y - x) / ((3 + x) * (3 + y)) ≤ 4 * δ := by
    rw [div_le_iff' hp]
    have := Rat.mul_nonneg hδ (b := (3 + x) * (3 + y) - 1) (by
      have := Rat.mul_nonneg hx0 hy0; grind)
    grind
  grind

/-- **Three terms on the five-cycle, exact criterion.** Some three-term mixture passes `b` exactly
when `b < fiveValue s` for some `s` in `(0, 1]` with `fivePoly s ≤ 1`. As `fiveValue` and `fivePoly`
increase, the value is `1 - 1 / (3 + s² (1 + 2 s³) / 3)` at the root of `s⁶ + 3 s³ + 3 s = 1`. -/
theorem five_three_iff {b : Rat} : (∃ a, Realizable 5 3 a ∧ b < a) ↔
    ∃ s, 0 < s ∧ s ≤ 1 ∧ fivePoly s ≤ 1 ∧ b < fiveValue s := by
  refine ⟨fun ⟨a, ha, hba⟩ => ?_, fun ⟨s, h0, h1, hp, hb⟩ => five_three_lower h0 h1 hp hb⟩
  -- a grid of mesh below `(a - b) / 4`
  have hd : 0 < a - b := by grind
  obtain ⟨M, hM5, hM⟩ : ∃ M : Nat, 5 ≤ M ∧ 4 / (M : Rat) < a - b := by
    refine ⟨5 * (a - b).den, by have := (a - b).den_pos; omega, ?_⟩
    have hden : (0 : Rat) < (a - b).den := by exact_mod_cast (a - b).den_pos
    have hnum : (1 : Rat) ≤ (a - b).num := by
      have h1 : 0 < (a - b).num := by simpa using (Rat.lt_iff 0 (a - b)).1 hd
      exact_mod_cast h1
    have e := Rat.mkRat_self (a - b)
    rw [Rat.mkRat_eq_div] at e
    have hc : ((5 * (a - b).den : Nat) : Rat) = 5 * ((a - b).den : Rat) := by push_cast; rfl
    rw [hc, div_lt_iff' (by grind)]
    generalize ((a - b).den : Rat) = D at *
    generalize ((a - b).num : Rat) = T at *
    rw [← e]
    have : T / D * (5 * D) = 5 * T := by grind
    rw [this]; grind
  have hM0 : (5 : Rat) ≤ M := by exact_mod_cast hM5
  have hδ : 0 < 1 / (M : Rat) := div_pos' (by decide) (by grind)
  -- the last grid point with `fivePoly ≤ 1`
  have cross : ∀ n : Nat, 1 ≤ fivePoly ((n : Rat) * (1 / M)) →
      ∃ i : Nat, i < n ∧ fivePoly ((i : Rat) * (1 / M)) ≤ 1 ∧
        1 ≤ fivePoly (((i : Rat) + 1) * (1 / M)) := by
    intro n
    induction n with
    | zero =>
      intro h
      have e : ((0 : Nat) : Rat) * (1 / M) = 0 := by simp
      rw [e] at h; exact absurd h (by decide +kernel)
    | succ n ih =>
      intro h
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by push_cast; rfl
      by_cases hn : 1 ≤ fivePoly ((n : Rat) * (1 / M))
      · obtain ⟨i, h1, h2⟩ := ih hn; exact ⟨i, by omega, h2⟩
      · exact ⟨n, by omega, by grind, by rwa [hc] at h⟩
  obtain ⟨i, hi, hlo, hhi⟩ := cross M (by
    have e : (M : Rat) * (1 / M) = 1 := by grind
    rw [e]; decide +kernel)
  have hiM : (i : Rat) + 1 ≤ M := by exact_mod_cast (show i + 1 ≤ M by omega)
  have hi0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  have hipos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exfalso
      subst h
      have e : (((0 : Nat) : Rat) + 1) * (1 / M) = 1 / M := by simp; grind
      rw [e] at hhi
      have h5 : 1 / (M : Rat) ≤ 1 / 5 := by rw [div_le_iff' (by grind)]; grind
      have := fivePoly_mono (Rat.le_of_lt hδ) h5
      have h6 : fivePoly (1 / 5) < 1 := by decide +kernel
      grind
    · exact h
  have hi1 : (1 : Rat) ≤ i := by exact_mod_cast hipos
  have hs : 0 < (i : Rat) * (1 / M) := Rat.mul_pos (by grind) hδ
  have hs1 : (i : Rat) * (1 / M) + 1 / M ≤ 1 := by
    have := Rat.mul_nonneg (sub_nonneg' hiM) (Rat.le_of_lt hδ)
    have e : (M : Rat) * (1 / M) = 1 := by grind
    grind
  have e : ((i : Rat) + 1) * (1 / M) = (i : Rat) * (1 / M) + 1 / M := by grind
  rw [e] at hhi
  refine ⟨_, hs, by grind, hlo, ?_⟩
  have h1 := five_three_upper (s := (i : Rat) * (1 / M) + 1 / M) (by grind) hhi ha
  have h2 := fiveValue_step (Rat.le_of_lt hs) (Rat.le_of_lt hδ) hs1
  have e4 : 4 * (1 / (M : Rat)) = 4 / M := by grind
  rw [e4] at h2
  grind

/-- The three-term value on the five-cycle to ten decimals. -/
theorem five_three_bracket : (∀ a, Realizable 5 3 a → a < 6702621630 / 10000000000) ∧
    ∃ a, Realizable 5 3 a ∧ 6702621629 / 10000000000 < a := by
  constructor
  · intro a h
    have h1 := five_three_upper (s := 609520876653 / 2000000000000) (by decide +kernel)
      (by decide +kernel) h
    have h2 : fiveValue (609520876653 / 2000000000000) < 6702621630 / 10000000000 := by
      decide +kernel
    grind
  · exact five_three_lower (s := 95237636977 / 312500000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Four terms: the unattained value is `3/4`. -/
theorem five_four : IsUnattainedSup 5 4 (3 / 4) := by
  have h := linear_range (k := 5) (m := 4) (by omega) (by omega) (by omega)
  have e : (1 : Rat) - 1 / ((4 : Nat) : Rat) = 3 / 4 := by decide +kernel
  rwa [e] at h

/-- Five or more terms: the unattained value is `4/5`. -/
theorem five_saturated {m : Nat} (hm : 5 ≤ m) : IsUnattainedSup 5 m (4 / 5) := by
  have h := saturated_range (k := 5) (by omega) hm
  have e : (1 : Rat) - 1 / ((5 : Nat) : Rat) = 4 / 5 := by decide +kernel
  rwa [e] at h

end RevPolytope
