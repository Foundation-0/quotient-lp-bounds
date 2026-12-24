import ScaledCreditCoupling.FinSum

/-!
# Total variation under multiplicative changes of weights, and maximal coupling

Two positive weight vectors `w` and `v` are normalized to distributions. Their spread is at most
`s` when no two of the ratios `v i / w i` differ by a factor above `s`. The total variation `t`
then satisfies `(1 + t)^2 <= s (1 - t)^2`, and every rational `t` in `[0, 1)` that satisfies this
occurs. If every weight changes by a factor between `1 / r` and `r`, the spread is at most `r^2`
and the bound becomes `t <= (r - 1) / (r + 1)`.
-/

namespace ScaledCreditCoupling

/-! ## Algebra with two outcomes -/

theorem den_pos {s p : Rat} (hs : 1 ≤ s) (hp : 0 ≤ p) : 0 < s * p + (1 - p) := by
  have : 0 ≤ (s - 1) * p := Rat.mul_nonneg (by grind) hp
  grind

theorem one_le_sq {r : Rat} (hr : 1 ≤ r) : 1 ≤ r * r := by
  have := Rat.mul_le_mul_of_nonneg_left hr (c := r) (by grind)
  grind

/-- The exact gap. The right side is a square times a factor that is not negative. -/
theorem gap_identity {r p : Rat} (hr : 1 ≤ r) (hp : 0 ≤ p) :
    (r - 1) / (r + 1) - (r * r * p / (r * r * p + (1 - p)) - p) =
      (r - 1) * (((r + 1) * p - 1) * ((r + 1) * p - 1)) /
        ((r + 1) * (r * r * p + (1 - p))) := by
  have h1 : r + 1 ≠ 0 := by grind
  have h2 : r * r * p + (1 - p) ≠ 0 := by have := den_pos (one_le_sq hr) hp; grind
  have h3 : (r + 1) * (r * r * p + (1 - p)) ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.1 h with h | h <;> contradiction
  generalize hd : r * r * p + (1 - p) = d at h2 h3 ⊢
  have e1 : (r - 1) / (r + 1) * ((r + 1) * d) = (r - 1) * d := by grind
  have e2 : r * r * p / d * ((r + 1) * d) = r * r * p * (r + 1) := by grind
  have e3 : ((r - 1) / (r + 1) - (r * r * p / d - p)) * ((r + 1) * d) =
      (r - 1) * (((r + 1) * p - 1) * ((r + 1) * p - 1)) := by
    rw [show ((r - 1) / (r + 1) - (r * r * p / d - p)) * ((r + 1) * d) =
      (r - 1) / (r + 1) * ((r + 1) * d) - r * r * p / d * ((r + 1) * d) +
        p * ((r + 1) * d) by grind, e1, e2, ← hd]
    grind
  rw [← e3, Rat.mul_div_cancel h3]

theorem gap_den_pos {r p : Rat} (hr : 1 ≤ r) (hp : 0 ≤ p) :
    0 < (r + 1) * (r * r * p + (1 - p)) :=
  Rat.mul_pos (by grind) (den_pos (one_le_sq hr) hp)

/-- Raising the odds of `p` by the factor `r^2` raises `p` by at most `(r - 1) / (r + 1)`. -/
theorem two_point_bound {r p : Rat} (hr : 1 ≤ r) (hp : 0 ≤ p) :
    r * r * p / (r * r * p + (1 - p)) - p ≤ (r - 1) / (r + 1) := by
  have h1 := gap_identity hr hp
  have h2 : 0 ≤ (r - 1) * (((r + 1) * p - 1) * ((r + 1) * p - 1)) /
      ((r + 1) * (r * r * p + (1 - p))) := by
    rw [le_div_iff_mul_le (gap_den_pos hr hp), Rat.zero_mul]
    exact Rat.mul_nonneg (by grind) (sq_nonneg _)
  rw [← h1] at h2
  grind

/-- For `r > 1` equality holds at `p = 1 / (r + 1)` and nowhere else. -/
theorem two_point_eq_iff {r p : Rat} (hr : 1 < r) (hp : 0 ≤ p) :
    r * r * p / (r * r * p + (1 - p)) - p = (r - 1) / (r + 1) ↔ p = 1 / (r + 1) := by
  have h1 := gap_identity (Rat.le_of_lt hr) hp
  have h2 := gap_den_pos (Rat.le_of_lt hr) hp
  have h3 : r + 1 ≠ 0 := by grind
  constructor
  · intro h
    rw [h, Rat.sub_self] at h1
    have h4 : (r - 1) * (((r + 1) * p - 1) * ((r + 1) * p - 1)) = 0 := by
      have := Rat.div_mul_cancel (a := (r - 1) * (((r + 1) * p - 1) * ((r + 1) * p - 1)))
        (b := (r + 1) * (r * r * p + (1 - p))) (by grind)
      rw [← h1] at this
      grind
    rcases Rat.mul_eq_zero.1 h4 with h5 | h5
    · grind
    · have := sq_eq_zero h5
      grind
  · intro h
    have h4 : (r + 1) * p - 1 = 0 := by subst h; grind
    rw [h4] at h1
    simp only [Rat.zero_mul, Rat.mul_zero, Rat.div_def] at h1 ⊢
    grind

/-- With the single factor `r`, the rise at `p = 1 / (r + 1)` is only half of the bound. -/
theorem two_point_single_value {r : Rat} (hr : 1 ≤ r) :
    r * (1 / (r + 1)) / (r * (1 / (r + 1)) + (1 - 1 / (r + 1))) - 1 / (r + 1) =
      (r - 1) / (r + 1) / 2 := by
  have h1 : r + 1 ≠ 0 := by grind
  have h2 : r * (1 / (r + 1)) + (1 - 1 / (r + 1)) = 2 * (r * (1 / (r + 1))) := by grind
  have h3 : r * (1 / (r + 1)) ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.1 h with h | h <;> grind
  rw [h2]
  generalize hx : r * (1 / (r + 1)) = x at h3
  have h4 : x / (2 * x) = 1 / 2 := by
    have : 2 * x ≠ 0 := by grind
    grind
  rw [h4]
  grind

/-- The region of pairs of a spread `s` and a total variation `t`. -/
def Allowed (s t : Rat) : Prop := (1 + t) * (1 + t) ≤ s * ((1 - t) * (1 - t))

/-- If the odds of `a` are at most `s` times the odds of `b`, then `a - b` is allowed for `s`. The
proof uses `4 b (1 - a) <= (1 - (a - b))^2`, which is again a square. -/
theorem allowed_of_odds {a b s : Rat} (hs : 1 ≤ s) (hb : 0 ≤ b) (ha : a ≤ 1) (hab : b ≤ a)
    (h : a * (1 - b) ≤ s * (b * (1 - a))) : Allowed s (a - b) := by
  unfold Allowed
  have hy : 0 ≤ b * (1 - a) := Rat.mul_nonneg hb (by grind)
  have hx : a * (1 - b) = b * (1 - a) + (a - b) := by grind
  have h4 : 4 * (b * (1 - a)) ≤ (1 - (a - b)) * (1 - (a - b)) := by
    have := sq_nonneg (1 - a - b)
    grind
  rw [hx] at h
  have ht : 0 ≤ a - b := by grind
  generalize b * (1 - a) = y at *
  generalize a - b = t at *
  have h0 := sq_nonneg (1 - t)
  by_cases hy0 : y = 0
  · subst hy0
    have : t = 0 := by grind
    subst this
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_right h4 ht
    have h2 := Rat.mul_le_mul_of_nonneg_right h h0
    refine Rat.le_of_mul_le_mul_left (c := y) ?_ (by grind)
    grind

theorem le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have h1 : 0 < (x - y) * (x + y) := Rat.mul_pos (by grind) (by grind)
  grind

/-- For a square spread `r^2` the allowed values are those up to `(r - 1) / (r + 1)`. -/
theorem allowed_sq_iff {r t : Rat} (hr : 1 ≤ r) (h0 : 0 ≤ t) (h1 : t < 1) :
    Allowed (r * r) t ↔ t ≤ (r - 1) / (r + 1) := by
  rw [le_div_iff_mul_le (by grind)]
  unfold Allowed
  have h2 : 0 ≤ r * (1 - t) := Rat.mul_nonneg (by grind) (by grind)
  constructor
  · intro h
    have := le_of_sq_le (x := 1 + t) h2 (by grind)
    grind
  · intro h
    have h3 : 1 + t ≤ r * (1 - t) := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_left h3 (c := 1 + t) (by grind)
    have h5 := Rat.mul_le_mul_of_nonneg_right h3 h2
    grind

/-- For the spread `s` itself, `(s - 1) / (s + 1)` is a bound, and for `s > 1` a strict one. -/
theorem lt_of_allowed {s t : Rat} (hs : 1 < s) (h0 : 0 ≤ t) (h1 : t < 1) (h : Allowed s t) :
    t < (s - 1) / (s + 1) := by
  rw [Rat.lt_div_iff (by grind)]
  unfold Allowed at h
  apply Classical.byContradiction
  intro hn
  have h3 : s * (1 - t) ≤ 1 + t := by grind
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 (c := 1 - t) (by grind)
  have h5 : (1 + t) * (1 + t) ≤ (1 + t) * (1 - t) := by grind
  have h6 := Rat.le_of_mul_le_mul_left h5 (by grind)
  have h7 : t = 0 := by grind
  subst h7
  grind

/-- The same bound with the single factor `r`, for the statement with odds. It is never reached
when `r > 1`. -/
theorem two_point_single_lt {r p : Rat} (hr : 1 < r) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    r * p / (r * p + (1 - p)) - p < (r - 1) / (r + 1) := by
  have hd := den_pos (Rat.le_of_lt hr) hp
  have h1 : 0 ≤ (r - 1) * (p * (1 - p)) :=
    Rat.mul_nonneg (by grind) (Rat.mul_nonneg hp (by grind))
  have e : r * p / (r * p + (1 - p)) * (r * p + (1 - p)) = r * p := Rat.div_mul_cancel (by grind)
  have h2 : r * p / (r * p + (1 - p)) ≤ 1 := by rw [div_le_iff_le_mul hd]; grind
  have h3 : p ≤ r * p / (r * p + (1 - p)) := by rw [le_div_iff_mul_le hd]; grind
  generalize r * p / (r * p + (1 - p)) = a at *
  by_cases h4 : a - p < 1
  · exact lt_of_allowed hr (by grind) h4
      (allowed_of_odds (Rat.le_of_lt hr) hp h2 h3 (by grind))
  · have h5 : a = 1 := by grind
    have h6 : p = 0 := by grind
    subst h6 h5
    grind

/-! ## Finite distributions -/

variable {n : Nat}

/-- Total variation: half the sum of the absolute differences. -/
def tv (p q : Fin n → Rat) : Rat := sum (fun i => (p i - q i).abs) / 2

/-- The weights divided by their sum. -/
def normalize (w : Fin n → Rat) : Fin n → Rat := fun i => w i / sum w

theorem abs_cases (x : Rat) : 0 ≤ x ∧ x.abs = x ∨ x ≤ 0 ∧ x.abs = -x := by
  by_cases h : 0 ≤ x
  · exact .inl ⟨h, Rat.abs_of_nonneg h⟩
  · exact .inr ⟨by grind, Rat.abs_of_nonpos (by grind)⟩

theorem sum_normalize {w : Fin n → Rat} (hw : 0 < sum w) : sum (normalize w) = 1 := by
  have h := sum_div (sum w) w
  unfold normalize
  rw [h]
  grind

/-- The sum over the places where `q` is at least `p`. -/
def upper (p q f : Fin n → Rat) : Rat := sum fun i => if p i ≤ q i then f i else 0

/-- For equal totals, total variation is the gain on the places where `q` is at least `p`. -/
theorem tv_eq_upper {p q : Fin n → Rat} (h : sum p = sum q) :
    tv p q = upper p q q - upper p q p := by
  have e : sum (fun i => (p i - q i).abs) =
      sum fun i => 2 * ((if p i ≤ q i then q i else 0) - (if p i ≤ q i then p i else 0)) +
        (p i - q i) := sum_congr fun i => by
    rcases abs_cases (p i - q i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split <;> grind
  unfold tv upper
  rw [e, sum_add, ← mul_sum, sum_sub, sum_sub, h]
  grind

/-- For equal totals, total variation is the sum of the positive parts of `q - p`. -/
theorem tv_eq_excess {p q : Fin n → Rat} (h : sum p = sum q) :
    tv p q = sum fun i => max 0 (q i - p i) := by
  rw [tv_eq_upper h, upper, upper, ← sum_sub]
  exact sum_congr fun i => by grind

theorem tv_nonneg (p q : Fin n → Rat) : 0 ≤ tv p q := by
  unfold tv
  have := sum_nonneg fun i => Rat.abs_nonneg (x := p i - q i)
  grind

/-- No two ratios `v i / w i` differ by a factor above `s`. -/
def SpreadLE (s : Rat) (w v : Fin n → Rat) : Prop := ∀ i j, v i * w j ≤ s * (w i * v j)

/-- Total variation of the normalized weights stays in the allowed region of the spread. -/
theorem tv_allowed (hn : 0 < n) {s : Rat} (hs : 1 ≤ s) {w v : Fin n → Rat} (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) (h : SpreadLE s w v) : Allowed s (tv (normalize w) (normalize v)) := by
  have hW := sum_pos hn hw
  have hV := sum_pos hn hv
  have p1 := sum_normalize hW
  have q1 := sum_normalize hV
  have hp : ∀ i, 0 < normalize w i := fun i => by
    unfold normalize; rw [Rat.lt_div_iff hW]; grind
  have hq : ∀ i, 0 < normalize v i := fun i => by
    unfold normalize; rw [Rat.lt_div_iff hV]; grind
  have hodds : ∀ i j, normalize v i * normalize w j ≤ s * (normalize w i * normalize v j) := by
    intro i j
    have h1 := h i j
    have h2 : 0 < sum w * sum v := Rat.mul_pos hW hV
    refine Rat.le_of_mul_le_mul_right (c := sum w * sum v) ?_ h2
    unfold normalize
    have e1 := Rat.div_mul_cancel (a := v i) (b := sum v) (by grind)
    have e2 := Rat.div_mul_cancel (a := w j) (b := sum w) (by grind)
    have e3 := Rat.div_mul_cancel (a := w i) (b := sum w) (by grind)
    have e4 := Rat.div_mul_cancel (a := v j) (b := sum v) (by grind)
    generalize v i / sum v = x1 at *
    generalize w j / sum w = x2 at *
    generalize w i / sum w = x3 at *
    generalize v j / sum v = x4 at *
    rw [← e1, ← e2, ← e3, ← e4] at h1
    grind
  generalize normalize w = p at *
  generalize normalize v = q at *
  rw [tv_eq_upper (by grind)]
  have low : ∀ f : Fin n → Rat, sum f - upper p q f = sum fun i => if p i ≤ q i then 0 else f i :=
    fun f => by
      rw [upper, ← sum_sub]
      exact sum_congr fun i => by split <;> grind
  have l1 := low p
  have l2 := low q
  rw [p1] at l1
  rw [q1] at l2
  refine allowed_of_odds hs ?_ ?_ ?_ ?_
  · exact sum_nonneg fun i => by split <;> grind
  · have : 0 ≤ 1 - upper p q q := by
      rw [l2]; exact sum_nonneg fun i => by split <;> grind
    grind
  · exact sum_le_sum fun i => by split <;> grind
  · rw [l1, l2]
    refine sum_mul_sum_le fun i j => ?_
    have := hodds i j
    split <;> split <;> grind

theorem tv_lt_one (hn : 0 < n) {s : Rat} (hs : 1 ≤ s) {w v : Fin n → Rat} (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) (h : SpreadLE s w v) : tv (normalize w) (normalize v) < 1 := by
  have h1 := tv_allowed hn hs hw hv h
  have h2 := tv_nonneg (normalize w) (normalize v)
  have p1 := sum_normalize (sum_pos hn hw)
  have q1 := sum_normalize (sum_pos hn hv)
  have hle : tv (normalize w) (normalize v) ≤ 1 := by
    rw [tv_eq_excess (by grind), ← q1]
    refine sum_le_sum fun i => ?_
    have a1 : 0 ≤ normalize w i := by
      unfold normalize; rw [le_div_iff_mul_le (sum_pos hn hw)]; have := hw i; grind
    have a2 : 0 ≤ normalize v i := by
      unfold normalize; rw [le_div_iff_mul_le (sum_pos hn hv)]; have := hv i; grind
    grind
  unfold Allowed at h1
  generalize tv (normalize w) (normalize v) = t at *
  by_cases h3 : t = 1
  · subst h3; grind
  · grind

/-! ## The three hypotheses and their exact ranges -/

/-- Every weight changes by a factor between `1 / r` and `r`. -/
def TwoSided (r : Rat) (w v : Fin n → Rat) : Prop := ∀ i, w i / r ≤ v i ∧ v i ≤ r * w i

/-- Every weight changes by a factor between `1` and `s`. -/
def OneSided (s : Rat) (w v : Fin n → Rat) : Prop := ∀ i, w i ≤ v i ∧ v i ≤ s * w i

theorem TwoSided.spread {r : Rat} (hr : 1 ≤ r) {w v : Fin n → Rat} (hw : ∀ i, 0 < w i)
    (h : TwoSided r w v) : SpreadLE (r * r) w v := by
  intro i j
  have h1 := (h i).2
  have h2 := (h j).1
  rw [div_le_iff_le_mul (by grind)] at h2
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (hw j))
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (c := r * w i)
    (Rat.mul_nonneg (by grind) (Rat.le_of_lt (hw i)))
  grind

theorem OneSided.spread {s : Rat} (hs : 1 ≤ s) {w v : Fin n → Rat} (hw : ∀ i, 0 < w i)
    (h : OneSided s w v) : SpreadLE s w v := by
  intro i j
  have h3 := Rat.mul_le_mul_of_nonneg_right (h i).2 (Rat.le_of_lt (hw j))
  have h4 := Rat.mul_le_mul_of_nonneg_left (h j).1 (c := s * w i)
    (Rat.mul_nonneg (by grind) (Rat.le_of_lt (hw i)))
  grind

/-- **Two-sided theorem.** If `w i / r <= v i <= r w i` for every `i`, the total variation is at
most `(r - 1) / (r + 1)`. -/
theorem tv_two_sided (hn : 0 < n) {r : Rat} (hr : 1 ≤ r) {w v : Fin n → Rat}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (h : TwoSided r w v) :
    tv (normalize w) (normalize v) ≤ (r - 1) / (r + 1) :=
  (allowed_sq_iff hr (tv_nonneg _ _) (tv_lt_one hn (one_le_sq hr) hw hv (h.spread hr hw))).1
    (tv_allowed hn (one_le_sq hr) hw hv (h.spread hr hw))

/-- A vector with two entries. -/
def pair (a b : Rat) : Fin 2 → Rat := fun i => if i = 0 then a else b

theorem forall_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1

theorem sum_pair (a b : Rat) : sum (pair a b) = a + b := by
  simp [sum, pair, Rat.zero_add]

theorem tv_two (p q : Fin 2 → Rat) :
    tv p q = ((p 0 - q 0).abs + (p 1 - q 1).abs) / 2 := by
  simp [tv, sum, Rat.zero_add]

/-- Exchanging the weights `1 - t` and `1 + t` gives total variation exactly `t`. -/
theorem tv_swap {t : Rat} (h0 : 0 ≤ t) :
    tv (normalize (pair (1 - t) (1 + t))) (normalize (pair (1 + t) (1 - t))) = t := by
  rw [tv_two]
  simp only [normalize, sum_pair]
  simp only [pair, ite_true, show ((1 : Fin 2) = 0) = False by simp, ite_false]
  rw [show 1 - t + (1 + t) = 2 by grind, show 1 + t + (1 - t) = 2 by grind,
    Rat.abs_of_nonpos (by grind), Rat.abs_of_nonneg (by grind)]
  grind

/-- Exact range for the two-sided hypothesis. -/
theorem two_sided_range {r t : Rat} (hr : 1 ≤ r) :
    (∃ (n : Nat) (w v : Fin n → Rat), 0 < n ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      TwoSided r w v ∧ tv (normalize w) (normalize v) = t) ↔
      0 ≤ t ∧ t ≤ (r - 1) / (r + 1) := by
  constructor
  · rintro ⟨n, w, v, hn, hw, hv, h, rfl⟩
    exact ⟨tv_nonneg _ _, tv_two_sided hn hr hw hv h⟩
  · rintro ⟨h0, h1⟩
    rw [le_div_iff_mul_le (by grind)] at h1
    have h2 : 1 + t ≤ r * (1 - t) := by grind
    have h3 : t < 1 := by
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (a := r) (b := t - 1) (by grind) (by grind)
      grind
    have h4 : 0 ≤ (r - 1) * (1 + t) := Rat.mul_nonneg (by grind) (by grind)
    refine ⟨2, pair (1 - t) (1 + t), pair (1 + t) (1 - t), by omega,
      forall_two ?_ ?_, forall_two ?_ ?_, forall_two ⟨?_, ?_⟩ ⟨?_, ?_⟩, tv_swap h0⟩ <;>
      simp only [pair, ite_true, show ((1 : Fin 2) = 0) = False by simp, ite_false] <;>
      (try rw [div_le_iff_le_mul (by grind)]) <;> grind

/-- **One-sided theorem.** If `w i <= v i <= s w i` for every `i`, then the total variation `t`
satisfies `(1 + t)^2 <= s (1 - t)^2`, and every such `t` in `[0, 1)` occurs. -/
theorem one_sided_range {s t : Rat} (hs : 1 ≤ s) :
    (∃ (n : Nat) (w v : Fin n → Rat), 0 < n ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      OneSided s w v ∧ tv (normalize w) (normalize v) = t) ↔
      0 ≤ t ∧ t < 1 ∧ Allowed s t := by
  constructor
  · rintro ⟨n, w, v, hn, hw, hv, h, rfl⟩
    exact ⟨tv_nonneg _ _, tv_lt_one hn hs hw hv (h.spread hs hw),
      tv_allowed hn hs hw hv (h.spread hs hw)⟩
  · rintro ⟨h0, h1, h2⟩
    have a1 : 0 < (1 - t) * (1 - t) := Rat.mul_pos (by grind) (by grind)
    have a2 : 0 < (1 + t) * (1 - t) := Rat.mul_pos (by grind) (by grind)
    have a3 : 0 < (1 + t) * (1 + t) := Rat.mul_pos (by grind) (by grind)
    have a4 : 0 ≤ (s - 1) * ((1 + t) * (1 - t)) := Rat.mul_nonneg (by grind) (by grind)
    unfold Allowed at h2
    have scale : ∀ c a b : Rat, c ≠ 0 → a + b ≠ 0 →
        normalize (pair (c * a) (c * b)) = normalize (pair a b) := by
      intro c a b hc hab
      have : c * a + c * b ≠ 0 := by
        intro h
        rcases Rat.mul_eq_zero.1 (show c * (a + b) = 0 by grind) with h | h <;> contradiction
      funext i
      revert i
      refine forall_two ?_ ?_ <;>
        simp only [normalize, sum_pair, pair, ite_true, show ((1 : Fin 2) = 0) = False by simp,
          ite_false] <;> grind
    refine ⟨2, pair ((1 - t) * (1 - t)) ((1 - t) * (1 + t)),
      pair ((1 + t) * (1 + t)) ((1 + t) * (1 - t)), by omega,
      forall_two ?_ ?_, forall_two ?_ ?_, forall_two ⟨?_, ?_⟩ ⟨?_, ?_⟩, ?_⟩
    case refine_9 =>
      rw [scale _ _ _ (by grind) (by grind), scale _ _ _ (by grind) (by grind), tv_swap h0]
    all_goals
      simp only [pair, ite_true, show ((1 : Fin 2) = 0) = False by simp, ite_false]
      grind

/-- The one-sided hypothesis with factor `r^2` has the range of the two-sided one with `r`. -/
theorem one_sided_sq_range {r t : Rat} (hr : 1 ≤ r) :
    (∃ (n : Nat) (w v : Fin n → Rat), 0 < n ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      OneSided (r * r) w v ∧ tv (normalize w) (normalize v) = t) ↔
      0 ≤ t ∧ t ≤ (r - 1) / (r + 1) := by
  rw [one_sided_range (one_le_sq hr)]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, (allowed_sq_iff hr h0 h1).1 h2⟩
  · rintro ⟨h0, h1⟩
    have h2 : t < 1 := by
      rw [le_div_iff_mul_le (by grind)] at h1
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (a := r + 1) (b := t - 1) (by grind) (by grind)
      grind
    exact ⟨h0, h2, (allowed_sq_iff hr h0 h2).2 h1⟩

/-- Under the one-sided hypothesis with `s > 1`, the value `(s - 1) / (s + 1)` is a strict bound,
so it is true but not sharp. -/
theorem one_sided_lt (hn : 0 < n) {s : Rat} (hs : 1 < s) {w v : Fin n → Rat}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (h : OneSided s w v) :
    tv (normalize w) (normalize v) < (s - 1) / (s + 1) :=
  have hs' := Rat.le_of_lt hs
  lt_of_allowed hs (tv_nonneg _ _) (tv_lt_one hn hs' hw hv (h.spread hs' hw))
    (tv_allowed hn hs' hw hv (h.spread hs' hw))

/-- Under the two-sided hypothesis with `r > 1`, the value `(r^2 - 1) / (r^2 + 1)` is a strict
bound, so it is true but not sharp. -/
theorem two_sided_lt_coarse (hn : 0 < n) {r : Rat} (hr : 1 < r) {w v : Fin n → Rat}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (h : TwoSided r w v) :
    tv (normalize w) (normalize v) < (r * r - 1) / (r * r + 1) := by
  have hr' := Rat.le_of_lt hr
  have h1 : 1 < r * r := by
    have := Rat.mul_pos (a := r - 1) (b := r + 1) (by grind) (by grind); grind
  exact lt_of_allowed h1 (tv_nonneg _ _) (tv_lt_one hn (one_le_sq hr') hw hv (h.spread hr' hw))
    (tv_allowed hn (one_le_sq hr') hw hv (h.spread hr' hw))

/-- The equality case with the weights `(1, r)` and `(r, 1)`. -/
theorem two_sided_witness {r : Rat} (hr : 1 ≤ r) :
    TwoSided r (pair 1 r) (pair r 1) ∧
      tv (normalize (pair 1 r)) (normalize (pair r 1)) = (r - 1) / (r + 1) := by
  constructor
  · have := one_le_sq hr
    refine forall_two ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      simp only [pair, ite_true, show ((1 : Fin 2) = 0) = False by simp, ite_false] <;>
      (try rw [div_le_iff_le_mul (by grind)]) <;> grind
  · have h1 : 1 / (r + 1) ≤ r / (r + 1) := by
      rw [div_le_iff_le_mul (by grind)]; grind
    rw [tv_two]
    simp only [normalize, sum_pair]
    simp only [pair, ite_true, show ((1 : Fin 2) = 0) = False by simp, ite_false]
    rw [Rat.add_comm 1 r, Rat.abs_of_nonpos (by grind), Rat.abs_of_nonneg (by grind)]
    grind

/-! ## Maximal coupling -/

/-- The chance of keeping `i`. -/
def keep (p q : Fin n → Rat) (i : Fin n) : Rat := min 1 (q i / p i)

/-- The total of the positive parts of `q - p`. -/
def excess (p q : Fin n → Rat) : Rat := sum fun i => max 0 (q i - p i)

theorem mul_keep {p q : Fin n → Rat} (hp : ∀ i, 0 < p i) (i : Fin n) :
    p i * keep p q i = min (p i) (q i) := by
  have h := hp i
  have e := Rat.div_mul_cancel (a := q i) (b := p i) (by grind)
  unfold keep
  by_cases h1 : 1 ≤ q i / p i
  · have h2 := (le_div_iff_mul_le h).1 h1
    grind
  · have h2 : q i / p i ≤ 1 := by grind
    have h3 := (div_le_iff_le_mul h).1 h2
    grind

theorem min_add_excess (x y : Rat) : min x y + max 0 (y - x) = y := by grind

/-- The chance of not keeping is the excess. -/
theorem reject_eq_excess {p q : Fin n → Rat} (hp : ∀ i, 0 < p i) (hq1 : sum q = 1) :
    1 - sum (fun j => p j * keep p q j) = excess p q := by
  rw [sum_congr (mul_keep hp), excess, ← hq1, ← sum_sub]
  exact sum_congr fun i => by grind

theorem excess_nonneg (p q : Fin n → Rat) : 0 ≤ excess p q := sum_nonneg fun i => by grind

/-- No excess means equal distributions. -/
theorem eq_of_excess_zero {p q : Fin n → Rat} (h : sum p = sum q) (h0 : excess p q = 0) :
    p = q := by
  have h1 : ∀ i, q i ≤ p i := fun i => by
    have := eq_zero_of_sum_eq_zero (fun i => by grind) h0 i
    grind
  have h2 : sum (fun i => p i - q i) = 0 := by rw [sum_sub]; grind
  funext i
  have := eq_zero_of_sum_eq_zero (fun i => by have := h1 i; grind) h2 i
  grind

/-- **Exact coupling identity.** Keep `i` with chance `min 1 (q i / p i)`; otherwise draw from the
positive part of `q - p`, normalized. The result has distribution exactly `q`. -/
theorem coupling_identity {p q : Fin n → Rat} (hp : ∀ i, 0 < p i) (hq1 : sum q = 1)
    (hZ : 0 < excess p q) (i : Fin n) :
    p i * keep p q i +
      (1 - sum fun j => p j * keep p q j) * (max 0 (q i - p i) / excess p q) = q i := by
  rw [reject_eq_excess hp hq1, mul_keep hp, Rat.mul_comm (excess p q),
    Rat.div_mul_cancel (by grind), min_add_excess]

/-- A joint distribution with rows summing to `p` and columns summing to `q`. -/
structure IsCoupling (p q : Fin n → Rat) (J : Fin n → Fin n → Rat) : Prop where
  nonneg : ∀ i j, 0 ≤ J i j
  row : ∀ i, sum (J i) = p i
  col : ∀ j, (sum fun i => J i j) = q j

/-- No coupling keeps the two coordinates equal with chance above `1 - tv p q`. -/
theorem IsCoupling.diag_le {p q : Fin n → Rat} {J : Fin n → Fin n → Rat} (h : IsCoupling p q J)
    (hp1 : sum p = 1) (hq1 : sum q = 1) : (sum fun i => J i i) ≤ 1 - tv p q := by
  rw [tv_eq_excess (by grind), ← hq1, ← sum_sub]
  refine sum_le_sum fun i => ?_
  have h1 := le_sum (fun j => h.nonneg i j) i
  have h2 := le_sum (fun j => h.nonneg j i) i
  rw [h.row] at h1
  rw [h.col] at h2
  grind

/-- The coupling built from the keep rule: the common part on the diagonal, and the product of the
two one-sided differences elsewhere. -/
def maximal (p q : Fin n → Rat) (i j : Fin n) : Rat :=
  (if i = j then min (p i) (q j) else 0) + max 0 (p i - q i) * (max 0 (q j - p j) / excess p q)

theorem maximal_isCoupling {p q : Fin n → Rat} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : sum p = sum q) : IsCoupling p q (maximal p q) := by
  have hZ := excess_nonneg p q
  have hsym : (sum fun i => max 0 (p i - q i)) = excess p q := by
    have e : sum (fun i => max 0 (p i - q i) - max 0 (q i - p i)) = sum (fun i => p i - q i) :=
      sum_congr fun i => by grind
    rw [sum_sub, sum_sub] at e
    unfold excess
    grind
  have hdiv : ∀ x : Rat, 0 ≤ x → 0 ≤ x / excess p q := fun x hx => by
    by_cases h0 : excess p q = 0
    · rw [h0, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
    · rw [le_div_iff_mul_le (by grind)]; grind
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · have h1 := Rat.mul_nonneg (a := max 0 (p i - q i)) (by grind)
      (hdiv (max 0 (q j - p j)) (by grind))
    have h2 := hp i
    have h3 := hq j
    unfold maximal
    split <;> grind
  · unfold maximal
    rw [sum_add, sum_ite_eq i fun j => min (p i) (q j), ← mul_sum, sum_div]
    show _ + _ * (excess p q / excess p q) = _
    by_cases h0 : excess p q = 0
    · have := congrFun (eq_of_excess_zero h h0) i
      rw [h0, Rat.div_def, Rat.inv_zero]
      grind
    · rw [show excess p q / excess p q = 1 by grind]
      grind
  · unfold maximal
    rw [sum_add, ← sum_mul, hsym]
    have e : (sum fun i => if i = j then min (p i) (q j) else 0) = min (p j) (q j) := by
      rw [← sum_ite_eq j fun i => min (p i) (q j)]
      exact sum_congr fun i => by simp only [eq_comm]
    rw [e]
    by_cases h0 : excess p q = 0
    · have := congrFun (eq_of_excess_zero h h0) j
      rw [h0]
      grind
    · rw [Rat.mul_comm (excess p q), Rat.div_mul_cancel h0]
      grind

/-- This coupling reaches the ceiling `1 - tv p q`. -/
theorem maximal_diag {p q : Fin n → Rat} (hp1 : sum p = 1) (hq1 : sum q = 1) :
    (sum fun i => maximal p q i i) = 1 - tv p q := by
  rw [tv_eq_excess (by grind), ← hq1, ← sum_sub]
  refine sum_congr fun i => ?_
  unfold maximal
  by_cases h : p i ≤ q i
  · have h1 : max 0 (p i - q i) = 0 := by grind
    rw [h1, Rat.zero_mul]
    grind
  · have h1 : max 0 (q i - p i) = 0 := by grind
    rw [h1, Rat.div_def, Rat.zero_mul, Rat.mul_zero]
    grind

/-! ## Stability of the largest entry -/

/-- A lead above `2 eps` survives every change of size at most `eps`. -/
theorem lead_stable {ι : Type _} {u v : ι → Rat} {a : ι} {eps : Rat}
    (h : ∀ j, j ≠ a → 2 * eps < u a - u j) (hv : ∀ i, (v i - u i).abs ≤ eps) :
    ∀ j, j ≠ a → v j < v a := by
  intro j hj
  have h1 := h j hj
  have h2 := hv a
  have h3 := hv j
  rcases abs_cases (v a - u a) with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases abs_cases (v j - u j) with ⟨_, e'⟩ | ⟨_, e'⟩ <;> grind

/-- The constant `2` is sharp: a lead of at most `2 eps` can be removed. -/
theorem lead_sharp {ι : Type _} {u : ι → Rat} {a b : ι} (hab : b ≠ a) {eps : Rat} (he : 0 ≤ eps)
    (h : u a - u b ≤ 2 * eps) : ∃ v : ι → Rat, (∀ i, (v i - u i).abs ≤ eps) ∧ v a ≤ v b := by
  classical
  refine ⟨fun i => if i = a then u i - eps else if i = b then u i + eps else u i, fun i => ?_, ?_⟩
  · have key : ∀ x : Rat, -eps ≤ x → x ≤ eps → x.abs ≤ eps := fun x h1 h2 => by
      rcases abs_cases x with ⟨_, e⟩ | ⟨_, e⟩ <;> grind
    apply key <;> dsimp only <;> split <;> (try split) <;> grind
  · simp only [ite_true, hab, ite_false]
    grind

end ScaledCreditCoupling
