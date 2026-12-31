import RevPolytope.GeneralCycleHierarchy

/-!
# Two reversible terms: exact rational criteria

The least upper bound for two terms is irrational in general, so it is described here by a
polynomial test with rational inputs. For `1/2 < b < 1` some two-term mixture has forward weight
above `b` exactly when `n s^(n-1) + (n - 1) s^n < 1`, where `n = k - 1` and
`s = n (2 b - 1) / ((n - 1) (1 - b))`.

On the triangle the test is `7 b² - 2 b - 1 < 0`, so the value is `(1 + 2 √2) / 7`. The second part
of the file gives an independent proof of the triangle bound that uses only the three affinities of
one matrix, with no symmetry assumption.
-/

namespace RevPolytope

section
variable {k : Nat}

/-! ## The criterion for every cycle length -/

/-- The parameter `s` with `b = 1 - 1 / (2 + (n - 1) s / n)`, where `n = k - 1`. -/
def twoParam (k : Nat) (b : Rat) : Rat :=
  ((k - 1 : Nat) : Rat) * (2 * b - 1) / ((((k - 1 : Nat) : Rat) - 1) * (1 - b))

theorem twoParam_value (hk : 3 ≤ k) {b : Rat} (hb : b < 1) :
    1 - 1 / (2 + ((k - 1 : Nat) - 1 : Rat) * twoParam k b / (k - 1 : Nat)) = b := by
  have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  unfold twoParam
  generalize ((k - 1 : Nat) : Rat) = n at *
  have e : (n - 1) * (n * (2 * b - 1) / ((n - 1) * (1 - b))) / n = (2 * b - 1) / (1 - b) := by
    have h1 : n - 1 ≠ 0 := by grind
    have h2 : n ≠ 0 := by grind
    have h3 : 1 - b ≠ 0 := by grind
    grind
  have e2 : 2 + (2 * b - 1) / (1 - b) = 1 / (1 - b) := by grind
  rw [e, e2]; grind

theorem twoParam_pos (hk : 3 ≤ k) {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) : 0 < twoParam k b := by
  have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  exact div_pos' (Rat.mul_pos (by grind) (by grind)) (Rat.mul_pos (by grind) (by grind))

theorem sub_nonneg' {x y : Rat} (h : x ≤ y) : 0 ≤ y - x := by grind

theorem pow_step {s δ : Rat} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (h1 : s + δ ≤ 1) (m : Nat) :
    (s + δ) ^ m ≤ s ^ m + m * δ := by
  cases m with
  | zero => simp; grind
  | succ n =>
    have ht := pow_tangent (a := s + δ) (b := s) (by grind) hs n
    have h2 : (s + δ) ^ n ≤ 1 := by
      have := pow_anti (by grind) h1 (Nat.zero_le n); simpa using this
    have hn : (0 : Rat) ≤ (n : Rat) + 1 := by exact_mod_cast Nat.zero_le (n + 1)
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg hn hδ) (b := 1 - (s + δ) ^ n) (by grind)
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by push_cast; rfl
    rw [hc]
    rw [Rat.pow_succ (s + δ) n] at ht ⊢
    grind

/-- A strict inequality in the test leaves room for a larger parameter. -/
theorem rankTwo_room (hk : 3 ≤ k) {s : Rat} (hs : 0 < s) (hp : rankTwoPoly (k - 1) s < 1) :
    ∃ s', s < s' ∧ s' ≤ 1 ∧ rankTwoPoly (k - 1) s' ≤ 1 := by
  have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  unfold rankTwoPoly at hp ⊢
  have hc : ((k - 1 - 1 : Nat) : Rat) = ((k - 1 : Nat) : Rat) - 1 := by
    have : ((k - 1 - 1 : Nat) : Rat) + 1 = ((k - 1 : Nat) : Rat) := by
      exact_mod_cast (show k - 1 - 1 + 1 = k - 1 by omega)
    grind
  have hs1 : s < 1 := by
    apply Classical.byContradiction
    intro h
    have a1 := pow_mono (K := s) (by grind) (Nat.zero_le (k - 1 - 1))
    have a2 := pow_mono (K := s) (by grind) (Nat.zero_le (k - 1))
    simp only [Rat.pow_zero] at a1 a2
    have b1 := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat)) (b := s ^ (k - 1 - 1) - 1) (by grind)
      (by grind)
    have b2 := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat) - 1) (b := s ^ (k - 1) - 1) (by grind)
      (by grind)
    grind
  let p := ((k - 1 : Nat) : Rat) * s ^ (k - 1 - 1) + (((k - 1 : Nat) : Rat) - 1) * s ^ (k - 1)
  have hp' : p < 1 := hp
  have hp0 : 0 < p := by
    have a1 := Rat.mul_pos (a := ((k - 1 : Nat) : Rat)) (by grind) (pow_pos' hs (k - 1 - 1))
    have a2 := Rat.mul_pos (a := ((k - 1 : Nat) : Rat) - 1) (by grind) (pow_pos' hs (k - 1))
    show 0 < _ + _; grind
  have hD : 0 < 2 * (((k - 1 : Nat) : Rat) * ((k - 1 : Nat) : Rat)) := by
    have := Rat.mul_pos (a := ((k - 1 : Nat) : Rat)) (b := ((k - 1 : Nat) : Rat)) (by grind)
      (by grind)
    grind
  let δ := (1 - p) * (1 - s) / (2 * (((k - 1 : Nat) : Rat) * ((k - 1 : Nat) : Rat)))
  have hδ0 : 0 < δ := div_pos' (Rat.mul_pos (by grind) (by grind)) hD
  have hδe : δ * (2 * (((k - 1 : Nat) : Rat) * ((k - 1 : Nat) : Rat))) = (1 - p) * (1 - s) := by
    show (1 - p) * (1 - s) / _ * _ = _; grind
  have hle1 : (1 - p) * (1 - s) ≤ 1 - p := by
    have := Rat.mul_nonneg (a := 1 - p) (b := s) (by grind) (by grind); grind
  have hle2 : (1 - p) * (1 - s) ≤ 1 - s := by
    have := Rat.mul_nonneg (a := p) (b := 1 - s) (by grind) (by grind); grind
  have hnn : 1 ≤ 2 * (((k - 1 : Nat) : Rat) * ((k - 1 : Nat) : Rat)) := by
    have := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat) - 1) (b := ((k - 1 : Nat) : Rat) - 1)
      (by grind) (by grind)
    grind
  have hsd : s + δ ≤ 1 := by
    have := Rat.mul_nonneg (Rat.le_of_lt hδ0) (b := 2 * (((k - 1 : Nat) : Rat) *
      ((k - 1 : Nat) : Rat)) - 1) (by grind)
    grind
  refine ⟨s + δ, by grind, hsd, ?_⟩
  have q1 := pow_step (Rat.le_of_lt hs) (Rat.le_of_lt hδ0) hsd (k - 1 - 1)
  have q2 := pow_step (Rat.le_of_lt hs) (Rat.le_of_lt hδ0) hsd (k - 1)
  rw [hc] at q1
  have r1 := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat)) (by grind) (sub_nonneg' q1)
  have r2 := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat) - 1) (by grind) (sub_nonneg' q2)
  have r3 := Rat.mul_nonneg (a := ((k - 1 : Nat) : Rat)) (b := δ) (by grind) (Rat.le_of_lt hδ0)
  have hpe : p = ((k - 1 : Nat) : Rat) * s ^ (k - 1 - 1) +
    (((k - 1 : Nat) : Rat) - 1) * s ^ (k - 1) := rfl
  generalize (s + δ) ^ (k - 1 - 1) = A at *
  generalize (s + δ) ^ (k - 1) = B at *
  generalize s ^ (k - 1 - 1) = A' at *
  generalize s ^ (k - 1) = B' at *
  grind

/-- **Two terms, exact test.** A two-term mixture with forward weight `a > 1/2` satisfies the strict
polynomial inequality. -/
theorem two_term_test (hk : 3 ≤ k) {a : Rat} (h : Realizable k 2 a) (ha : 1 / 2 < a) :
    rankTwoPoly (k - 1) (twoParam k a) < 1 := by
  have ha1 : a < 1 := by
    have := realizable_lt hk h
    have := div_pos' (a := 1) (b := (k : Rat)) (by decide)
      (by exact_mod_cast (show 0 < k by omega))
    grind
  apply Classical.byContradiction
  intro hn
  have := two_term_upper hk (twoParam_pos hk ha ha1) (by grind) h
  rw [twoParam_value hk ha1] at this
  grind

/-- **Two terms, exact criterion.** For `1/2 < b < 1`, some two-term mixture has forward weight above
`b` exactly when `b` passes the strict polynomial test. -/
theorem two_term_iff (hk : 3 ≤ k) {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable k 2 a ∧ b < a) ↔ rankTwoPoly (k - 1) (twoParam k b) < 1 := by
  constructor
  · intro ⟨a, ha, hba⟩
    apply Classical.byContradiction
    intro hn
    have := two_term_upper hk (twoParam_pos hk hb hb1) (by grind) ha
    rw [twoParam_value hk hb1] at this
    grind
  · intro h
    obtain ⟨s', hs, hs1, hp⟩ := rankTwo_room hk (twoParam_pos hk hb hb1) h
    have h0 := twoParam_pos hk hb hb1
    refine two_term_lower hk (by grind) hs1 hp ?_
    have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
    have hv := twoParam_value hk hb1
    have hlt : ((k - 1 : Nat) - 1 : Rat) * twoParam k b / (k - 1 : Nat) <
        ((k - 1 : Nat) - 1 : Rat) * s' / (k - 1 : Nat) := by
      rw [div_lt_iff' (by grind)]
      have e : ((k - 1 : Nat) - 1 : Rat) * s' / (k - 1 : Nat) * (k - 1 : Nat) =
        ((k - 1 : Nat) - 1 : Rat) * s' := by grind
      rw [e]
      have := Rat.mul_pos (a := ((k - 1 : Nat) : Rat) - 1) (b := s' - twoParam k b) (by grind)
        (by grind)
      grind
    have hx : 0 < ((k - 1 : Nat) - 1 : Rat) * twoParam k b / (k - 1 : Nat) :=
      div_pos' (Rat.mul_pos (by grind) h0) (by grind)
    generalize ((k - 1 : Nat) - 1 : Rat) * twoParam k b / (k - 1 : Nat) = x at *
    generalize ((k - 1 : Nat) - 1 : Rat) * s' / (k - 1 : Nat) = y at *
    have : 1 / (2 + y) < 1 / (2 + x) := by
      rw [div_lt_iff' (by grind)]
      have e : 1 / (2 + x) * (2 + y) = (2 + y) / (2 + x) := by grind
      rw [e, lt_div_iff' (by grind)]; grind
    grind

end

/-! ## The triangle -/

theorem twoParam_three {b : Rat} : twoParam 3 b = 2 * (2 * b - 1) / (1 - b) := by
  have h2 : ((3 - 1 : Nat) : Rat) = 2 := rfl
  unfold twoParam; rw [h2]
  have : ((2 : Rat) - 1) * (1 - b) = 1 - b := by grind
  rw [this]

theorem test_three {b : Rat} (hb1 : b < 1) :
    rankTwoPoly (3 - 1) (twoParam 3 b) < 1 ↔ 7 * b ^ 2 - 2 * b - 1 < 0 := by
  have h2 : ((3 - 1 : Nat) : Rat) = 2 := rfl
  have hd : 0 < 1 - b := by grind
  have hd2 := Rat.mul_pos hd hd
  unfold rankTwoPoly
  rw [twoParam_three, h2]
  have e : (2 : Rat) * (2 * (2 * b - 1) / (1 - b)) ^ (3 - 1 - 1) +
      (2 - 1) * (2 * (2 * b - 1) / (1 - b)) ^ (3 - 1) =
      1 + (7 * b ^ 2 - 2 * b - 1) / ((1 - b) * (1 - b)) := by
    show (2 : Rat) * (2 * (2 * b - 1) / (1 - b)) ^ 1 + (2 - 1) * (2 * (2 * b - 1) / (1 - b)) ^ 2 = _
    grind
  rw [e]
  have h3 := div_lt_iff' (a := 7 * b ^ 2 - 2 * b - 1) (b := 0) hd2
  constructor
  · intro h; have := h3.1 (by grind); grind
  · intro h; have := h3.2 (by grind); grind

/-- **The triangle bound.** Every two-term mixture on the triangle satisfies `7 a² - 2 a - 1 < 0`.
No symmetry is assumed. -/
theorem triangle_two_terms {a : Rat} (h : Realizable 3 2 a) : 7 * a ^ 2 - 2 * a - 1 < 0 := by
  have hle := realizable_lt (by omega) h
  have h0 : 0 ≤ a := by
    obtain ⟨w, P, hw, _, hP, hM⟩ := h
    have : cyc 3 a 0 (nxt 0) = a := cyc_nxt (by omega) a 0
    rw [← this, hM]
    exact fsum_nonneg fun h => Rat.mul_nonneg (hw h) ((hP h).stoch.nonneg _ _)
  by_cases ha : 1 / 2 < a
  · refine (test_three ?_).1 (two_term_test (by omega) h ha)
    have : 1 - 1 / ((3 : Nat) : Rat) < 1 := by decide +kernel
    grind
  · have := Rat.mul_nonneg h0 (b := 1 / 2 - a) (by grind); grind

/-- **The triangle value is sharp.** For `1/2 < b < 1` some two-term mixture passes `b` exactly when
`7 b² - 2 b - 1 < 0`. -/
theorem triangle_two_terms_iff {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable 3 2 a ∧ b < a) ↔ 7 * b ^ 2 - 2 * b - 1 < 0 :=
  (two_term_iff (by omega) hb hb1).trans (test_three hb1)

theorem sq_ne_eight (x : Rat) : x * x ≠ 8 := by
  intro h
  have h1 : x.num * x.num = 8 * (x.den * x.den : Int) := by
    have hd : (x.den : Rat) ≠ 0 := by exact_mod_cast x.den_nz
    have hx : x * x.den = x.num := by
      have := Rat.mkRat_self x; rw [Rat.mkRat_eq_div] at this; grind
    have h2 : (x.num : Rat) * x.num = 8 * (x.den * x.den) := by rw [← hx, ← h]; grind
    exact_mod_cast h2
  have h2 : x.num.natAbs * x.num.natAbs = 8 * (x.den * x.den) := by
    have := congrArg Int.natAbs h1
    simpa [Int.natAbs_mul] using this
  have hc := x.reduced
  generalize x.num.natAbs = p at *
  generalize x.den = q at *
  have even : ∀ n m : Nat, n * n = 2 * m → ∃ r, n = 2 * r := fun n m h => by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · exact ⟨n / 2, by omega⟩
    · have := congrArg (· % 2) h
      simp [Nat.mul_mod, h0] at this
  obtain ⟨r, rfl⟩ := even p (4 * (q * q)) (by omega)
  have h3 : r * r = 2 * (q * q) := by grind
  obtain ⟨t, rfl⟩ := even r _ h3
  obtain ⟨u, rfl⟩ := even q (t * t) (by grind)
  have h4 : 2 ∣ Nat.gcd (2 * (2 * t)) (2 * u) := Nat.dvd_gcd ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [hc] at h4
  omega

/-- No rational number solves `7 a² - 2 a - 1 = 0`: the triangle value `(1 + 2 √2) / 7` is
irrational. -/
theorem triangle_irrational (a : Rat) : 7 * a ^ 2 - 2 * a - 1 ≠ 0 := by
  intro h
  exact sq_ne_eight (7 * a - 1) (by grind)

/-! ## A direct proof from three affinities -/

/-- The decisive square. -/
theorem triangle_square (a w : Rat) :
    4 * a * (a * (a - w) ^ 2 - (1 - a - w) * (1 - a) ^ 2) =
      (2 * a * (a - w) - (1 - a) ^ 2) ^ 2 + (1 - a) ^ 2 * (7 * a ^ 2 - 2 * a - 1) := by grind

/-- The cyclic cubic inequality `27 x y z ≤ (x + y + z)³` as an identity with visible signs. -/
theorem cubic_identity (x y z : Rat) :
    4 * ((x + y + z) ^ 3 - 27 * (x * y * z)) =
      (x + y - 2 * z) ^ 2 * (4 * x + 4 * y + z) + 27 * z * (x - y) ^ 2 := by grind

/-- The product residual of the second matrix, written in the affinities of the first. -/
def residual (a w e₀ e₁ e₂ : Rat) : Rat :=
  ((a - w) * e₀ + a * e₂) * ((a - w) * e₁ + a * e₀) * ((a - w) * e₂ + a * e₁) -
    ((1 - a) * e₀ + (1 - a - w) * e₂) * ((1 - a) * e₁ + (1 - a - w) * e₀) *
      ((1 - a) * e₂ + (1 - a - w) * e₁)

/-- Expansion of the residual in the three cyclic invariants. -/
theorem residual_expand (a w e₀ e₁ e₂ : Rat) : residual a w e₀ e₁ e₂ =
    ((2 * a - w) ^ 3 - (2 * (1 - a) - w) ^ 3) * (e₀ * e₁ * e₂) +
    (a * (a - w) ^ 2 - (1 - a - w) * (1 - a) ^ 2) *
      (e₀ ^ 2 * e₂ + e₁ ^ 2 * e₀ + e₂ ^ 2 * e₁ - 3 * (e₀ * e₁ * e₂)) +
    (a ^ 2 * (a - w) - (1 - a - w) ^ 2 * (1 - a)) *
      (e₀ ^ 2 * e₁ + e₁ ^ 2 * e₂ + e₂ ^ 2 * e₀ - 3 * (e₀ * e₁ * e₂)) := by
  unfold residual; grind

/-- The residual vanishes when the first matrix has affinities `e₀, e₁, e₂` and the second is
balanced. Here `v₀, v₁, v₂` are the backward probabilities of the second matrix. -/
theorem residual_zero {a w e₀ e₁ e₂ v₀ v₁ v₂ : Rat}
    (d0 : e₀ + e₂ ≠ 0) (d1 : e₁ + e₀ ≠ 0) (d2 : e₂ + e₁ ≠ 0)
    (hv : v₀ * v₁ * v₂ = (1 - v₀) * (1 - v₁) * (1 - v₂))
    (h0 : w * (e₂ / (e₀ + e₂)) + (1 - w) * v₀ = 1 - a)
    (h1 : w * (e₀ / (e₁ + e₀)) + (1 - w) * v₁ = 1 - a)
    (h2 : w * (e₁ / (e₂ + e₁)) + (1 - w) * v₂ = 1 - a) : residual a w e₀ e₁ e₂ = 0 := by
  have key : ∀ {x y v : Rat}, x + y ≠ 0 → w * (y / (x + y)) + (1 - w) * v = 1 - a →
      (1 - a) * x + (1 - a - w) * y = (1 - w) * (x + y) * v ∧
      (a - w) * x + a * y = (1 - w) * (x + y) * (1 - v) := fun {x y v} hd h => by
    have e : w * (y / (x + y)) * (x + y) = w * y := by grind
    have h' : (w * (y / (x + y)) + (1 - w) * v) * (x + y) = (1 - a) * (x + y) := by rw [h]
    constructor <;> grind
  obtain ⟨a0, b0⟩ := key d0 h0
  obtain ⟨a1, b1⟩ := key d1 h1
  obtain ⟨a2, b2⟩ := key d2 h2
  unfold residual
  rw [a0, a1, a2, b0, b1, b2]
  have e : ∀ A B C p q r : Rat, A * p * (B * q) * (C * r) = A * B * C * (p * q * r) := by
    intros; grind
  rw [e ((1 - w) * (e₀ + e₂)) ((1 - w) * (e₁ + e₀)) ((1 - w) * (e₂ + e₁)) v₀ v₁ v₂,
    e ((1 - w) * (e₀ + e₂)) ((1 - w) * (e₁ + e₀)) ((1 - w) * (e₂ + e₁)) (1 - v₀) (1 - v₁) (1 - v₂),
    hv]
  exact Rat.sub_self

theorem cyclic_amgm {x y z E : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x * y * z = E ^ 3) : 3 * E ≤ x + y + z := by
  apply Classical.byContradiction
  intro hn
  have hsum : 0 ≤ x + y + z := by grind
  have h1 := pow_lt_pow' hsum (show x + y + z < 3 * E by grind) (show 0 < 3 by decide)
  have h2 := cubic_identity x y z
  have h3 := Rat.mul_nonneg (sq_nonneg' (x + y - 2 * z)) (b := 4 * x + 4 * y + z) (by grind)
  have h4 := Rat.mul_nonneg hz (sq_nonneg' (x - y))
  grind

/-- **Positivity of the residual.** If `7 a² - 2 a - 1 ≥ 0` the residual cannot vanish. -/
theorem residual_pos {a w e₀ e₁ e₂ : Rat} (ha : 1 / 2 < a) (hw : 0 < w) (hwd : w ≤ 1 - a)
    (h0 : 0 ≤ e₀) (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂)
    (d0 : 0 < e₀ + e₂) (d1 : 0 < e₁ + e₀) (d2 : 0 < e₂ + e₁)
    (hq : 0 ≤ 7 * a ^ 2 - 2 * a - 1) : 0 < residual a w e₀ e₁ e₂ := by
  have hB : 0 ≤ a * (a - w) ^ 2 - (1 - a - w) * (1 - a) ^ 2 := by
    have e := triangle_square a w
    have p1 := sq_nonneg' (2 * a * (a - w) - (1 - a) ^ 2)
    have p2 := Rat.mul_nonneg (sq_nonneg' (1 - a)) hq
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (a := 4 * a)
      (b := -(a * (a - w) ^ 2 - (1 - a - w) * (1 - a) ^ 2)) (by grind) (by grind)
    grind
  have hC : 0 < a ^ 2 * (a - w) - (1 - a - w) ^ 2 * (1 - a) := by
    have p1 := Rat.mul_pos hw (Rat.mul_pos (a := a) (b := a - w) (by grind) (by grind))
    have p2 := Rat.mul_nonneg (Rat.le_of_lt hw)
      (Rat.mul_nonneg (a := 1 - a) (b := 1 - a - w) (by grind) (by grind))
    grind
  have hA : 0 < (2 * a - w) ^ 3 - (2 * (1 - a) - w) ^ 3 := by
    have := pow_lt_pow' (a := 2 * (1 - a) - w) (b := 2 * a - w) (by grind) (by grind)
      (show 0 < 3 by decide)
    grind
  have sq : ∀ {x y : Rat}, 0 ≤ x → 0 ≤ y → 0 ≤ x ^ 2 * y := fun hx hy =>
    Rat.mul_nonneg (pow_nonneg' hx 2) hy
  have hU := cyclic_amgm (E := e₀ * e₁ * e₂) (sq h0 h2) (sq h1 h0) (sq h2 h1) (by grind)
  have hV := cyclic_amgm (E := e₀ * e₁ * e₂) (sq h0 h1) (sq h1 h2) (sq h2 h0) (by grind)
  have hE := Rat.mul_nonneg (Rat.mul_nonneg h0 h1) h2
  rw [residual_expand]
  have q1 := Rat.mul_nonneg (Rat.le_of_lt hA) hE
  have q2 := Rat.mul_nonneg hB (sub_nonneg' hU)
  have q3 := Rat.mul_nonneg (Rat.le_of_lt hC) (sub_nonneg' hV)
  by_cases hz : e₀ * e₁ * e₂ = 0
  · have hVp : 0 < e₀ ^ 2 * e₁ + e₁ ^ 2 * e₂ + e₂ ^ 2 * e₀ := by
      have pq : ∀ {x y : Rat}, 0 < x → 0 < y → 0 < x ^ 2 * y := fun hx hy =>
        Rat.mul_pos (pow_pos' hx 2) hy
      rcases Rat.mul_eq_zero.1 hz with h | h
      · rcases Rat.mul_eq_zero.1 h with h | h
        · have := pq (x := e₁) (y := e₂) (by grind) (by grind); subst h; grind
        · have := pq (x := e₂) (y := e₀) (by grind) (by grind); subst h; grind
      · have := pq (x := e₀) (y := e₁) (by grind) (by grind); subst h; grind
    have q4 := Rat.mul_pos hC hVp
    rw [hz] at q1 q2 q3 ⊢
    grind
  · have q4 := Rat.mul_pos hA (b := e₀ * e₁ * e₂) (by grind)
    grind

/-- The lighter matrix has weight at most `1 - a`. -/
theorem light_weight {a w : Rat} {u v : Fin 3 → Rat} (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (bu : ∏ i, u i = ∏ i, (1 - u i)) (bv : ∏ i, v i = ∏ i, (1 - v i))
    (h : ∀ i, w * u i + (1 - w) * v i = 1 - a) : w ≤ 1 - a := by
  apply Classical.byContradiction
  intro hn
  have key : ∀ i, u i + v i < 1 := fun i => by
    have h1 : w * u i ≤ 1 - a := by
      have := Rat.mul_nonneg (a := 1 - w) (by grind) (hv i); have := h i; grind
    have h2 := Rat.mul_nonneg (a := 1 - 2 * w) (b := 1 - a - w * u i) (by grind) (by grind)
    have h3 := Rat.mul_pos (a := 1 - w) (b := w - (1 - a)) (by grind) (by grind)
    apply Classical.byContradiction
    intro hn
    have h4 := Rat.mul_nonneg (a := w * (1 - w)) (b := u i + v i - 1)
      (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have h5 : w * (w * u i + (1 - w) * v i) = w * (1 - a) := by rw [h i]
    grind
  have lt3 : ∀ x y : Fin 3 → Rat, (∀ i, 0 ≤ x i) → (∀ i, x i < y i) → ∏ i, x i < ∏ i, y i := by
    intro x y hx hxy
    have e : ∀ f : Fin 3 → Rat, ∏ i, f i = f 0 * f 1 * f 2 := fun f => by
      rw [fprod_succ, fprod_succ, fprod_succ]
      show f 0 * (f 1 * (f 2 * 1)) = _; grind
    rw [e, e]
    have a0 := hx 0; have a1 := hx 1; have a2 := hx 2
    have b0 := hxy 0; have b1 := hxy 1; have b2 := hxy 2
    have c1 := mul_le_mul' (Rat.le_of_lt b0) (Rat.le_of_lt b1) a0 (by grind)
    have c2 := Rat.mul_nonneg (sub_nonneg' c1) a2
    have c3 := Rat.mul_pos (Rat.mul_pos (a := y 0) (b := y 1) (by grind) (by grind))
      (b := y 2 - x 2) (by grind)
    grind
  have h1 := lt3 u (fun i => 1 - v i) hu fun i => by have := key i; grind
  have h2 := lt3 v (fun i => 1 - u i) hv fun i => by have := key i; grind
  rw [← bv] at h1
  rw [← bu] at h2
  grind

/-- **The triangle bound, direct proof.** The lighter matrix has affinities `e₀, e₁, e₂ ≥ 0` with
positive row sums and weight `w ≤ 1/2`. The other matrix has balanced backward probabilities `v`.
If the average is a balanced triangle with `a > 1/2`, then `7 a² - 2 a - 1 < 0`. -/
theorem triangle_direct {a w : Rat} {e v : Fin 3 → Rat} (ha : 1 / 2 < a) (hw : 0 < w)
    (hw2 : w ≤ 1 / 2) (he : ∀ i, 0 ≤ e i) (hd : ∀ i, 0 < e i + e (prv i)) (hv : ∀ i, 0 ≤ v i)
    (bv : ∏ i, v i = ∏ i, (1 - v i))
    (h : ∀ i, w * (e (prv i) / (e i + e (prv i))) + (1 - w) * v i = 1 - a) :
    7 * a ^ 2 - 2 * a - 1 < 0 := by
  have ex : ∀ f : Fin 3 → Rat, ∏ i, f i = f 0 * f 1 * f 2 := fun f => by
    rw [fprod_succ, fprod_succ, fprod_succ]
    show f 0 * (f 1 * (f 2 * 1)) = _; grind
  have h0 : w * (e 2 / (e 0 + e 2)) + (1 - w) * v 0 = 1 - a := h 0
  have h1 : w * (e 0 / (e 1 + e 0)) + (1 - w) * v 1 = 1 - a := h 1
  have h2 : w * (e 1 / (e 2 + e 1)) + (1 - w) * v 2 = 1 - a := h 2
  have d0 : 0 < e 0 + e 2 := hd 0
  have d1 : 0 < e 1 + e 0 := hd 1
  have d2 : 0 < e 2 + e 1 := hd 2
  have hwd : w ≤ 1 - a := by
    refine light_weight (u := fun i => e (prv i) / (e i + e (prv i))) hw hw2
      (fun i => div_nonneg' (he _) (Rat.le_of_lt (hd i))) hv ?_ bv h
    rw [ex, ex]
    show e 2 / (e 0 + e 2) * (e 0 / (e 1 + e 0)) * (e 1 / (e 2 + e 1)) =
      (1 - e 2 / (e 0 + e 2)) * (1 - e 0 / (e 1 + e 0)) * (1 - e 1 / (e 2 + e 1))
    have c : ∀ {x y : Rat}, 0 < x + y → 1 - y / (x + y) = x / (x + y) := fun h => by grind
    rw [c d0, c d1, c d2]
    simp only [Rat.div_def]; grind
  rw [ex, ex] at bv
  have hz := residual_zero (a := a) (w := w) (by grind) (by grind) (by grind) bv h0 h1 h2
  apply Classical.byContradiction
  intro hn
  have := residual_pos ha hw hwd (he 0) (he 1) (he 2) d0 d1 d2 (by grind)
  grind

end RevPolytope
