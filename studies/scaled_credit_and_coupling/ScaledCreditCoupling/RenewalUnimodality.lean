import ScaledCreditCoupling.Game

/-!
# Gain per cost under geometric success, and an exact ratio of expectations

A step of length `k` gains `N k = 1 + p + ... + p^k` on average and costs `C k`, where `C 0 = c0`
and `C k = c0 + eta + c1 k` for `k >= 1`. The rate is `N k / C k`.
-/

namespace ScaledCreditCoupling

/-- The parameters. -/
structure Renewal where
  p : Rat
  c0 : Rat
  c1 : Rat
  eta : Rat

structure Renewal.Ok (G : Renewal) : Prop where
  p_pos : 0 < G.p
  p_lt : G.p < 1
  c0_pos : 0 < G.c0
  c1_pos : 0 < G.c1
  eta_nonneg : 0 ≤ G.eta

namespace Renewal

variable (G : Renewal)

/-- The mean gain `(1 - p^(k+1)) / (1 - p)`. -/
def N (k : Nat) : Rat := (1 - G.p ^ (k + 1)) / (1 - G.p)

/-- The cost. The overhead `eta` is paid only when `k >= 1`. -/
def C (k : Nat) : Rat := if k = 0 then G.c0 else G.c0 + G.eta + G.c1 * k

/-- The gain per unit of cost. -/
def rate (k : Nat) : Rat := G.N k / G.C k

/-- The sign of `g k` is the sign of `rate (k + 1) - rate k`. -/
def g (k : Nat) : Rat := G.C k * G.p ^ (k + 1) - G.c1 * G.N k

variable {G}

theorem N_succ (h : G.Ok) (k : Nat) : G.N (k + 1) = G.N k + G.p ^ (k + 1) := by
  have h1 : 1 - G.p ≠ 0 := by have := h.p_lt; grind
  unfold N
  rw [Rat.pow_succ G.p (k + 1)]
  generalize G.p ^ (k + 1) = x
  grind

theorem N_zero (h : G.Ok) : G.N 0 = 1 := by
  have h1 : 1 - G.p ≠ 0 := by have := h.p_lt; grind
  unfold N
  rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  grind

/-- `N k` is the geometric sum. -/
theorem N_eq_sum (h : G.Ok) (k : Nat) : G.N k = sum fun j : Fin (k + 1) => G.p ^ j.val := by
  induction k with
  | zero => rw [N_zero h]; simp [sum, Rat.zero_add]
  | succ k ih => rw [N_succ h, ih]; rfl

theorem N_pos (h : G.Ok) (k : Nat) : 0 < G.N k := by
  induction k with
  | zero => rw [N_zero h]; grind
  | succ k ih => rw [N_succ h]; have := Rat.pow_pos h.p_pos (n := k + 1); grind

theorem N_lt (h : G.Ok) (k : Nat) : G.N k < 1 / (1 - G.p) := by
  have h1 : 0 < 1 - G.p := by have := h.p_lt; grind
  have h2 := Rat.pow_pos h.p_pos (n := k + 1)
  unfold N
  rw [Rat.div_lt_iff h1, Rat.div_mul_cancel (by grind)]
  grind

theorem C_pos (h : G.Ok) (k : Nat) : 0 < G.C k := by
  have h1 := h.c0_pos
  have h2 := h.eta_nonneg
  have h3 : 0 ≤ G.c1 * k := Rat.mul_nonneg (Rat.le_of_lt h.c1_pos) Rat.natCast_nonneg
  unfold C; split <;> grind

theorem C_succ {k : Nat} (hk : 1 ≤ k) : G.C (k + 1) = G.C k + G.c1 := by
  have h1 : k ≠ 0 := by omega
  simp only [C, h1, Nat.succ_ne_zero, ite_false, Rat.natCast_add]
  rw [show ((1 : Nat) : Rat) = 1 from rfl]
  grind

/-- **First-difference identity.** -/
theorem g_succ_sub (h : G.Ok) {k : Nat} (hk : 1 ≤ k) :
    G.g (k + 1) - G.g k = -(G.C (k + 1) * (1 - G.p) * G.p ^ (k + 1)) := by
  unfold g
  rw [N_succ h, C_succ hk, Rat.pow_succ G.p (k + 1)]
  grind

theorem g_succ_lt (h : G.Ok) {k : Nat} (hk : 1 ≤ k) : G.g (k + 1) < G.g k := by
  have h1 := g_succ_sub h hk
  have h2 : 0 < G.C (k + 1) * (1 - G.p) * G.p ^ (k + 1) :=
    Rat.mul_pos (Rat.mul_pos (C_pos h _) (by have := h.p_lt; grind)) (Rat.pow_pos h.p_pos)
  grind

theorem g_lt (h : G.Ok) {j k : Nat} (hj : 1 ≤ j) (hjk : j < k) : G.g k < G.g j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 := g_succ_lt h (k := k) (by omega)
    by_cases h2 : j = k
    · subst h2; exact h1
    · have := ih (by omega); grind

/-- The change of the rate, for `k >= 1`. -/
theorem rate_succ_sub (h : G.Ok) {k : Nat} (hk : 1 ≤ k) :
    (G.rate (k + 1) - G.rate k) * (G.C k * G.C (k + 1)) = G.g k := by
  have h1 := C_pos h k
  have h2 := C_pos h (k + 1)
  have e1 : G.rate (k + 1) * G.C (k + 1) = G.N (k + 1) := Rat.div_mul_cancel (by grind)
  have e2 : G.rate k * G.C k = G.N k := Rat.div_mul_cancel (by grind)
  rw [show (G.rate (k + 1) - G.rate k) * (G.C k * G.C (k + 1)) =
    G.rate (k + 1) * G.C (k + 1) * G.C k - G.rate k * G.C k * G.C (k + 1) by grind, e1, e2,
    N_succ h, C_succ hk]
  unfold g
  grind

theorem rate_lt_succ_iff (h : G.Ok) {k : Nat} (hk : 1 ≤ k) :
    G.rate k < G.rate (k + 1) ↔ 0 < G.g k := by
  have h1 := rate_succ_sub h hk
  have h2 := Rat.mul_pos (C_pos h k) (C_pos h (k + 1))
  rw [← h1]
  constructor
  · intro h3; exact Rat.mul_pos (by grind) h2
  · intro h3
    have := Rat.lt_of_mul_lt_mul_right (a := 0) (b := G.rate (k + 1) - G.rate k)
      (by rw [Rat.zero_mul]; exact h3) (Rat.le_of_lt h2)
    grind

theorem rate_succ_lt_iff (h : G.Ok) {k : Nat} (hk : 1 ≤ k) :
    G.rate (k + 1) < G.rate k ↔ G.g k < 0 := by
  have h1 := rate_succ_sub h hk
  have h2 := Rat.mul_pos (C_pos h k) (C_pos h (k + 1))
  constructor
  · intro h3
    have := Rat.mul_pos (a := G.rate k - G.rate (k + 1)) (by grind) h2
    grind
  · intro h3
    have := Rat.lt_of_mul_lt_mul_right (a := 0) (b := G.rate k - G.rate (k + 1))
      (by rw [Rat.zero_mul]; grind) (Rat.le_of_lt h2)
    grind

theorem least {P : Nat → Prop} {n : Nat} (hn : P n) : ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, h1, h2⟩ := h; exact ih k h1 h2
    · exact ⟨n, hn, fun k h1 h2 => h ⟨k, h1, h2⟩⟩

/-- The rate cannot rise for ever. -/
theorem exists_g_nonpos (h : G.Ok) : ∃ k, 1 ≤ k ∧ G.g k ≤ 0 := by
  apply Classical.byContradiction
  intro hn
  have hpos : ∀ k, 1 ≤ k → 0 < G.g k := fun k hk => by
    apply Classical.byContradiction
    intro h1; exact hn ⟨k, hk, by grind⟩
  have hrate : ∀ k, G.rate 1 ≤ G.rate (k + 1) := fun k => by
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih => have := (rate_lt_succ_iff h (k := k + 1) (by omega)).2 (hpos _ (by omega)); grind
  have h1 : 0 < G.rate 1 := by
    unfold rate; rw [Rat.lt_div_iff (C_pos h 1), Rat.zero_mul]; exact N_pos h 1
  have h2 := Game.nonpos_of_mul_le (x := G.rate 1 * G.c1) (K := 1 / (1 - G.p)) fun n => by
    have h3 := hrate n
    have h4 : G.rate (n + 1) * G.C (n + 1) = G.N (n + 1) :=
      Rat.div_mul_cancel (by have := C_pos h (n + 1); grind)
    have h5 := N_lt h (n + 1)
    have h6 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (C_pos h (n + 1)))
    have h7 : (n : Rat) * G.c1 ≤ G.C (n + 1) := by
      have := h.c0_pos; have := h.eta_nonneg; have := h.c1_pos
      simp only [C, Nat.succ_ne_zero, ite_false, Rat.natCast_add]
      rw [show ((1 : Nat) : Rat) = 1 from rfl]
      grind
    have h8 := Rat.mul_le_mul_of_nonneg_left h7 (Rat.le_of_lt h1)
    grind
  have := Rat.mul_pos h1 h.c1_pos
  grind

/-- **Unimodality.** On `k >= 1` the rate rises strictly up to some `m`, does not rise from `m` to
`m + 1`, and falls strictly from then on. -/
theorem unimodal (h : G.Ok) : ∃ m, 1 ≤ m ∧ (∀ k, 1 ≤ k → k < m → G.rate k < G.rate (k + 1)) ∧
    G.rate (m + 1) ≤ G.rate m ∧ ∀ k, m < k → G.rate (k + 1) < G.rate k := by
  obtain ⟨n, hn⟩ := exists_g_nonpos h
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := least (P := fun k => 1 ≤ k ∧ G.g k ≤ 0) hn
  refine ⟨m, h1, fun k hk hkm => (rate_lt_succ_iff h hk).2 ?_, ?_, fun k hk =>
    (rate_succ_lt_iff h (by omega)).2 ?_⟩
  · have := h3 k hkm; apply Classical.byContradiction; intro h4; exact this ⟨hk, by grind⟩
  · have := (rate_lt_succ_iff h h1).1; apply Classical.byContradiction; intro h4
    have := this (by grind); grind
  · have := g_lt h h1 hk; grind

/-- Once `g m <= 0`, no longer step has a better rate. -/
theorem rate_le_of_g_nonpos (h : G.Ok) {m : Nat} (hm : 1 ≤ m) (hg : G.g m ≤ 0) (n : Nat) :
    G.rate (m + n) ≤ G.rate m := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 : G.g (m + n) ≤ 0 := by
      by_cases h2 : n = 0
      · subst h2; exact hg
      · have := g_lt h hm (k := m + n) (by omega); grind
    have h2 := mt (rate_lt_succ_iff h (k := m + n) (by omega)).1 (by grind)
    rw [← Nat.add_assoc]; grind

/-! ## The break-even overhead -/

variable (G) in
/-- The overhead at which step length `k` has the same rate as `0`. -/
def breakEven (k : Nat) : Rat := G.c0 * (G.N k - 1) - G.c1 * k

/-- Length `k >= 1` beats length `0` exactly when the overhead is below `breakEven k`. -/
theorem beats_zero_iff (h : G.Ok) {k : Nat} (hk : 1 ≤ k) :
    G.rate 0 < G.rate k ↔ G.eta < G.breakEven k := by
  have h1 := C_pos h k
  have h2 : G.C k = G.c0 + G.eta + G.c1 * k := by simp [C, show k ≠ 0 by omega]
  have h3 : G.rate 0 = 1 / G.c0 := by rw [rate, N_zero h]; rfl
  have h4 := h.c0_pos
  have e : 1 / G.c0 * G.C k * G.c0 = G.C k := by grind
  rw [h3, rate, Rat.lt_div_iff h1, breakEven]
  constructor
  · intro h5
    have := Rat.mul_lt_mul_of_pos_right h5 h4
    grind
  · intro h5
    refine Rat.lt_of_mul_lt_mul_right (c := G.c0) ?_ (Rat.le_of_lt h4)
    grind

theorem breakEven_succ_sub (h : G.Ok) (k : Nat) :
    G.breakEven (k + 1) - G.breakEven k = G.c0 * G.p ^ (k + 1) - G.c1 := by
  unfold breakEven
  rw [N_succ h, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
  grind

/-- The break-even overhead is strictly concave in `k`, so its negative is strictly convex. -/
theorem breakEven_concave (h : G.Ok) (k : Nat) :
    (G.breakEven (k + 2) - G.breakEven (k + 1)) - (G.breakEven (k + 1) - G.breakEven k) =
      -(G.c0 * (1 - G.p) * G.p ^ (k + 1)) ∧
    (G.breakEven (k + 2) - G.breakEven (k + 1)) - (G.breakEven (k + 1) - G.breakEven k) < 0 := by
  have h1 : 0 < G.c0 * (1 - G.p) * G.p ^ (k + 1) :=
    Rat.mul_pos (Rat.mul_pos h.c0_pos (by have := h.p_lt; grind)) (Rat.pow_pos h.p_pos)
  have h2 : (G.breakEven (k + 2) - G.breakEven (k + 1)) - (G.breakEven (k + 1) - G.breakEven k) =
      -(G.c0 * (1 - G.p) * G.p ^ (k + 1)) := by
    rw [breakEven_succ_sub h, breakEven_succ_sub h, Rat.pow_succ G.p (k + 1)]
    grind
  exact ⟨h2, by rw [h2]; grind⟩

/-- Without overhead there is no jump: if some length beats `0`, then length `1` does. -/
theorem no_jump_without_overhead (h : G.Ok) (h0 : G.eta = 0) {k : Nat} (hk : 1 ≤ k)
    (hb : G.rate 0 < G.rate k) : G.rate 0 < G.rate 1 := by
  rw [beats_zero_iff h hk, h0] at hb
  rw [beats_zero_iff h (Nat.le_refl _), h0]
  have e0 : G.breakEven 0 = 0 := by
    rw [breakEven, N_zero h, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  apply Classical.byContradiction
  intro hn
  have h1 : G.breakEven 1 - G.breakEven 0 ≤ 0 := by rw [e0]; grind
  have h2 : ∀ n, G.breakEven (n + 1) - G.breakEven n ≤ 0 := fun n => by
    induction n with
    | zero => exact h1
    | succ n ih => have := (breakEven_concave h n).2; grind
  have h3 : ∀ n, G.breakEven n ≤ 0 := fun n => by
    induction n with
    | zero => rw [e0]; exact Rat.le_refl
    | succ n ih => have := h2 n; grind
  have := h3 k
  grind

/-! ## Exact examples -/

/-- `p = 3/5`, base cost `1`, marginal cost `1/8`, overhead `1/2`. -/
def jump : Renewal := ⟨3 / 5, 1, 1 / 8, 1 / 2⟩

theorem jump_ok : jump.Ok := by constructor <;> decide +kernel

/-- **The jump.** Length `1` is worse than `0`, length `2` is better, and `3` is best of all. -/
theorem jump_values : jump.rate 0 = 1 ∧ jump.rate 1 = 64 / 65 ∧ jump.rate 2 = 28 / 25 ∧
    jump.rate 1 < jump.rate 0 ∧ jump.rate 0 < jump.rate 2 ∧
    ∀ k, k ≠ 3 → jump.rate k < jump.rate 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun k hk => ?_⟩
  by_cases h : k < 3
  · have : ∀ k : Fin 3, jump.rate k.val < jump.rate 3 := by decide +kernel
    exact this ⟨k, h⟩
  · have h1 := rate_le_of_g_nonpos jump_ok (m := 4) (by omega) (by decide +kernel) (k - 4)
    rw [show 4 + (k - 4) = k by omega] at h1
    have h2 : jump.rate 4 < jump.rate 3 := by decide +kernel
    grind

/-- `p = 1/2`, base cost `1`, marginal cost `1/5`, no overhead. -/
def tie : Renewal := ⟨1 / 2, 1, 1 / 5, 0⟩

theorem tie_ok : tie.Ok := by constructor <;> decide +kernel

/-- The best length need not be unique: here `1` and `2` tie for the maximum. -/
theorem tie_values : tie.rate 1 = 5 / 4 ∧ tie.rate 2 = 5 / 4 ∧ ∀ k, tie.rate k ≤ 5 / 4 := by
  refine ⟨by decide +kernel, by decide +kernel, fun k => ?_⟩
  by_cases h : k = 0
  · subst h; decide +kernel
  · have h1 := rate_le_of_g_nonpos tie_ok (m := 1) (by omega) (by decide +kernel) (k - 1)
    rw [show 1 + (k - 1) = k by omega] at h1
    have h2 : tie.rate 1 = 5 / 4 := by decide +kernel
    grind

/-! ## Trials and successes -/

/-- The mean of `f` under the geometric law cut off at `k`: `j < k` has weight `p^j (1 - p)` and `k`
has weight `p^k`. -/
def mean (p : Rat) (k : Nat) (f : Nat → Rat) : Rat :=
  sum (fun j : Fin k => p ^ j.val * (1 - p) * f j.val) + p ^ k * f k

theorem mean_one (p : Rat) (k : Nat) : mean p k (fun _ => 1) = 1 := by
  induction k with
  | zero => simp [mean, sum]; grind
  | succ k ih =>
    unfold mean at ih ⊢
    simp only [sum, Fin.val_castSucc, Fin.val_last]
    rw [Rat.pow_succ]; grind

/-- The number of trials for `a` successes is `min k (a + 1)`. -/
def trials (k a : Nat) : Rat := ((min k (a + 1) : Nat) : Rat)

/-- The sum over `j < k` when the values do not depend on the cut-off. -/
theorem mean_trials_eq (p : Rat) (k : Nat) :
    mean p k (trials k) = sum (fun j : Fin k => p ^ j.val * (1 - p) * ((j.val : Rat) + 1)) +
      p ^ k * k := by
  unfold mean trials
  rw [show min k (k + 1) = k by omega]
  congr 1
  refine sum_congr fun j => ?_
  rw [show min k (j.val + 1) = j.val + 1 by omega, Rat.natCast_add]; rfl

/-- The mean number of trials is `1 + p + ... + p^(k-1)`. -/
theorem mean_trials (p : Rat) (k : Nat) :
    mean p k (trials k) = sum fun j : Fin k => p ^ j.val := by
  rw [mean_trials_eq]
  induction k with
  | zero => simp only [sum]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | succ k ih =>
    simp only [sum, Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [← ih, Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind

/-- **Mean successes are `p` times mean trials**, for every rational `p` and every cut-off `k`. -/
theorem mean_successes (p : Rat) (k : Nat) :
    mean p k (fun a => a) = p * mean p k (trials k) := by
  rw [mean_trials]
  induction k with
  | zero => simp only [mean, sum]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | succ k ih =>
    unfold mean at ih ⊢
    simp only [sum, Fin.val_castSucc, Fin.val_last]
    rw [Rat.mul_add, ← ih, Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    grind

/-- The ratio of the two means is exactly `p`. -/
theorem ratio_of_means {p : Rat} (hp : 0 ≤ p) {k : Nat} (hk : 1 ≤ k) :
    mean p k (fun a => a) / mean p k (trials k) = p := by
  have h : 0 < mean p k (trials k) := by
    rw [mean_trials]
    have := le_sum (f := fun j : Fin k => p ^ j.val) (fun j => Rat.pow_nonneg hp) ⟨0, hk⟩
    simp only [Rat.pow_zero] at this
    grind
  rw [mean_successes, Rat.mul_div_cancel (by grind)]

/-- One more trial lowers the mean of the ratios. -/
theorem mean_ratio_succ (p : Rat) {k : Nat} (hk : 1 ≤ k) :
    mean p (k + 1) (fun a => a / trials (k + 1) a) =
      mean p k (fun a => a / trials k a) - p ^ k * (1 - p) / (k + 1) := by
  have e : ∀ m, 1 ≤ m → mean p m (fun a => a / trials m a) =
      sum (fun j : Fin m => p ^ j.val * (1 - p) * ((j.val : Rat) / (j.val + 1))) + p ^ m := by
    intro m hm
    unfold mean trials
    have hm' : (m : Rat) ≠ 0 := by
      have : (0 : Rat) < m := by exact_mod_cast hm
      grind
    dsimp only
    rw [show min m (m + 1) = m by omega, show (m : Rat) / m = 1 by grind, Rat.mul_one]
    congr 1
    refine sum_congr fun j => ?_
    rw [show min m (j.val + 1) = j.val + 1 by omega, Rat.natCast_add]; rfl
  rw [e _ hk, e _ (by omega)]
  simp only [sum, Fin.val_castSucc, Fin.val_last]
  have h1 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have h2 : (k : Rat) + 1 ≠ 0 := by grind
  rw [show (k : Rat) / (k + 1) = 1 - 1 / (k + 1) by grind, Rat.pow_succ]
  grind

/-- **The mean of the ratios is too small**, strictly, for every `k >= 2`. -/
theorem mean_of_ratios_lt {p : Rat} (hp : 0 < p) (hp1 : p < 1) (n : Nat) :
    mean p (n + 2) (fun a => a / trials (n + 2) a) < p := by
  have step : ∀ k, 1 ≤ k → mean p (k + 1) (fun a => a / trials (k + 1) a) <
      mean p k (fun a => a / trials k a) := fun k hk => by
    rw [mean_ratio_succ p hk]
    have h1 : (0 : Rat) ≤ k := Rat.natCast_nonneg
    have h2 : 0 < p ^ k * (1 - p) / (k + 1) := by
      rw [Rat.lt_div_iff (by grind), Rat.zero_mul]
      exact Rat.mul_pos (Rat.pow_pos hp) (by grind)
    grind
  have base : mean p 1 (fun a => a / trials 1 a) = p := by
    simp [mean, trials, sum]; grind
  induction n with
  | zero => have := step 1 (by omega); rw [base] at this; exact this
  | succ n ih => have := step (n + 2) (by omega); grind

/-- At `p = 3/4` and `k = 3` the mean of the ratios is `39/64`, and the ratio of the means is
`3/4`. -/
theorem ratio_example : mean (3 / 4) 3 (fun a => a / trials 3 a) = 39 / 64 ∧
    mean (3 / 4) 3 (fun a => a) / mean (3 / 4) 3 (trials 3) = 3 / 4 ∧
    (39 / 64 : Rat) < 3 / 4 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Renewal
end ScaledCreditCoupling
