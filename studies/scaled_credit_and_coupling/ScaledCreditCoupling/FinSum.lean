/-!
# Finite sums of rational numbers

Sums over `Fin n`, with the rules needed for vectors, matrices and finite distributions.
-/

namespace ScaledCreditCoupling

theorem div_le_iff_le_mul {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [← Rat.not_lt, Rat.lt_div_iff hc, Rat.not_lt]

theorem le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem sq_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  rcases Rat.mul_eq_zero.1 h with h | h <;> exact h

/-- `f 0 + ... + f (n - 1)`. -/
def sum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : sum f = sum g := by
  rw [funext h]

@[simp] theorem sum_zero (n : Nat) : sum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind

theorem sum_add {n : Nat} (f g : Fin n → Rat) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem mul_sum {n : Nat} (c : Rat) (f : Fin n → Rat) : c * sum f = sum (fun i => c * f i) := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ← ih]; grind

theorem sum_mul {n : Nat} (c : Rat) (f : Fin n → Rat) : sum f * c = sum (fun i => f i * c) := by
  rw [Rat.mul_comm, mul_sum]; exact sum_congr fun i => Rat.mul_comm _ _

theorem sum_neg {n : Nat} (f : Fin n → Rat) : sum (fun i => -f i) = -sum f := by
  have := mul_sum (-1) f
  rw [sum_congr (g := fun i => -1 * f i) fun i => by grind]
  grind

theorem sum_sub {n : Nat} (f g : Fin n → Rat) : sum (fun i => f i - g i) = sum f - sum g := by
  have := sum_add f (fun i => -g i)
  rw [sum_neg] at this
  rw [sum_congr (g := fun i => f i + -g i) fun i => by grind]
  grind

theorem sum_div {n : Nat} (c : Rat) (f : Fin n → Rat) : sum (fun i => f i / c) = sum f / c := by
  rw [Rat.div_def, sum_mul]
  exact sum_congr fun i => Rat.div_def _ _

theorem sum_comm {m n : Nat} (f : Fin m → Fin n → Rat) :
    sum (fun i => sum (f i)) = sum (fun j => sum fun i => f i j) := by
  induction m with
  | zero => simp [sum]
  | succ m ih => simp only [sum, sum_add, ih fun i => f i.castSucc]

theorem sum_le_sum {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 := ih fun i => h i.castSucc
    have h2 := h (Fin.last n)
    simp only [sum]; grind

theorem sum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  have := sum_le_sum h
  rwa [sum_zero] at this

theorem le_sum {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ sum f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have h1 := sum_nonneg fun i => h i.castSucc
    have h2 := h (Fin.last n)
    simp only [sum]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · grind
    · have := ih (fun i => h i.castSucc) j
      grind

theorem eq_zero_of_sum_eq_zero {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (h0 : sum f = 0)
    (i : Fin n) : f i = 0 := by
  have h1 := le_sum h i
  have h2 := h i
  grind

theorem sum_pos {n : Nat} {f : Fin n → Rat} (hn : 0 < n) (h : ∀ i, 0 < f i) : 0 < sum f := by
  have h1 := le_sum (fun i => Rat.le_of_lt (h i)) ⟨0, hn⟩
  have h2 := h ⟨0, hn⟩
  grind

/-- A sum with one nonzero term. -/
theorem sum_ite_eq {n : Nat} (i : Fin n) (f : Fin n → Rat) :
    sum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [sum]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [sum_congr (g := fun _ => 0) fun j => by
        have : Fin.last n ≠ j.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [this]]
      simp only [sum_zero, ite_true]; grind
    · have h1 := ih j fun i => f i.castSucc
      have h2 : j.castSucc ≠ Fin.last n := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Fin.castSucc_inj, h2, ite_false, h1]; grind

/-- A sum over `m + n` places splits into the first `m` and the last `n`. -/
theorem sum_split {m n : Nat} (f : Fin (m + n) → Rat) :
    sum f = sum (fun i => f (Fin.castAdd n i)) + sum (fun j => f (Fin.natAdd m j)) := by
  induction n with
  | zero => simp only [sum]; exact (Rat.add_zero _).symm
  | succ n ih =>
    have h := ih fun i => f i.castSucc
    show sum (n := m + n) (fun i => f i.castSucc) + f (Fin.last (m + n)) = _
    rw [h, Rat.add_assoc]
    rfl

/-- Products of sums compare when all products of terms do. -/
theorem sum_mul_sum_le {m n : Nat} {f f' : Fin m → Rat} {g g' : Fin n → Rat} {c : Rat}
    (h : ∀ i j, f i * g j ≤ c * (f' i * g' j)) : sum f * sum g ≤ c * (sum f' * sum g') := by
  have e : ∀ (u : Fin m → Rat) (v : Fin n → Rat),
      sum u * sum v = sum fun i => sum fun j => u i * v j := fun u v => by
    rw [sum_mul]; exact sum_congr fun i => mul_sum _ _
  rw [e, e, mul_sum]
  refine sum_le_sum fun i => ?_
  rw [mul_sum]
  exact sum_le_sum fun j => h i j

end ScaledCreditCoupling
