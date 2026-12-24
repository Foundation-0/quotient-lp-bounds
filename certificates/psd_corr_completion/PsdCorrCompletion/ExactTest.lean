import PsdCorrCompletion.Core

/-!
# An exact decision procedure for positive (semi)definiteness

Eliminate the last variable, look at the pivot, repeat. Over the rationals every step is exact, so
the procedure decides `IsPsd` and `IsPd`. The instances at the end let `decide +kernel` prove or
refute positive (semi)definiteness of a concrete rational matrix inside the Lean kernel.
-/

namespace PsdCorrCompletion

variable {n : Nat}

/-- The matrix without its last row and column. -/
def lead (A : Mat (n + 1)) : Mat n := fun i j => A i.castSucc j.castSucc

/-- The Schur complement of the last diagonal entry. -/
def schur (A : Mat (n + 1)) : Mat n := fun i j =>
  A i.castSucc j.castSucc -
    A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc / A (Fin.last n) (Fin.last n)

/-- Elimination with positive pivots. -/
def pdTest : {n : Nat} → Mat n → Bool
  | 0, _ => true
  | n + 1, A => decide (0 < A (Fin.last n) (Fin.last n)) && pdTest (schur A)

/-- Elimination with positive pivots, or a zero pivot whose whole row is zero. -/
def psdTest : {n : Nat} → Mat n → Bool
  | 0, _ => true
  | n + 1, A =>
    if 0 < A (Fin.last n) (Fin.last n) then psdTest (schur A)
    else decide (A (Fin.last n) (Fin.last n) = 0) &&
      decide (∀ i : Fin n, A i.castSucc (Fin.last n) = 0) && psdTest (lead A)

/-- The vector `v` followed by `x`. -/
def snoc (v : Vec n) (x : Rat) : Vec (n + 1) := fun i => if h : i.1 < n then v ⟨i.1, h⟩ else x

@[simp] theorem snoc_castSucc (v : Vec n) (x : Rat) (i : Fin n) : snoc v x i.castSucc = v i := by
  simp [snoc]
@[simp] theorem snoc_last (v : Vec n) (x : Rat) : snoc v x (Fin.last n) = x := by simp [snoc]

/-- Expansion of the quadratic form along the last coordinate. -/
theorem quadForm_last {A : Mat (n + 1)} (hA : IsSym A) (v : Vec (n + 1)) :
    quadForm A v = quadForm (lead A) (fun i => v i.castSucc) +
      2 * v (Fin.last n) * (∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc)) +
        A (Fin.last n) (Fin.last n) * (v (Fin.last n) * v (Fin.last n)) := by
  have h1 : (∑ i : Fin n, ∑ j, (v i.castSucc * A i.castSucc j * v j)) =
      quadForm (lead A) (fun i => v i.castSucc) +
        v (Fin.last n) * ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc) := by
    rw [quadForm, ← fsum_mul_left, ← fsum_add]
    refine fsum_congr fun i => ?_
    rw [fsum_succ]; simp only [lead]; grind
  have h2 : (∑ j : Fin n, (v (Fin.last n) * A (Fin.last n) j.castSucc * v j.castSucc)) =
      v (Fin.last n) * ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc) := by
    rw [← fsum_mul_left]
    exact fsum_congr fun j => by rw [hA (Fin.last n) j.castSucc]; grind
  rw [quadForm, fsum_succ, h1, fsum_succ, h2]; grind

/-- Completing the square in the last coordinate. -/
theorem quadForm_schur {A : Mat (n + 1)} (hA : IsSym A)
    (hp : 0 < A (Fin.last n) (Fin.last n)) (v : Vec (n + 1)) :
    A (Fin.last n) (Fin.last n) * quadForm A v =
      A (Fin.last n) (Fin.last n) * quadForm (schur A) (fun i => v i.castSucc) +
        (A (Fin.last n) (Fin.last n) * v (Fin.last n) +
            ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc)) *
          (A (Fin.last n) (Fin.last n) * v (Fin.last n) +
            ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc)) := by
  have h : quadForm (lead A) (fun i => v i.castSucc) =
      quadForm (schur A) (fun i => v i.castSucc) + (1 / A (Fin.last n) (Fin.last n)) *
        quadForm (fun i j => A i.castSucc (Fin.last n) * A j.castSucc (Fin.last n))
          (fun i => v i.castSucc) := by
    rw [quadForm, quadForm, quadForm, ← dsum_mul_left, ← dsum_add]
    refine dsum_congr fun i j => ?_
    simp only [lead, schur]
    rw [hA (Fin.last n) j.castSucc]; grind
  rw [quadForm_last hA, h, quadForm_outer]; grind

theorem lead_isSym {A : Mat (n + 1)} (hA : IsSym A) : IsSym (lead A) := fun _ _ => hA _ _

theorem schur_isSym {A : Mat (n + 1)} (hA : IsSym A) : IsSym (schur A) := fun i j => by
  simp only [schur]
  rw [hA i.castSucc j.castSucc, hA i.castSucc (Fin.last n), hA (Fin.last n) j.castSucc]; grind

theorem quadForm_zero (A : Mat n) : quadForm A (fun _ => 0) = 0 := by
  refine (fsum_congr fun i => ?_).trans fsum_const_zero
  refine (fsum_congr fun j => ?_).trans fsum_const_zero
  grind

theorem fsum_mul_zero (f : Fin n → Rat) : (∑ i, (f i * 0)) = 0 := by
  refine (fsum_congr fun i => ?_).trans fsum_const_zero
  grind

/-- The quadratic form at the last unit vector. -/
theorem quadForm_unit_last {A : Mat (n + 1)} (hA : IsSym A) :
    quadForm A (snoc (fun _ => 0) 1) = A (Fin.last n) (Fin.last n) := by
  rw [quadForm_last hA]
  simp only [snoc_castSucc, snoc_last, quadForm_zero, fsum_mul_zero]; grind

/-- The best last coordinate leaves the Schur complement. -/
theorem quadForm_schur_opt {A : Mat (n + 1)} (hA : IsSym A)
    (hp : 0 < A (Fin.last n) (Fin.last n)) (v : Vec n) :
    quadForm A (snoc v (-(∑ i : Fin n, (A i.castSucc (Fin.last n) * v i)) /
      A (Fin.last n) (Fin.last n))) = quadForm (schur A) v := by
  have h := quadForm_schur hA hp (snoc v (-(∑ i : Fin n, (A i.castSucc (Fin.last n) * v i)) /
      A (Fin.last n) (Fin.last n)))
  simp only [snoc_castSucc, snoc_last] at h
  have h1 : A (Fin.last n) (Fin.last n) *
      (-(∑ i : Fin n, (A i.castSucc (Fin.last n) * v i)) / A (Fin.last n) (Fin.last n)) =
        -(∑ i : Fin n, (A i.castSucc (Fin.last n) * v i)) := by grind
  rw [h1] at h
  have h2 : A (Fin.last n) (Fin.last n) * (quadForm A (snoc v
      (-(∑ i : Fin n, (A i.castSucc (Fin.last n) * v i)) / A (Fin.last n) (Fin.last n))) -
        quadForm (schur A) v) = 0 := by grind
  rcases Rat.mul_eq_zero.1 h2 with h3 | h3 <;> grind

theorem nonneg_of_mul_nonneg {p x : Rat} (hp : 0 < p) (h : 0 ≤ p * x) : 0 ≤ x := by
  apply Classical.byContradiction
  intro hx
  have := Rat.mul_pos hp (show 0 < -x by grind)
  grind

theorem pos_of_mul_pos {p x : Rat} (hp : 0 < p) (h : 0 < p * x) : 0 < x := by
  apply Classical.byContradiction
  intro hx
  have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ -x by grind)
  grind

/-- A positive pivot reduces positive definiteness to the Schur complement. -/
theorem isPd_step {A : Mat (n + 1)} (hA : IsSym A) :
    IsPd A ↔ 0 < A (Fin.last n) (Fin.last n) ∧ IsPd (schur A) := by
  constructor
  · intro h
    have hp : 0 < A (Fin.last n) (Fin.last n) := by
      rw [← quadForm_unit_last hA]
      exact h.2 _ ⟨Fin.last n, by simp only [snoc_last]; grind⟩
    refine ⟨hp, schur_isSym hA, fun v ⟨i, hi⟩ => ?_⟩
    rw [← quadForm_schur_opt hA hp]
    exact h.2 _ ⟨i.castSucc, by simpa only [snoc_castSucc] using hi⟩
  · intro ⟨hp, h⟩
    refine ⟨hA, fun v ⟨i, hi⟩ => pos_of_mul_pos hp ?_⟩
    rw [quadForm_schur hA hp]
    by_cases h0 : ∃ i : Fin n, v i.castSucc ≠ 0
    · have h1 := Rat.mul_pos hp (h.2 (fun i => v i.castSucc) h0)
      have h2 := sq_nonneg (A (Fin.last n) (Fin.last n) * v (Fin.last n) +
            ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc))
      grind
    · have h1 : ∀ i : Fin n, v i.castSucc = 0 := fun i =>
        Classical.byContradiction fun hi => h0 ⟨i, hi⟩
      have h2 : v (Fin.last n) ≠ 0 := by
        revert hi
        refine Fin.lastCases (fun h => h) (fun i hi => absurd (h1 i) hi) i
      simp only [h1, quadForm_zero, fsum_mul_zero]
      have h3 := sq_pos (show A (Fin.last n) (Fin.last n) * v (Fin.last n) + 0 ≠ 0 from fun h => by
        rcases Rat.mul_eq_zero.1 (show A (Fin.last n) (Fin.last n) * v (Fin.last n) = 0 by grind)
          with h4 | h4 <;> grind)
      grind

theorem isPd_iff_pdTest : ∀ {n : Nat} {A : Mat n}, IsSym A → (IsPd A ↔ pdTest A = true)
  | 0, _, hA => ⟨fun _ => rfl, fun _ => ⟨hA, fun _ ⟨i, _⟩ => i.elim0⟩⟩
  | n + 1, A, hA => by
    rw [isPd_step hA, isPd_iff_pdTest (schur_isSym hA)]
    simp only [pdTest, Bool.and_eq_true, decide_eq_true_eq]

/-- The unit vector `e_i`. -/
def unit (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

theorem fsum_unit (i : Fin n) (f : Fin n → Rat) : (∑ j, (f j * unit i j)) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [fsum_succ]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have : (∑ j : Fin n, (f j.castSucc * unit (Fin.last n) j.castSucc)) = 0 := by
        refine (fsum_congr fun j => ?_).trans fsum_const_zero
        have h : j.castSucc ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h
          have := j.isLt
          simp at *; omega
        simp only [unit, h, ite_false]; grind
      rw [this]; simp only [unit, ite_true]; grind
    · have h1 : Fin.last n ≠ i.castSucc := fun h => by
        have := congrArg Fin.val h
        have := i.isLt
        simp at *; omega
      have h2 : (∑ j : Fin n, (f j.castSucc * unit i.castSucc j.castSucc)) =
          ∑ j : Fin n, (f j.castSucc * unit i j) := fsum_congr fun j => by
        simp only [unit, Fin.castSucc_inj]
      rw [h2, ih i fun j => f j.castSucc]
      simp only [unit, h1, ite_false]; grind

theorem isPsd_step_zero {A : Mat (n + 1)} (hA : IsSym A)
    (hp : ¬ 0 < A (Fin.last n) (Fin.last n)) :
    IsPsd A ↔ (A (Fin.last n) (Fin.last n) = 0 ∧ ∀ i : Fin n, A i.castSucc (Fin.last n) = 0) ∧
      IsPsd (lead A) := by
  constructor
  · intro h
    have h0 : A (Fin.last n) (Fin.last n) = 0 := by
      have := h.2 (snoc (fun _ => 0) 1)
      rw [quadForm_unit_last hA] at this; grind
    refine ⟨⟨h0, fun i => ?_⟩, lead_isSym hA, fun v => ?_⟩
    · apply Classical.byContradiction
      intro hi
      have h1 := h.2 (snoc (unit i)
        (-(quadForm (lead A) (unit i) + 1) / (2 * A i.castSucc (Fin.last n))))
      rw [quadForm_last hA] at h1
      simp only [snoc_castSucc, snoc_last, h0, fsum_unit] at h1
      have h2 : -(quadForm (lead A) (unit i) + 1) / (2 * A i.castSucc (Fin.last n)) *
          A i.castSucc (Fin.last n) = -(quadForm (lead A) (unit i) + 1) / 2 := by grind
      grind
    · have h1 := h.2 (snoc v 0)
      rw [quadForm_last hA] at h1
      simp only [snoc_castSucc, snoc_last] at h1
      grind
  · intro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨hA, fun v => ?_⟩
    have h3 := h2.2 fun i => v i.castSucc
    have h4 : (∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc)) = 0 := by
      refine (fsum_congr fun i => ?_).trans fsum_const_zero
      rw [h1 i]; grind
    rw [quadForm_last hA, h4, h0]; grind

theorem isPsd_step_pos {A : Mat (n + 1)} (hA : IsSym A)
    (hp : 0 < A (Fin.last n) (Fin.last n)) : IsPsd A ↔ IsPsd (schur A) := by
  constructor
  · intro h
    refine ⟨schur_isSym hA, fun v => ?_⟩
    rw [← quadForm_schur_opt hA hp]
    exact h.2 _
  · intro h
    refine ⟨hA, fun v => nonneg_of_mul_nonneg hp ?_⟩
    rw [quadForm_schur hA hp]
    have h1 := Rat.mul_nonneg (show 0 ≤ A (Fin.last n) (Fin.last n) by grind)
      (h.2 fun i => v i.castSucc)
    have h2 := sq_nonneg (A (Fin.last n) (Fin.last n) * v (Fin.last n) +
            ∑ i : Fin n, (A i.castSucc (Fin.last n) * v i.castSucc))
    grind

theorem isPsd_iff_psdTest : ∀ {n : Nat} {A : Mat n}, IsSym A → (IsPsd A ↔ psdTest A = true)
  | 0, _, hA => ⟨fun _ => rfl, fun _ => ⟨hA, fun _ => by
      simp only [quadForm, fsum_zero]; grind⟩⟩
  | n + 1, A, hA => by
    by_cases hp : 0 < A (Fin.last n) (Fin.last n)
    · rw [isPsd_step_pos hA hp, isPsd_iff_psdTest (schur_isSym hA)]
      simp only [psdTest, hp, ite_true]
    · rw [isPsd_step_zero hA hp, isPsd_iff_psdTest (lead_isSym hA)]
      simp only [psdTest, hp, ite_false, Bool.and_eq_true, decide_eq_true_eq]

/-- **Exact test.** A rational matrix is positive definite exactly when it is symmetric and
elimination meets only positive pivots. -/
theorem isPd_iff (A : Mat n) : IsPd A ↔ IsSym A ∧ pdTest A = true :=
  ⟨fun h => ⟨h.1, (isPd_iff_pdTest h.1).1 h⟩, fun h => (isPd_iff_pdTest h.1).2 h.2⟩

/-- The same for positive semidefinite matrices, where a zero pivot needs a zero row. -/
theorem isPsd_iff (A : Mat n) : IsPsd A ↔ IsSym A ∧ psdTest A = true :=
  ⟨fun h => ⟨h.1, (isPsd_iff_psdTest h.1).1 h⟩, fun h => (isPsd_iff_psdTest h.1).2 h.2⟩

instance (A : Mat n) : Decidable (IsSym A) := inferInstanceAs (Decidable (∀ i j, A i j = A j i))
instance (A : Mat n) : Decidable (IsUnitDiag A) := inferInstanceAs (Decidable (∀ i, A i i = 1))
instance (A : Mat n) : Decidable (IsPd A) := decidable_of_iff _ (isPd_iff A).symm
instance (A : Mat n) : Decidable (IsPsd A) := decidable_of_iff _ (isPsd_iff A).symm
instance {m : Nat} (E : RectMask m n) (M X : Rect m n) : Decidable (Agrees E M X) :=
  inferInstanceAs (Decidable (∀ i j, E i j = true → X i j = M i j))
instance {m : Nat} (E : RectMask m n) (Z : Rect m n) : Decidable (Supported E Z) :=
  inferInstanceAs (Decidable (∀ i j, E i j = false → Z i j = 0))

end PsdCorrCompletion
