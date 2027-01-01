import HallGrassmannian.QuadraticForms

/-!
# The nuclear norm through factorizations

The nuclear norm of `X` is the smallest value of `(‖L‖² + ‖R‖²) / 2` over all factorizations
`X = L Rᵀ`. Over the rationals the smallest value may only be approached, so `NucLe X c` asks for
factorizations of cost below every number larger than `c`. Weak duality with contractions, the
triangle inequality and an explicit descent step are proved here.
-/

namespace HallGrassmannian

section
variable {j k l m n r : Nat}

/-- The nuclear norm of `X` is less than `c`: some factorization costs less than `c`. -/
def NucLt (X : Mat m n) (c : Rat) : Prop :=
  ∃ (k : Nat) (L : Mat m k) (R : Mat n k), mm L (tr R) = X ∧ fsq L + fsq R < 2 * c

/-- The nuclear norm of `X` is at most `c`. -/
def NucLe (X : Mat m n) (c : Rat) : Prop := ∀ c', c < c' → NucLt X c'

theorem nucLe_of_factor {X : Mat m n} {c : Rat} (L : Mat m k) (R : Mat n k)
    (h : mm L (tr R) = X) (hc : fsq L + fsq R ≤ 2 * c) : NucLe X c :=
  fun c' hc' => ⟨k, L, R, h, by grind⟩

theorem NucLt.le {X : Mat m n} {c : Rat} (h : NucLt X c) : NucLe X c := fun c' hc' => by
  obtain ⟨k, L, R, h1, h2⟩ := h; exact ⟨k, L, R, h1, by grind⟩

/-- A contraction pairs with `X` to less than the cost of any factorization. -/
theorem NucLt.dual {X : Mat m n} {c : Rat} (h : NucLt X c) {W : Mat m n} (hW : BoundSq W 1) :
    ip W X < c := by
  obtain ⟨k, L, R, h1, h2⟩ := h
  have h3 := hW.ip_factor L R
  rw [h1] at h3
  have h4 := four_mul_le (fsq L) (fsq R)
  have := abs_le_of_sq (g := 2 * ip W X) (c := fsq L + fsq R)
    (by have := fsq_nonneg L; have := fsq_nonneg R; grind) (by grind)
  grind

/-- Weak duality between the nuclear norm and contractions. -/
theorem NucLe.dual {X : Mat m n} {c : Rat} (h : NucLe X c) {W : Mat m n} (hW : BoundSq W 1) :
    ip W X ≤ c := by
  apply Classical.byContradiction
  intro hn
  have := (h (ip W X) (by grind)).dual hW
  grind

theorem not_nucLt_of_nucLe_dual {X : Mat m n} {c : Rat} {W : Mat m n} (hW : BoundSq W 1)
    (h : c ≤ ip W X) : ¬ NucLt X c := fun hn => by have := hn.dual hW; grind

/-! ### Concatenation of factors -/

/-- Columns of `A` followed by columns of `B`. -/
def hcat (A : Mat m j) (B : Mat m k) : Mat m (j + k) := fun i t =>
  if h : t.val < j then A i ⟨t.val, h⟩ else B i ⟨t.val - j, by omega⟩

theorem fsum_split (f : Fin j → Rat) (g : Fin k → Rat) :
    ∑ t : Fin (j + k), (if h : t.val < j then f ⟨t.val, h⟩ else g ⟨t.val - j, by omega⟩) =
      ∑ t, f t + ∑ t, g t := by
  induction k with
  | zero =>
    have e : ∑ t : Fin 0, g t = 0 := by simp [List.finRange_zero]
    rw [e]
    have : ∑ t : Fin j, f t + 0 = ∑ t : Fin j, f t := by grind
    rw [this]
    exact fsum_congr (n := j) fun t => by simp [t.isLt]
  | succ k ih =>
    rw [fsum_succ_last g, ← Rat.add_assoc, ← ih fun t => g t.castSucc]
    refine (fsum_succ_last (n := j + k) _).trans ?_
    congr 1
    have : ¬ (j + k < j) := by omega
    simp only [Fin.val_last, this, dite_false]
    congr 1
    exact Fin.ext (by simp)

theorem fsq_hcat (A : Mat m j) (B : Mat m k) : fsq (hcat A B) = fsq A + fsq B := by
  simp only [fsq, ip, dot]
  rw [← sum_add]
  refine fsum_congr fun i => ?_
  rw [← fsum_split]
  exact fsum_congr fun t => by simp only [hcat]; split <;> rfl

theorem mm_hcat (A : Mat m j) (B : Mat m k) (C : Mat n j) (D : Mat n k) :
    mm (hcat A B) (tr (hcat C D)) = mm A (tr C) + mm B (tr D) := by
  funext p q
  simp only [mm, tr, madd_apply, add_apply]
  rw [← fsum_split]
  exact fsum_congr fun t => by simp only [hcat]; split <;> rfl

/-- The nuclear norm satisfies the triangle inequality. -/
theorem NucLt.add {X Y : Mat m n} {c d : Rat} (hX : NucLt X c) (hY : NucLt Y d) :
    NucLt (X + Y) (c + d) := by
  obtain ⟨j, L, R, h1, h2⟩ := hX
  obtain ⟨k, L', R', h3, h4⟩ := hY
  exact ⟨j + k, hcat L L', hcat R R', by rw [mm_hcat, h1, h3], by
    rw [fsq_hcat, fsq_hcat]; grind⟩

/-! ### Products and scalars -/

theorem mm_add_left (A B : Mat m k) (C : Mat k n) : mm (A + B) C = mm A C + mm B C :=
  mat_ext fun x => by simp only [mm_mv, add_mv]
theorem mm_sub_left (A B : Mat m k) (C : Mat k n) : mm (A - B) C = mm A C - mm B C :=
  mat_ext fun x => by simp only [mm_mv, sub_mv]
theorem mm_smul_left (c : Rat) (A : Mat m k) (C : Mat k n) : mm (c * A) C = c * mm A C :=
  mat_ext fun x => by simp only [mm_mv, smul_mv]
theorem mm_add_right (A : Mat m k) (B C : Mat k n) : mm A (B + C) = mm A B + mm A C :=
  mat_ext fun x => by simp only [mm_mv, add_mv, mv_add]
theorem mm_sub_right (A : Mat m k) (B C : Mat k n) : mm A (B - C) = mm A B - mm A C :=
  mat_ext fun x => by simp only [mm_mv, sub_mv, mv_sub]
theorem mm_smul_right (c : Rat) (A : Mat m k) (C : Mat k n) : mm A (c * C) = c * mm A C :=
  mat_ext fun x => by simp only [mm_mv, smul_mv, mv_smul]
theorem mm_assoc (A : Mat m j) (B : Mat j k) (C : Mat k n) : mm (mm A B) C = mm A (mm B C) :=
  mat_ext fun x => by simp only [mm_mv]
@[simp] theorem one_mm (A : Mat m n) : mm one A = A := mat_ext fun x => by simp only [mm_mv, one_mv]
@[simp] theorem mm_one (A : Mat m n) : mm A one = A := mat_ext fun x => by simp only [mm_mv, one_mv]

theorem fsq_add (A B : Mat m n) : fsq (A + B) = fsq A + 2 * ip A B + fsq B := by
  simp only [fsq, ip_add_left, ip_add_right, ip_comm B A]; grind
theorem fsq_sub (A B : Mat m n) : fsq (A - B) = fsq A - 2 * ip A B + fsq B := by
  simp only [fsq, ip_sub_left, ip_sub_right, ip_comm B A]; grind
theorem fsq_smul (c : Rat) (A : Mat m n) : fsq (c * A) = c * c * fsq A := by
  simp only [fsq, ip_smul_left, ip_smul_right]; grind

/-- The step used by the descent: `gain / (gain + cost)`. -/
def stepSize (b q : Rat) : Rat := b / (b + q)

theorem stepSize_spec {b q : Rat} (hb : 0 < b) (hq : 0 ≤ q) :
    0 < stepSize b q ∧ stepSize b q * stepSize b q * q < b := by
  have hs : 0 < b + q := by grind
  refine ⟨div_pos' hb hs, ?_⟩
  have hss := Rat.mul_pos hs hs
  have e : stepSize b q * stepSize b q * q = b * b * q / ((b + q) * (b + q)) := by
    simp only [stepSize]; grind
  rw [e, div_lt_iff' hss]
  have h1 := Rat.mul_pos hb (Rat.mul_pos hb hb)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt hb)) hq
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hb) hq) hq
  grind

/-- **Explicit descent step.** Let `M = L Rᵀ` and let the direction be
`Δ = L Hᵀ + G Rᵀ + L₀ R₀ᵀ`. If the gain `-(⟨L, G⟩ + ⟨R, H⟩)` exceeds the cost
`(‖L₀‖² + ‖R₀‖²) / 2`, then `M + τ² Δ` has a rational factorization cheaper than `(L, R)` for an
explicit rational `τ > 0`. No limit and no inverse is used. -/
theorem factor_descent (L G : Mat m r) (R H : Mat n r) (L₀ : Mat m k) (R₀ : Mat n k)
    (hb : 0 < -(ip L G + ip R H) - (fsq L₀ + fsq R₀) / 2) :
    ∃ τ : Rat, 0 < τ ∧
      NucLt (mm L (tr R) + τ * τ * (mm L (tr H) + mm G (tr R) + mm L₀ (tr R₀)))
        ((fsq L + fsq R) / 2) := by
  have hG := fsq_nonneg G
  have hH := fsq_nonneg H
  obtain ⟨h1, h2⟩ := stepSize_spec hb (q := fsq G + fsq H) (by grind)
  generalize stepSize _ _ = τ at h1 h2
  refine ⟨τ, h1, (r + k) + r, hcat (hcat (L + τ * τ * G) (τ * L₀)) (τ * τ * G),
    hcat (hcat (R + τ * τ * H) (τ * R₀)) ((-(τ * τ)) * H), ?_, ?_⟩
  · rw [mm_hcat, mm_hcat]
    refine mat_ext fun x => ?_
    simp only [tr_add, tr_smul, mm_add_left, mm_add_right, mm_smul_left, mm_smul_right, add_mv,
      smul_mv]
    funext i
    simp only [add_apply, smul_apply]
    grind
  · simp only [fsq_hcat, fsq_add, fsq_smul, ip_smul_right]
    have h3 := Rat.mul_pos (a := τ * τ) (Rat.mul_pos h1 h1)
      (b := -(ip L G + ip R H) - (fsq L₀ + fsq R₀) / 2 - τ * τ * (fsq G + fsq H)) (by grind)
    grind

end

end HallGrassmannian
