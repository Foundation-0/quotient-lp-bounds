import HallGrassmannian.CoreRatMatrix

/-!
# Squared operator bounds and positive matrices

`BoundSq W s` says that the squared operator norm of `W` is at most `s`. Everything is stated for
squares, so rational numbers are enough. The file also has positive matrices, the Loewner order,
positivity tests of order two and lower bounds that come from a pairing with a factored matrix.
-/

namespace HallGrassmannian

section
variable {k m n : Nat}

/-- The squared operator norm of `W` is at most `s`. -/
def BoundSq (W : Mat m n) (s : Rat) : Prop := 0 ≤ s ∧ ∀ x, nsq (mv W x) ≤ s * nsq x

/-- Nonnegative quadratic form. -/
def isPSD (A : Mat n n) : Prop := ∀ x, 0 ≤ dot x (mv A x)

/-- Strictly positive quadratic form. -/
def isPD (A : Mat n n) : Prop := ∀ x, x ≠ vzero → 0 < dot x (mv A x)

/-- Loewner order: `B - A` is nonnegative. -/
def LoewnerLE (A B : Mat n n) : Prop := isPSD (B - A)

/-- Strict Loewner order: `B - A` is positive. -/
def LoewnerLT (A B : Mat n n) : Prop := isPD (B - A)

theorem isPD.psd {A : Mat n n} (h : isPD A) : isPSD A := fun x => by
  by_cases hx : x = vzero
  · subst hx; simp
  · exact Rat.le_of_lt (h x hx)

theorem BoundSq.mono {W : Mat m n} {s t : Rat} (h : BoundSq W s) (hst : s ≤ t) : BoundSq W t :=
  ⟨Rat.le_trans h.1 hst, fun x => by
    have := h.2 x
    have := Rat.mul_nonneg (a := t - s) (by grind) (nsq_nonneg x); grind⟩

/-- A squared operator bound controls every bilinear value. -/
theorem BoundSq.bilin {W : Mat m n} {s : Rat} (h : BoundSq W s) (x : Vec m) (y : Vec n) :
    dot x (mv W y) * dot x (mv W y) ≤ s * (nsq x * nsq y) := by
  have h1 := cauchy x (mv W y)
  have h2 := Rat.mul_nonneg (a := s * nsq y - nsq (mv W y)) (by have := h.2 y; grind) (nsq_nonneg x)
  grind

/-- Conversely, a bound on all bilinear values is an operator bound. -/
theorem boundSq_of_bilin {W : Mat m n} {s : Rat} (hs : 0 ≤ s)
    (h : ∀ x y, dot x (mv W y) * dot x (mv W y) ≤ s * (nsq x * nsq y)) : BoundSq W s := by
  refine ⟨hs, fun y => ?_⟩
  have h1 := h (mv W y) y
  have h0 := nsq_nonneg (mv W y)
  by_cases hz : nsq (mv W y) = 0
  · have := Rat.mul_nonneg hs (nsq_nonneg y); grind
  · have hp : 0 < nsq (mv W y) := by grind
    apply Rat.le_of_mul_le_mul_left _ hp
    change nsq (mv W y) * nsq (mv W y) ≤ _ at h1
    grind

theorem boundSq_iff_bilin {W : Mat m n} {s : Rat} (hs : 0 ≤ s) :
    BoundSq W s ↔ ∀ x y, dot x (mv W y) * dot x (mv W y) ≤ s * (nsq x * nsq y) :=
  ⟨fun h => h.bilin, boundSq_of_bilin hs⟩

/-- A matrix and its transpose have the same operator bounds. -/
theorem BoundSq.transpose {W : Mat m n} {s : Rat} (h : BoundSq W s) : BoundSq (tr W) s :=
  boundSq_of_bilin h.1 fun x y => by
    have := h.bilin y x
    rw [adjoint, tr_tr, dot_comm]; grind

theorem boundSq_tr {W : Mat m n} {s : Rat} : BoundSq (tr W) s ↔ BoundSq W s :=
  ⟨fun h => by simpa using h.transpose, fun h => h.transpose⟩

theorem BoundSq.two_bilin {W : Mat m n} {s : Rat} (h : BoundSq W s) (x : Vec m) (y : Vec n)
    {t : Rat} (ht : 0 < t) : 2 * dot x (mv W y) ≤ t * nsq x + s * nsq y / t := by
  have h1 := two_dot_le x (mv W y) ht
  have h2 := h.2 y
  have h3 := Rat.mul_nonneg (a := s * nsq y - nsq (mv W y)) (by grind)
    (Rat.le_of_lt (Rat.inv_pos.2 ht))
  have e : (s * nsq y - nsq (mv W y)) * t⁻¹ = s * nsq y / t - nsq (mv W y) / t := by grind
  grind

/-! ### Frobenius products and factors -/

/-- Cauchy-Schwarz for the Frobenius product. -/
theorem ip_cauchy (A B : Mat m n) : ip A B * ip A B ≤ fsq A * fsq B := by
  have h := fsq_nonneg (fsq B * A - ip A B * B)
  simp only [fsq, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ip_comm B A] at h
  have hB := fsq_nonneg B
  have e : fsq B * (fsq A * fsq B - ip A B * ip A B) =
      ip B B * (ip B B * ip A A) - ip A B * (ip B B * ip A B) -
        (ip B B * (ip A B * ip A B) - ip A B * (ip A B * ip B B)) := by simp only [fsq]; grind
  have h' : 0 ≤ fsq B * (fsq A * fsq B - ip A B * ip A B) := by rw [e]; grind
  by_cases h0 : fsq B = 0
  · have hz := fsq_eq_zero h0
    have : ip A B = 0 := by
      rw [← sum_zero (List.finRange m)]
      refine fsum_congr fun i => ?_
      rw [show B i = vzero from funext (hz i), dot_vzero_right]
    rw [this, h0]; simp
  · have hp : 0 < fsq B := by grind
    have := Rat.le_of_mul_le_mul_left (a := 0) (b := fsq A * fsq B - ip A B * ip A B)
      (c := fsq B) (by simpa using h') hp
    grind

theorem fsq_columns (A : Mat m n) : fsq A = ∑ j, nsq (tr A j) := (fsq_tr A).symm

theorem BoundSq.fsq_mm {W : Mat m n} {s : Rat} (h : BoundSq W s) (R : Mat n k) :
    fsq (mm W R) ≤ s * fsq R := by
  rw [fsq_columns, fsq_columns, ← sum_mul_left]
  exact fsum_le fun j => h.2 (tr R j)

/-- A squared operator bound controls the pairing with a factored matrix. -/
theorem BoundSq.ip_factor {W : Mat m n} {s : Rat} (h : BoundSq W s) (L : Mat m k) (R : Mat n k) :
    ip W (mm L (tr R)) * ip W (mm L (tr R)) ≤ s * (fsq L * fsq R) := by
  rw [ip_mm_right, tr_tr]
  have h1 := ip_cauchy (mm W R) L
  have h2 := Rat.mul_nonneg (a := s * fsq R - fsq (mm W R)) (by have := h.fsq_mm R; grind)
    (fsq_nonneg L)
  grind

theorem four_mul_le (a b : Rat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have := sq_nonneg' (a - b); grind

theorem abs_le_of_sq {g c : Rat} (hc : 0 ≤ c) (h : g * g ≤ c * c) : g ≤ c := by
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_nonneg (a := g - c) (b := c) (by grind) hc
  have := Rat.mul_pos (a := g - c) (b := g) (by grind) (by grind)
  grind

theorem sq_le_sq {g c : Rat} (hg : 0 ≤ g) (h : g ≤ c) : g * g ≤ c * c :=
  mul_le_mul' h h hg (by grind)

/-- A pairing value `g` against a matrix with factor cost at most `c` forces the squared operator
norm to be at least `(g / c)²`. -/
theorem BoundSq.lower_of_factor {W : Mat m n} {s : Rat} (h : BoundSq W s) (L : Mat m k)
    (R : Mat n k) {g c : Rat} (hg : ip W (mm L (tr R)) = g) (hc : 0 < c)
    (hcost : fsq L + fsq R ≤ 2 * c) : g / c * (g / c) ≤ s := by
  have h1 := h.ip_factor L R
  rw [hg] at h1
  have h2 := four_mul_le (fsq L) (fsq R)
  have h3 := sq_le_sq (g := fsq L + fsq R) (c := 2 * c)
    (by have := fsq_nonneg L; have := fsq_nonneg R; grind) hcost
  have h4 : fsq L * fsq R ≤ c * c := by grind
  have h5 := Rat.mul_nonneg (a := s) (b := c * c - fsq L * fsq R) h.1 (by grind)
  have hcc := Rat.mul_pos hc hc
  have e : g / c * (g / c) = g * g / (c * c) := by grind
  rw [e, div_le_iff' hcc]; grind

/-- The same bound from two test vectors. -/
theorem BoundSq.lower_of_vectors {W : Mat m n} {s : Rat} (h : BoundSq W s) (x : Vec m) (y : Vec n)
    (hx : 0 < nsq x) (hy : 0 < nsq y) :
    dot x (mv W y) * dot x (mv W y) / (nsq x * nsq y) ≤ s := by
  rw [div_le_iff' (Rat.mul_pos hx hy)]; exact h.bilin x y

/-! ### Small sums and tests of order two -/

theorem fsum_two (f : Fin 2 → Rat) : ∑ i, f i = f 0 + f 1 := by
  rw [fsum_succ, fsum_succ]; simp [List.finRange_zero]; grind
theorem fsum_three (f : Fin 3 → Rat) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [fsum_succ, fsum_two]; have : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  have h0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  rw [this, h0]; grind
theorem fsum_four (f : Fin 4 → Rat) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [fsum_succ, fsum_three]
  have h0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h0, h1, h2]; grind

theorem vec_two_ne {x : Vec 2} (h : x ≠ vzero) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  funext i
  have h0 : x 0 = 0 := Classical.byContradiction fun h0 => hn (.inl h0)
  have h1 : x 1 = 0 := Classical.byContradiction fun h1 => hn (.inr h1)
  match i with
  | 0 => exact h0
  | 1 => exact h1

theorem sq_pos {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have := sq_nonneg' a
  have : a * a ≠ 0 := fun h0 => h ((Rat.mul_eq_zero.1 h0).elim id id)
  grind

/-- A symmetric matrix of order two with positive corner and positive determinant is positive. -/
theorem isPD_two {A : Mat 2 2} (hs : A 0 1 = A 1 0) (ha : 0 < A 0 0)
    (hd : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) : isPD A := by
  intro x hx
  simp only [mv, dot, fsum_two]
  apply Classical.byContradiction
  intro hn
  have e : A 0 0 * (x 0 * (A 0 0 * x 0 + A 0 1 * x 1) + x 1 * (A 1 0 * x 0 + A 1 1 * x 1)) =
      (A 0 0 * x 0 + A 0 1 * x 1) * (A 0 0 * x 0 + A 0 1 * x 1) +
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (x 1 * x 1) := by rw [← hs]; grind
  have h1 := sq_nonneg' (A 0 0 * x 0 + A 0 1 * x 1)
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hd) (sq_nonneg' (x 1))
  have h3 := Rat.mul_nonneg (Rat.le_of_lt ha) (b := -(x 0 * (A 0 0 * x 0 + A 0 1 * x 1) +
    x 1 * (A 1 0 * x 0 + A 1 1 * x 1))) (by grind)
  have h4 : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (x 1 * x 1) = 0 := by grind
  have h5 : x 1 = 0 := by
    apply Classical.byContradiction
    intro h; have := Rat.mul_pos hd (sq_pos h); grind
  have h6 : x 0 ≠ 0 := (vec_two_ne hx).resolve_right (fun h => h h5)
  rw [h5] at h1 h3 e
  have := Rat.mul_pos (Rat.mul_pos ha ha) (sq_pos h6)
  grind

end

end HallGrassmannian
