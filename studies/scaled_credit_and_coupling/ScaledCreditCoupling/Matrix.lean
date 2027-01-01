import ScaledCreditCoupling.FinSum

/-!
# Rational matrices of any finite size

A matrix is a function of a row and a column. The file proves the ring rules, the rules for the
transpose and the trace, and the rules for blocks.
-/

namespace ScaledCreditCoupling

/-- `m` by `n` matrices with rational entries. -/
def Mat (m n : Nat) : Type := Fin m → Fin n → Rat

/-- Two finite tables of numbers can be compared entry by entry. -/
instance decidableEntries {m n : Nat} (A B : Fin m → Fin n → Rat) :
    Decidable (∀ i j, A i j = B i j) := inferInstance

namespace Mat

variable {l m n p : Nat}

@[ext] theorem ext {A B : Mat m n} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

instance : DecidableEq (Mat m n) := fun A B =>
  have := decidableEntries A B
  decidable_of_iff (∀ i j, A i j = B i j) ⟨ext, fun h => by simp [h]⟩

instance : Zero (Mat m n) := ⟨fun _ _ => 0⟩
instance : Add (Mat m n) := ⟨fun A B i j => A i j + B i j⟩
instance : Neg (Mat m n) := ⟨fun A i j => -A i j⟩
instance : Sub (Mat m n) := ⟨fun A B i j => A i j - B i j⟩
instance : HMul (Mat l m) (Mat m n) (Mat l n) := ⟨fun A B i j => sum fun k => A i k * B k j⟩
instance : HMul Rat (Mat m n) (Mat m n) := ⟨fun c A i j => c * A i j⟩

/-- The identity matrix. -/
def one (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0

/-- The transpose. -/
def T (A : Mat m n) : Mat n m := fun i j => A j i

/-- The sum of the diagonal entries. -/
def trace (A : Mat n n) : Rat := sum fun i => A i i

/-- The sum of the squares of the entries. -/
def normSq (A : Mat m n) : Rat := sum fun i => sum fun j => A i j * A i j

theorem zero_apply (i : Fin m) (j : Fin n) : (0 : Mat m n) i j = 0 := rfl
theorem add_apply (A B : Mat m n) (i : Fin m) (j : Fin n) : (A + B) i j = A i j + B i j := rfl
theorem neg_apply (A : Mat m n) (i : Fin m) (j : Fin n) : (-A) i j = -A i j := rfl
theorem sub_apply (A B : Mat m n) (i : Fin m) (j : Fin n) : (A - B) i j = A i j - B i j := rfl
theorem smul_apply (c : Rat) (A : Mat m n) (i : Fin m) (j : Fin n) : (c * A) i j = c * A i j := rfl
theorem mul_apply (A : Mat l m) (B : Mat m n) (i : Fin l) (j : Fin n) :
    (A * B) i j = sum fun k => A i k * B k j := rfl
theorem T_apply (A : Mat m n) (i : Fin n) (j : Fin m) : A.T i j = A j i := rfl

theorem mul_assoc (A : Mat l m) (B : Mat m n) (C : Mat n p) : A * B * C = A * (B * C) := by
  ext i j
  simp only [mul_apply]
  rw [sum_congr fun k => sum_mul _ _, sum_comm]
  refine sum_congr fun k => ?_
  rw [mul_sum]
  exact sum_congr fun _ => Rat.mul_assoc _ _ _

theorem mul_add (A : Mat l m) (B C : Mat m n) : A * (B + C) = A * B + A * C := by
  ext i j
  simp only [mul_apply, add_apply, ← sum_add]
  exact sum_congr fun _ => Rat.mul_add _ _ _

theorem add_mul (A B : Mat l m) (C : Mat m n) : (A + B) * C = A * C + B * C := by
  ext i j
  simp only [mul_apply, add_apply, ← sum_add]
  exact sum_congr fun _ => Rat.add_mul _ _ _

theorem mul_sub (A : Mat l m) (B C : Mat m n) : A * (B - C) = A * B - A * C := by
  ext i j
  simp only [mul_apply, sub_apply, ← sum_sub]
  exact sum_congr fun _ => by grind

theorem sub_mul (A B : Mat l m) (C : Mat m n) : (A - B) * C = A * C - B * C := by
  ext i j
  simp only [mul_apply, sub_apply, ← sum_sub]
  exact sum_congr fun _ => by grind

theorem mul_smul (c : Rat) (A : Mat l m) (B : Mat m n) : A * (c * B) = c * (A * B) := by
  ext i j
  simp only [mul_apply, smul_apply, mul_sum]
  exact sum_congr fun _ => by grind

theorem smul_mul (c : Rat) (A : Mat l m) (B : Mat m n) : (c * A) * B = c * (A * B) := by
  ext i j
  simp only [mul_apply, smul_apply, mul_sum]
  exact sum_congr fun _ => by grind

theorem zero_mul (A : Mat m n) : (0 : Mat l m) * A = 0 := by
  ext i j
  simp only [mul_apply, zero_apply, Rat.zero_mul, sum_zero]

theorem one_mul (A : Mat m n) : one m * A = A := by
  ext i j
  rw [mul_apply, ← sum_ite_eq i fun k => A k j]
  exact sum_congr fun k => by unfold one; split <;> grind

theorem T_T (A : Mat m n) : A.T.T = A := rfl

theorem T_mul (A : Mat l m) (B : Mat m n) : (A * B).T = B.T * A.T := by
  ext i j
  exact sum_congr fun _ => Rat.mul_comm _ _

theorem T_sub (A B : Mat m n) : (A - B).T = A.T - B.T := rfl

theorem T_add (A B : Mat m n) : (A + B).T = A.T + B.T := rfl

theorem T_one : (one n).T = one n := by
  ext i j
  simp only [T_apply, one, eq_comm]

theorem mul_one (A : Mat m n) : A * one n = A := by
  rw [← T_T (A * one n), T_mul, T_one, one_mul, T_T]

theorem trace_mul_comm (A : Mat m n) (B : Mat n m) : trace (A * B) = trace (B * A) := by
  simp only [trace, mul_apply]
  rw [sum_comm]
  exact sum_congr fun _ => sum_congr fun _ => Rat.mul_comm _ _

theorem trace_add (A B : Mat n n) : trace (A + B) = trace A + trace B := sum_add _ _

theorem normSq_eq_trace (A : Mat m n) : normSq A = trace (A * A.T) := rfl

theorem normSq_nonneg (A : Mat m n) : 0 ≤ normSq A :=
  sum_nonneg fun _ => sum_nonneg fun _ => sq_nonneg _

theorem normSq_eq_zero {A : Mat m n} : normSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := eq_zero_of_sum_eq_zero (fun i => sum_nonneg fun j => sq_nonneg (A i j)) h i
    exact sq_eq_zero (eq_zero_of_sum_eq_zero (fun j => sq_nonneg (A i j)) h1 j)
  · intro h
    subst h
    simp [normSq, zero_apply]

/-! ## Quadratic forms -/

/-- `v M v^T` for a row vector `v`. -/
def quad (M : Mat n n) (v : Mat 1 n) : Rat := (v * M * v.T) 0 0

/-- The quadratic form of `M` takes no negative value. -/
def IsPSD (M : Mat n n) : Prop := ∀ v : Mat 1 n, 0 ≤ quad M v

theorem normSq_row (v : Mat 1 n) : normSq v = (v * v.T) 0 0 := by
  rw [normSq_eq_trace]
  simp only [trace, sum]
  exact Rat.zero_add _

/-- Every product `X X^T` is positive semidefinite. -/
theorem isPSD_gram (X : Mat m n) : IsPSD (X * X.T) := by
  intro v
  have : quad (X * X.T) v = normSq (v * X) := by
    rw [normSq_row, T_mul, quad]
    simp only [mul_assoc]
  rw [this]
  exact normSq_nonneg _

/-- A change of variables keeps a matrix positive semidefinite. -/
theorem IsPSD.conj {M : Mat n n} (h : IsPSD M) (B : Mat m n) : IsPSD (B * M * B.T) := by
  intro v
  have := h (v * B)
  simp only [quad, T_mul, mul_assoc] at this ⊢
  exact this

/-! ## Blocks -/

/-- `[A | B]`. -/
def hcat (A : Mat l m) (B : Mat l n) : Mat l (m + n) := fun i => Fin.addCases (A i) (B i)

/-- `A` on top of `B`. -/
def vcat (A : Mat m l) (B : Mat n l) : Mat (m + n) l := fun i j =>
  Fin.addCases (fun i => A i j) (fun i => B i j) i

/-- The first `m` columns. -/
def left (A : Mat l (m + n)) : Mat l m := fun i j => A i (Fin.castAdd n j)

/-- The last `n` columns. -/
def right (A : Mat l (m + n)) : Mat l n := fun i j => A i (Fin.natAdd m j)

theorem hcat_left_right (A : Mat l (m + n)) : hcat A.left A.right = A := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [hcat, left, right]

theorem left_hcat (A : Mat l m) (B : Mat l n) : (hcat A B).left = A := by
  ext i j; simp [hcat, left]

theorem right_hcat (A : Mat l m) (B : Mat l n) : (hcat A B).right = B := by
  ext i j; simp [hcat, right]

theorem hcat_inj {A A' : Mat l m} {B B' : Mat l n} (h : hcat A B = hcat A' B') :
    A = A' ∧ B = B' :=
  ⟨by rw [← left_hcat A B, h, left_hcat], by rw [← right_hcat A B, h, right_hcat]⟩

theorem hcat_mul_vcat (A : Mat l m) (B : Mat l n) (C : Mat m p) (D : Mat n p) :
    hcat A B * vcat C D = A * C + B * D := by
  ext i j
  simp only [mul_apply, add_apply, sum_split, hcat, vcat, Fin.addCases_left, Fin.addCases_right]

theorem mul_hcat (A : Mat l m) (B : Mat m n) (C : Mat m p) :
    A * hcat B C = hcat (A * B) (A * C) := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [hcat, mul_apply]

theorem vcat_mul (A : Mat m l) (B : Mat n l) (C : Mat l p) :
    vcat A B * C = vcat (A * C) (B * C) := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [vcat, mul_apply]

theorem hcat_add (A C : Mat l m) (B D : Mat l n) :
    hcat A B + hcat C D = hcat (A + C) (B + D) := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [hcat, add_apply]

/-- The first `m` rows. -/
def top (A : Mat (m + n) l) : Mat m l := fun i j => A (Fin.castAdd n i) j

/-- The last `n` rows. -/
def bottom (A : Mat (m + n) l) : Mat n l := fun i j => A (Fin.natAdd m i) j

theorem vcat_top_bottom (A : Mat (m + n) l) : vcat A.top A.bottom = A := by
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [vcat, top, bottom]

/-- The matrix with blocks `A B` over `C D`. -/
def blocks (A : Mat m m) (B : Mat m n) (C : Mat n m) (D : Mat n n) : Mat (m + n) (m + n) :=
  vcat (hcat A B) (hcat C D)

theorem T_hcat (A : Mat l m) (B : Mat l n) : (hcat A B).T = vcat A.T B.T := rfl

/-- A matrix from the list of its rows. -/
def ofRows (rows : List (List Rat)) : Mat m n := fun i j => (rows.getD i.val []).getD j.val 0

end Mat
end ScaledCreditCoupling
