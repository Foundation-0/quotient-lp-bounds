import HallGrassmannian.FiniteSums

/-!
# Rational vectors and matrices

Vectors are functions `Fin n → Rat`, matrices are functions `Fin m → Fin n → Rat`. This file has
their arithmetic, inner products, the action of a matrix on a vector, transposes, products and
coordinate restrictions, together with the rules that later files use to expand inner products.
-/

namespace HallGrassmannian

/-- Rational vectors. -/
abbrev Vec (n : Nat) := Fin n → Rat

/-- Rational matrices. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → Rat

/-- Sets of rows or columns, given by a membership test. -/
abbrev Sel (n : Nat) := Fin n → Bool

/-- The observed cells of a matrix. -/
abbrev Mask (m n : Nat) := Fin m → Fin n → Bool

instance {n : Nat} : Add (Vec n) := ⟨fun x y i => x i + y i⟩
instance {n : Nat} : Sub (Vec n) := ⟨fun x y i => x i - y i⟩
instance {n : Nat} : HMul Rat (Vec n) (Vec n) := ⟨fun c x i => c * x i⟩
instance {m n : Nat} : Add (Mat m n) := ⟨fun x y i j => x i j + y i j⟩
instance {m n : Nat} : Sub (Mat m n) := ⟨fun x y i j => x i j - y i j⟩
instance {m n : Nat} : HMul Rat (Mat m n) (Mat m n) := ⟨fun c x i j => c * x i j⟩

/-- The zero vector. -/
def vzero {n : Nat} : Vec n := fun _ => 0

/-- A vector from a list of entries. -/
def vec {n : Nat} (l : List Rat) : Vec n := fun i => l.getD i.val 0

/-- A matrix from a list of rows. -/
def mat {m n : Nat} (l : List (List Rat)) : Mat m n := fun i j => (l.getD i.val []).getD j.val 0

/-- Inner product. -/
def dot {n : Nat} (x y : Vec n) : Rat := ∑ i, x i * y i

/-- Squared length. -/
def nsq {n : Nat} (x : Vec n) : Rat := dot x x

/-- A matrix applied to a vector. -/
def mv {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m := fun i => dot (A i) x

/-- Transpose. -/
def tr {m n : Nat} (A : Mat m n) : Mat n m := fun j i => A i j

/-- Matrix product. -/
def mm {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n := fun i j => ∑ l, A i l * B l j

/-- Identity matrix. -/
def one {n : Nat} : Mat n n := fun i j => if i = j then 1 else 0

/-- The matrix `x yᵀ`. -/
def outer {m n : Nat} (x : Vec m) (y : Vec n) : Mat m n := fun i j => x i * y j

/-- Frobenius inner product. -/
def ip {m n : Nat} (A B : Mat m n) : Rat := ∑ i, dot (A i) (B i)

/-- Squared Frobenius norm. -/
def fsq {m n : Nat} (A : Mat m n) : Rat := ip A A

/-- The vector `x` with the entries outside `S` set to zero. -/
def res {n : Nat} (S : Sel n) (x : Vec n) : Vec n := fun i => if S i then x i else 0

/-- Complement of a set. -/
def compl {n : Nat} (S : Sel n) : Sel n := fun i => !S i

/-- The columns that have an observed cell in some row of `S`. -/
def nbhd {m n : Nat} (Ω : Mask m n) (S : Sel m) : Sel n :=
  fun j => (List.finRange m).any fun i => S i && Ω i j

/-- Every nonzero entry of `Y` is in an observed cell. -/
def Supported {m n : Nat} (Ω : Mask m n) (Y : Mat m n) : Prop := ∀ i j, Ω i j = false → Y i j = 0

section
variable {k m n : Nat}

@[simp] theorem add_apply (x y : Vec n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem sub_apply (x y : Vec n) (i : Fin n) : (x - y) i = x i - y i := rfl
@[simp] theorem smul_apply (c : Rat) (x : Vec n) (i : Fin n) : (c * x) i = c * x i := rfl
@[simp] theorem madd_apply (x y : Mat m n) (i : Fin m) : (x + y) i = x i + y i := rfl
@[simp] theorem msub_apply (x y : Mat m n) (i : Fin m) : (x - y) i = x i - y i := rfl
@[simp] theorem msmul_apply (c : Rat) (x : Mat m n) (i : Fin m) : (c * x) i = c * x i := rfl
@[simp] theorem vzero_apply (i : Fin n) : (vzero : Vec n) i = 0 := rfl

theorem dot_comm (x y : Vec n) : dot x y = dot y x := fsum_congr fun i => by grind

theorem dot_add_left (x y z : Vec n) : dot (x + y) z = dot x z + dot y z := by
  unfold dot; rw [← sum_add]; exact fsum_congr fun i => by simp only [add_apply]; grind

theorem dot_sub_left (x y z : Vec n) : dot (x - y) z = dot x z - dot y z := by
  unfold dot; rw [← sum_sub]; exact fsum_congr fun i => by simp only [sub_apply]; grind

theorem dot_smul_left (c : Rat) (x z : Vec n) : dot (c * x) z = c * dot x z := by
  unfold dot; rw [← sum_mul_left]; exact fsum_congr fun i => by simp only [smul_apply]; grind

theorem dot_add_right (x y z : Vec n) : dot z (x + y) = dot z x + dot z y := by
  rw [dot_comm, dot_add_left, dot_comm x, dot_comm y]

theorem dot_sub_right (x y z : Vec n) : dot z (x - y) = dot z x - dot z y := by
  rw [dot_comm, dot_sub_left, dot_comm x, dot_comm y]

theorem dot_smul_right (c : Rat) (x z : Vec n) : dot z (c * x) = c * dot z x := by
  rw [dot_comm, dot_smul_left, dot_comm x]

@[simp] theorem dot_vzero_left (x : Vec n) : dot vzero x = 0 := by
  unfold dot; rw [← sum_zero (List.finRange n)]; exact fsum_congr fun i => by simp
@[simp] theorem dot_vzero_right (x : Vec n) : dot x vzero = 0 := by rw [dot_comm, dot_vzero_left]

theorem nsq_nonneg (x : Vec n) : 0 ≤ nsq x := fsum_nonneg fun i => sq_nonneg' (x i)

theorem nsq_eq_zero {x : Vec n} (h : nsq x = 0) : x = vzero := by
  funext i
  have := fsum_eq_zero (fun i => sq_nonneg' (x i)) h i
  simp only [vzero_apply]
  exact (Rat.mul_eq_zero.1 this).elim id id

theorem eq_of_nsq_sub {x y : Vec n} (h : nsq (x - y) ≤ 0) : x = y := by
  have h1 := nsq_nonneg (x - y)
  have h2 := nsq_eq_zero (x := x - y) (by grind)
  funext i
  have := congrFun h2 i
  simp only [sub_apply, vzero_apply] at this; grind

theorem nsq_add (x y : Vec n) : nsq (x + y) = nsq x + 2 * dot x y + nsq y := by
  simp only [nsq, dot_add_left, dot_add_right, dot_comm y x]; grind

theorem nsq_sub (x y : Vec n) : nsq (x - y) = nsq x - 2 * dot x y + nsq y := by
  simp only [nsq, dot_sub_left, dot_sub_right, dot_comm y x]; grind

theorem nsq_smul (c : Rat) (x : Vec n) : nsq (c * x) = c * c * nsq x := by
  simp only [nsq, dot_smul_left, dot_smul_right]; grind

/-- Cauchy-Schwarz. -/
theorem cauchy (x y : Vec n) : dot x y * dot x y ≤ nsq x * nsq y := by
  have h := nsq_nonneg (nsq y * x - dot x y * y)
  rw [nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right] at h
  have hy := nsq_nonneg y
  have e : nsq y * (nsq x * nsq y - dot x y * dot x y) =
      nsq y * nsq y * nsq x - 2 * (nsq y * (dot x y * dot x y)) + dot x y * dot x y * nsq y := by
    grind
  rw [← e] at h
  by_cases h0 : nsq y = 0
  · have : y = vzero := nsq_eq_zero h0
    subst this; simp [h0]
  · have hp : 0 < nsq y := by grind
    have := Rat.le_of_mul_le_mul_left (a := 0) (b := nsq x * nsq y - dot x y * dot x y)
      (c := nsq y) (by simpa using h) hp
    grind

/-- The arithmetic-geometric form of Cauchy-Schwarz with a weight. -/
theorem two_dot_le (x y : Vec n) {t : Rat} (ht : 0 < t) : 2 * dot x y ≤ t * nsq x + nsq y / t := by
  have h := nsq_nonneg (t * x - y)
  rw [nsq_sub, nsq_smul, dot_smul_left] at h
  have h2 := Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 ht))
  have e : (t * t * nsq x - 2 * (t * dot x y) + nsq y) * t⁻¹ =
      t * nsq x - 2 * dot x y + nsq y / t := by grind
  grind

/-! ### Matrices acting on vectors -/

theorem mv_apply (A : Mat m n) (x : Vec n) (i : Fin m) : mv A x i = dot (A i) x := rfl

theorem mv_add (A : Mat m n) (x y : Vec n) : mv A (x + y) = mv A x + mv A y :=
  funext fun _ => dot_add_right _ _ _
theorem mv_sub (A : Mat m n) (x y : Vec n) : mv A (x - y) = mv A x - mv A y :=
  funext fun _ => dot_sub_right _ _ _
theorem mv_smul (A : Mat m n) (c : Rat) (x : Vec n) : mv A (c * x) = c * mv A x :=
  funext fun _ => dot_smul_right _ _ _
theorem add_mv (A B : Mat m n) (x : Vec n) : mv (A + B) x = mv A x + mv B x :=
  funext fun _ => dot_add_left _ _ _
theorem sub_mv (A B : Mat m n) (x : Vec n) : mv (A - B) x = mv A x - mv B x :=
  funext fun _ => dot_sub_left _ _ _
theorem smul_mv (A : Mat m n) (c : Rat) (x : Vec n) : mv (c * A) x = c * mv A x :=
  funext fun _ => dot_smul_left _ _ _
@[simp] theorem mv_vzero (A : Mat m n) : mv A vzero = vzero := funext fun _ => dot_vzero_right _

theorem outer_mv (x : Vec m) (y z : Vec n) : mv (outer x y) z = dot y z * x := by
  funext i
  simp only [mv_apply, dot, outer, smul_apply, ← sum_mul_right]
  exact fsum_congr fun j => by grind

@[simp] theorem tr_tr (A : Mat m n) : tr (tr A) = A := rfl
theorem tr_outer (x : Vec m) (y : Vec n) : tr (outer x y) = outer y x := by
  funext i j; simp only [tr, outer]; grind
theorem tr_add (A B : Mat m n) : tr (A + B) = tr A + tr B := rfl
theorem tr_sub (A B : Mat m n) : tr (A - B) = tr A - tr B := rfl
theorem tr_smul (c : Rat) (A : Mat m n) : tr (c * A) = c * tr A := rfl

/-- Moving a matrix across an inner product. -/
theorem adjoint (A : Mat m n) (x : Vec m) (y : Vec n) : dot x (mv A y) = dot (mv (tr A) x) y := by
  simp only [dot, mv, tr, ← sum_mul_left, ← sum_mul_right]
  rw [sum_comm]
  exact fsum_congr fun j => fsum_congr fun i => by grind

theorem adjoint' (A : Mat m n) (x : Vec n) (y : Vec m) : dot (mv A x) y = dot x (mv (tr A) y) := by
  rw [dot_comm, adjoint, dot_comm]

theorem mm_mv (A : Mat m k) (B : Mat k n) (x : Vec n) : mv (mm A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, dot, mm, ← sum_mul_left, ← sum_mul_right]
  rw [sum_comm]
  exact fsum_congr fun j => fsum_congr fun l => by grind

theorem tr_mm (A : Mat m k) (B : Mat k n) : tr (mm A B) = mm (tr B) (tr A) := by
  funext i j; simp only [tr, mm]; exact fsum_congr fun l => by grind

@[simp] theorem one_mv (x : Vec n) : mv one x = x := by
  funext i
  simp only [mv, dot, one]
  rw [← fsum_single' i x]
  exact fsum_congr fun j => by split <;> grind

@[simp] theorem tr_one : tr (one : Mat n n) = one := by
  funext i j; simp only [tr, one, eq_comm]

/-- Two matrices with the same action on every vector are equal. -/
theorem mat_ext {A B : Mat m n} (h : ∀ x, mv A x = mv B x) : A = B := by
  funext i j
  have := congrFun (h fun l => if l = j then 1 else 0) i
  simp only [mv, dot] at this
  have e : ∀ C : Mat m n, ∑ l, C i l * (if l = j then 1 else 0) = C i j := fun C => by
    rw [← fsum_single j (C i)]; exact fsum_congr fun l => by split <;> grind
  rwa [e A, e B] at this

/-- Two vectors with the same inner products are equal. -/
theorem vec_ext {x y : Vec n} (h : ∀ z, dot z x = dot z y) : x = y :=
  eq_of_nsq_sub (by have := h (x - y); rw [nsq, dot_sub_right]; grind)

/-! ### Restrictions -/

theorem res_apply (S : Sel n) (x : Vec n) (i : Fin n) : res S x i = if S i then x i else 0 := rfl

theorem res_add (S : Sel n) (x y : Vec n) : res S (x + y) = res S x + res S y := by
  funext i; simp only [res, add_apply]; split <;> grind
theorem res_sub (S : Sel n) (x y : Vec n) : res S (x - y) = res S x - res S y := by
  funext i; simp only [res, sub_apply]; split <;> grind
theorem res_smul (S : Sel n) (c : Rat) (x : Vec n) : res S (c * x) = c * res S x := by
  funext i; simp only [res, smul_apply]; split <;> grind

theorem dot_res (S : Sel n) (x y : Vec n) : dot (res S x) y = dot x (res S y) :=
  fsum_congr fun i => by simp only [res]; split <;> grind

@[simp] theorem res_res (S : Sel n) (x : Vec n) : res S (res S x) = res S x := by
  funext i; simp only [res]; split <;> rfl

theorem dot_res_res (S : Sel n) (x y : Vec n) : dot (res S x) (res S y) = dot (res S x) y := by
  rw [dot_res, res_res, ← dot_res]

theorem nsq_res (S : Sel n) (x : Vec n) : nsq (res S x) = dot (res S x) x := dot_res_res S x x

theorem res_compl (S : Sel n) (x : Vec n) : res (compl S) x = x - res S x := by
  funext i; simp only [res, compl, sub_apply]; by_cases h : S i = true <;> simp [h] <;> grind

theorem dot_res_compl (S : Sel n) (x y : Vec n) : dot (res S x) (res (compl S) y) = 0 := by
  rw [res_compl, dot_sub_right, dot_res_res]; grind

/-! ### Neighborhoods -/

theorem nbhd_iff {Ω : Mask m n} {S : Sel m} {j : Fin n} :
    nbhd Ω S j = true ↔ ∃ i, S i = true ∧ Ω i j = true := by
  simp [nbhd, List.any_eq_true, List.mem_finRange]

theorem nbhd_false {Ω : Mask m n} {S : Sel m} {j : Fin n} :
    nbhd Ω S j = false ↔ ∀ i, S i = true → Ω i j = false := by
  rw [← Bool.not_eq_true, nbhd_iff]
  constructor
  · intro h i hi; cases ho : Ω i j
    · rfl
    · exact absurd ⟨i, hi, ho⟩ h
  · rintro h ⟨i, hi, ho⟩; rw [h i hi] at ho; exact Bool.noConfusion ho

/-- A supported matrix pairs to zero across a missing rectangle. -/
theorem missing_block {Ω : Mask m n} {Y : Mat m n} (hY : Supported Ω Y) (S : Sel m) (x : Vec m)
    (y : Vec n) : dot (res S x) (mv Y (res (compl (nbhd Ω S)) y)) = 0 := by
  rw [← sum_zero (List.finRange m)]
  refine fsum_congr fun i => ?_
  simp only [res_apply]
  cases hS : S i
  · simp
  · have : mv Y (res (compl (nbhd Ω S)) y) i = 0 := by
      rw [← sum_zero (List.finRange n)]
      refine fsum_congr fun j => ?_
      simp only [res_apply, compl]
      by_cases hT : nbhd Ω S j = true
      · simp [hT]
      · rw [hY i j (nbhd_false.1 (by simpa using hT) i hS)]; simp
    rw [this]; simp

/-! ### Frobenius products -/

theorem ip_comm (A B : Mat m n) : ip A B = ip B A := fsum_congr fun _ => dot_comm _ _
theorem ip_add_left (A B C : Mat m n) : ip (A + B) C = ip A C + ip B C := by
  unfold ip; rw [← sum_add]; exact fsum_congr fun i => dot_add_left _ _ _
theorem ip_sub_left (A B C : Mat m n) : ip (A - B) C = ip A C - ip B C := by
  unfold ip; rw [← sum_sub]; exact fsum_congr fun i => dot_sub_left _ _ _
theorem ip_smul_left (c : Rat) (A B : Mat m n) : ip (c * A) B = c * ip A B := by
  unfold ip; rw [← sum_mul_left]; exact fsum_congr fun i => dot_smul_left _ _ _
theorem ip_add_right (A B C : Mat m n) : ip C (A + B) = ip C A + ip C B := by
  rw [ip_comm, ip_add_left, ip_comm A, ip_comm B]
theorem ip_sub_right (A B C : Mat m n) : ip C (A - B) = ip C A - ip C B := by
  rw [ip_comm, ip_sub_left, ip_comm A, ip_comm B]
theorem ip_smul_right (c : Rat) (A B : Mat m n) : ip B (c * A) = c * ip B A := by
  rw [ip_comm, ip_smul_left, ip_comm A]

theorem fsq_nonneg (A : Mat m n) : 0 ≤ fsq A := fsum_nonneg fun i => nsq_nonneg (A i)

theorem fsq_eq_zero {A : Mat m n} (h : fsq A = 0) : ∀ i j, A i j = 0 := fun i j =>
  congrFun (nsq_eq_zero (fsum_eq_zero (fun i => nsq_nonneg (A i)) h i)) j

theorem ip_tr (A B : Mat m n) : ip (tr A) (tr B) = ip A B := by
  simp only [ip, dot, tr]; rw [sum_comm]

theorem fsq_tr (A : Mat m n) : fsq (tr A) = fsq A := ip_tr A A

theorem ip_outer (A : Mat m n) (x : Vec m) (y : Vec n) : ip A (outer x y) = dot x (mv A y) := by
  refine fsum_congr fun i => ?_
  simp only [mv, dot, outer, ← sum_mul_left]
  exact fsum_congr fun j => by grind

/-- Pairing with a product `L Rᵀ` is a sum of column pairings. -/
theorem ip_mm_tr (A : Mat m n) (L : Mat m k) (R : Mat n k) :
    ip A (mm L (tr R)) = ∑ l, dot (tr L l) (mv A (tr R l)) := by
  simp only [ip, dot, mm, tr, mv, ← sum_mul_left]
  rw [sum_comm (List.finRange k)]
  refine fsum_congr fun i => ?_
  rw [sum_comm]
  exact fsum_congr fun l => fsum_congr fun j => by grind

/-- Moving a left factor across the Frobenius product. -/
theorem ip_mm_left (A : Mat m n) (B : Mat m k) (C : Mat k n) :
    ip A (mm B C) = ip (mm (tr B) A) C := by
  simp only [ip, dot, mm, tr, ← sum_mul_left, ← sum_mul_right]
  have e : ∀ i : Fin m, (∑ j : Fin n, ∑ l : Fin k, A i j * (B i l * C l j)) =
      ∑ l : Fin k, ∑ j : Fin n, A i j * (B i l * C l j) := fun i => sum_comm _ _ _
  rw [fsum_congr e, sum_comm]
  refine fsum_congr fun l => ?_
  rw [sum_comm]
  exact fsum_congr fun j => fsum_congr fun i => by grind

/-- Moving a right factor across the Frobenius product. -/
theorem ip_mm_right (A : Mat m n) (B : Mat m k) (C : Mat k n) :
    ip A (mm B C) = ip (mm A (tr C)) B := by
  rw [← ip_tr, tr_mm, ip_mm_left, tr_tr, ← ip_tr, tr_mm, tr_tr, tr_tr]

end

end HallGrassmannian
