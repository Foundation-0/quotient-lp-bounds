/-!
# Finite sums and rectangular rational matrices

Everything is over `Rat`. A matrix is a function of a row index and a column index.
-/

namespace DeepCoarseGraining

/-- Sum of a function over `Fin n`. -/
def fsum : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + fsum n (fun i => f i.succ)

theorem fsum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  rw [funext h]

theorem fsum_zero (n : Nat) : fsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_add {n : Nat} (f g : Fin n → Rat) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_sub {n : Nat} (f g : Fin n → Rat) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul_right {n : Nat} (c : Rat) (f : Fin n → Rat) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_comm {n m : Nat} (f : Fin n → Fin m → Rat) :
    fsum n (fun i => fsum m (fun j => f i j)) = fsum m (fun j => fsum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [fsum, fsum_zero]
  | succ n ih => simp only [fsum, ih, fsum_add]

theorem fsum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : fsum n f ≤ fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (fun i => h i.succ)
    simp only [fsum]; grind

theorem fsum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum n f := by
  have := fsum_le (f := fun _ => 0) h
  rwa [fsum_zero] at this

theorem fsum_single {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    fsum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [fsum]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have : fsum n (fun i => if i.succ = (0 : Fin (n+1)) then f i.succ else 0) = 0 := by
        simp only [Fin.succ_ne_zero, ite_false, fsum_zero]
      rw [this]; simp only [ite_true]; grind
    · have h0 : (0 : Fin (n+1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      have := ih k' (fun i => f i.succ)
      simp only [Fin.succ_inj, h0, ite_false, this]; grind

theorem fsum_term_le {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ fsum n f := by
  have := fsum_le (f := fun i => if i = k then f i else 0) (g := f)
    (fun i => by have := h i; split <;> grind)
  rwa [fsum_single] at this

theorem fsum_eq_zero {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (hs : fsum n f = 0)
    (k : Fin n) : f k = 0 := by
  have h1 := fsum_term_le h k
  have h2 := h k
  grind

theorem inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; decide +kernel
  · have := Rat.inv_pos.mpr (show 0 < a by grind); grind

/-- Statements about all pairs of indices are decidable. -/
instance decAll2 {n m : Nat} (Q : Fin n → Fin m → Prop) [h : ∀ i j, Decidable (Q i j)] :
    Decidable (∀ i j, Q i j) :=
  @Nat.decidableForallFin n _ fun i => @Nat.decidableForallFin m _ (h i)

/-! ## Matrices -/

/-- Rational matrix with `n` rows and `m` columns. -/
def Mat (n m : Nat) := Fin n → Fin m → Rat

namespace Mat
variable {n m k l : Nat}

theorem ext {X Y : Mat n m} (h : ∀ i j, X i j = Y i j) : X = Y :=
  funext fun i => funext fun j => h i j

/-- Decidable equality, entry by entry. -/
instance : DecidableEq (Mat n m) := fun X Y =>
  have : Decidable (∀ i j, X i j = Y i j) :=
    @decAll2 n m _ fun i j => instDecidableEqRat (X i j) (Y i j)
  if h : ∀ i j, X i j = Y i j then isTrue (ext h)
  else isFalse (fun e => h (fun i j => by rw [e]))

instance : Add (Mat n m) := ⟨fun X Y i j => X i j + Y i j⟩
instance : Sub (Mat n m) := ⟨fun X Y i j => X i j - Y i j⟩
instance : Neg (Mat n m) := ⟨fun X i j => - X i j⟩
instance : Zero (Mat n m) := ⟨fun _ _ => 0⟩
/-- Scalar multiple. -/
def smul (c : Rat) (X : Mat n m) : Mat n m := fun i j => c * X i j
/-- Matrix product. -/
def mul (X : Mat n k) (Y : Mat k m) : Mat n m := fun i j => fsum k (fun r => X i r * Y r j)
/-- Identity matrix. -/
def one (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0
/-- Trace. -/
def tr (X : Mat n n) : Rat := fsum n (fun i => X i i)
/-- Matrix power. -/
def pow (X : Mat n n) : Nat → Mat n n
  | 0 => one n
  | t + 1 => mul X (pow X t)

@[inherit_doc] infixl:70 " ⬝ " => Mat.mul
@[inherit_doc] infixr:73 " • " => Mat.smul

theorem add_apply (X Y : Mat n m) (i j) : (X + Y) i j = X i j + Y i j := rfl
theorem sub_apply (X Y : Mat n m) (i j) : (X - Y) i j = X i j - Y i j := rfl
theorem neg_apply (X : Mat n m) (i j) : (-X) i j = - X i j := rfl
theorem zero_apply (i : Fin n) (j : Fin m) : (0 : Mat n m) i j = 0 := rfl
theorem smul_apply (c : Rat) (X : Mat n m) (i j) : (c • X) i j = c * X i j := rfl

theorem mul_assoc (X : Mat n k) (Y : Mat k l) (Z : Mat l m) : X ⬝ Y ⬝ Z = X ⬝ (Y ⬝ Z) := by
  apply ext; intro i j
  simp only [mul, ← fsum_mul_right, ← fsum_mul_left]
  rw [fsum_comm]
  exact fsum_congr fun r => fsum_congr fun s => by grind

theorem mul_add (X : Mat n k) (Y Z : Mat k m) : X ⬝ (Y + Z) = X ⬝ Y + X ⬝ Z := by
  apply ext; intro i j
  simp only [mul, add_apply, ← fsum_add]
  exact fsum_congr fun r => by grind

theorem add_mul (X Y : Mat n k) (Z : Mat k m) : (X + Y) ⬝ Z = X ⬝ Z + Y ⬝ Z := by
  apply ext; intro i j
  simp only [mul, add_apply, ← fsum_add]
  exact fsum_congr fun r => by grind

theorem mul_sub (X : Mat n k) (Y Z : Mat k m) : X ⬝ (Y - Z) = X ⬝ Y - X ⬝ Z := by
  apply ext; intro i j
  simp only [mul, sub_apply, ← fsum_sub]
  exact fsum_congr fun r => by grind

theorem sub_mul (X Y : Mat n k) (Z : Mat k m) : (X - Y) ⬝ Z = X ⬝ Z - Y ⬝ Z := by
  apply ext; intro i j
  simp only [mul, sub_apply, ← fsum_sub]
  exact fsum_congr fun r => by grind

theorem mul_smul (c : Rat) (X : Mat n k) (Y : Mat k m) : X ⬝ (c • Y) = c • (X ⬝ Y) := by
  apply ext; intro i j
  simp only [mul, smul_apply, ← fsum_mul_left]
  exact fsum_congr fun r => by grind

theorem smul_mul (c : Rat) (X : Mat n k) (Y : Mat k m) : (c • X) ⬝ Y = c • (X ⬝ Y) := by
  apply ext; intro i j
  simp only [mul, smul_apply, ← fsum_mul_left]
  exact fsum_congr fun r => by grind

theorem mul_neg (X : Mat n k) (Y : Mat k m) : X ⬝ (-Y) = -(X ⬝ Y) := by
  have h : ∀ {a b} (Z : Mat a b), -Z = (-1 : Rat) • Z := fun Z =>
    ext fun i j => by rw [neg_apply, smul_apply]; grind
  rw [h, h, mul_smul]

theorem neg_mul (X : Mat n k) (Y : Mat k m) : (-X) ⬝ Y = -(X ⬝ Y) := by
  have h : ∀ {a b} (Z : Mat a b), -Z = (-1 : Rat) • Z := fun Z =>
    ext fun i j => by rw [neg_apply, smul_apply]; grind
  rw [h, h, smul_mul]

theorem one_mul (X : Mat n m) : one n ⬝ X = X := by
  apply ext; intro i j
  refine Eq.trans (fsum_congr fun r => ?_) (fsum_single i (fun r => X r j))
  by_cases h : r = i
  · subst h; simp only [one, ite_true]; grind
  · have h' : ¬ i = r := fun e => h e.symm
    simp only [one, h, h', ite_false]; grind

theorem mul_one (X : Mat n m) : X ⬝ one m = X := by
  apply ext; intro i j
  refine Eq.trans (fsum_congr fun r => ?_) (fsum_single j (fun r => X i r))
  by_cases h : r = j
  · subst h; simp only [one, ite_true]; grind
  · simp only [one, h, ite_false]; grind

theorem zero_mul (X : Mat k m) : (0 : Mat n k) ⬝ X = 0 := by
  apply ext; intro i j
  simp only [mul, zero_apply, Rat.zero_mul, fsum_zero]

theorem mul_zero (X : Mat n k) : X ⬝ (0 : Mat k m) = 0 := by
  apply ext; intro i j
  simp only [mul, zero_apply, Rat.mul_zero, fsum_zero]

theorem tr_mul_comm (X : Mat n m) (Y : Mat m n) : tr (X ⬝ Y) = tr (Y ⬝ X) := by
  simp only [tr, mul]
  rw [fsum_comm]
  exact fsum_congr fun r => fsum_congr fun s => by grind

theorem tr_add (X Y : Mat n n) : tr (X + Y) = tr X + tr Y := fsum_add _ _
theorem tr_sub (X Y : Mat n n) : tr (X - Y) = tr X - tr Y := fsum_sub _ _
theorem tr_smul (c : Rat) (X : Mat n n) : tr (c • X) = c * tr X := fsum_mul_left _ _

theorem pow_succ' (X : Mat n n) (t : Nat) : pow X (t + 1) = pow X t ⬝ X := by
  induction t with
  | zero => simp only [pow, one_mul, mul_one]
  | succ t ih => rw [pow, ih, ← mul_assoc, ← ih]; rfl

theorem eq_of_sub_eq_zero {X Y : Mat n m} (h : X - Y = 0) : X = Y := by
  apply ext; intro i j
  have := congrFun (congrFun h i) j
  simp only [sub_apply, zero_apply] at this; grind

/-- Matrix from a list of rows, with `0` for missing entries. -/
def ofRows (n m : Nat) (r : List (List Rat)) : Mat n m :=
  fun i j => (r.getD i.val []).getD j.val 0

end Mat

/-- Vector from a list, with `0` for missing entries. -/
def vec (n : Nat) (r : List Rat) : Fin n → Rat := fun i => r.getD i.val 0

end DeepCoarseGraining
