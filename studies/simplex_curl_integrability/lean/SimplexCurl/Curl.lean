import SimplexCurl.Sum

/-!
# The triangle curl and its equivalent forms

`skew A i j = A i j - A j i` measures how far a matrix is from being symmetric.
`curl A i j k` adds these differences around the triangle `i, j, k`.
A tangent vector is a vector whose entries sum to zero.
-/

namespace SimplexCurl

/-- A square rational matrix. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Rat

/-- A rational vector. -/
abbrev Vec (n : Nat) := Fin n → Rat

def IsSymm {n : Nat} (A : Mat n) : Prop := ∀ i j, A i j = A j i

def skew {n : Nat} (A : Mat n) (i j : Fin n) : Rat := A i j - A j i

/-- The sum of `skew A` around the triangle `i → j → k → i`. -/
def curl {n : Nat} (A : Mat n) (i j k : Fin n) : Rat :=
  (A i j - A j i) + (A j k - A k j) + (A k i - A i k)

def ZeroCurl {n : Nat} (A : Mat n) : Prop := ∀ i j k, curl A i j k = 0

/-- A direction that keeps the total mass fixed. -/
def Tangent {n : Nat} (u : Vec n) : Prop := sum u = 0

/-- `u` transposed times `A` times `v`. -/
def bil {n : Nat} (A : Mat n) (u v : Vec n) : Rat :=
  sum fun i => sum fun j => u i * A i j * v j

/-- `u` transposed times `A - Aᵀ` times `v`. -/
def Omega {n : Nat} (A : Mat n) (u v : Vec n) : Rat := bil (skew A) u v

/-- Matrix times vector. -/
def apply {n : Nat} (A : Mat n) (v : Vec n) : Vec n := fun i => sum fun j => A i j * v j

/-- The basis vector at `i` minus the basis vector at `k`. -/
def diff {n : Nat} (i k : Fin n) : Vec n :=
  fun l => (if l = i then 1 else 0) - (if l = k then 1 else 0)

theorem sum_diff_mul {n : Nat} (i k : Fin n) (f : Vec n) :
    sum (fun l => diff i k l * f l) = f i - f k := by
  rw [sum_congr (g := fun l => (if l = i then f l else 0) - (if l = k then f l else 0))
    (fun l => by unfold diff; split <;> split <;> grind), sum_sub, sum_pick, sum_pick]

theorem tangent_diff {n : Nat} (i k : Fin n) : Tangent (diff i k) := by
  have h := sum_diff_mul i k (fun _ => 1)
  unfold Tangent
  rw [sum_congr (g := fun l => diff i k l * 1) (fun l => by grind), h]; grind

theorem bil_eq_sum_apply {n : Nat} (A : Mat n) (u v : Vec n) :
    bil A u v = sum fun i => u i * apply A v i := by
  unfold bil apply
  exact sum_congr fun i => by
    rw [← sum_mul_left]; exact sum_congr fun j => by grind

theorem bil_diff {n : Nat} (A : Mat n) (i j k : Fin n) :
    bil A (diff i k) (diff j k) = A i j - A i k - A k j + A k k := by
  have ha : ∀ l, apply A (diff j k) l = A l j - A l k := fun l => by
    unfold apply
    rw [sum_congr (g := fun m => diff j k m * A l m) (fun m => by grind), sum_diff_mul]
  rw [bil_eq_sum_apply, sum_diff_mul, ha, ha]; grind

/-- The tangent form on elementary differences is the triangle curl. -/
theorem omega_diff {n : Nat} (A : Mat n) (i j k : Fin n) :
    Omega A (diff i k) (diff j k) = curl A i j k := by
  unfold Omega; rw [bil_diff]; unfold skew curl; grind

/-- All triangles are determined by the triangles through one base point. -/
theorem curl_cocycle {n : Nat} (A : Mat n) (o i j k : Fin n) :
    curl A i j k = curl A o i j + curl A o j k + curl A o k i := by
  unfold curl; grind

theorem omega_of_coboundary {n : Nat} (A : Mat n) (a : Vec n)
    (h : ∀ i j, skew A i j = a i - a j) (u v : Vec n) :
    Omega A u v = sum (fun i => u i * a i) * sum v - sum u * sum (fun j => a j * v j) := by
  unfold Omega bil
  have inner : ∀ i, (sum fun j => u i * skew A i j * v j) =
      (u i * a i) * sum v - u i * sum (fun j => a j * v j) := fun i => by
    rw [← sum_mul_left, ← sum_mul_left, ← sum_sub]
    exact sum_congr fun j => by rw [h]; grind
  rw [sum_congr inner, sum_sub, sum_mul_right, sum_mul_right]

theorem zeroCurl_iff_omega {n : Nat} (A : Mat n) :
    ZeroCurl A ↔ ∀ u v, Tangent u → Tangent v → Omega A u v = 0 := by
  constructor
  · intro h u v hu hv
    match n, A, h, u, v, hu, hv with
    | 0, _, _, _, _, _, _ => rfl
    | _ + 1, A, h, u, v, hu, hv =>
      rw [omega_of_coboundary A (fun i => skew A i 0)
        (fun i j => by have := h i j 0; unfold curl at this; unfold skew; grind) u v, hu, hv]
      grind
  · intro h i j k
    rw [← omega_diff]; exact h _ _ (tangent_diff i k) (tangent_diff j k)

theorem zeroCurl_iff_coboundary {n : Nat} (A : Mat n) :
    ZeroCurl A ↔ ∃ a : Vec n, ∀ i j, A i j - A j i = a i - a j := by
  constructor
  · intro h
    match n, A, h with
    | 0, _, _ => exact ⟨fun _ => 0, fun i => i.elim0⟩
    | _ + 1, A, h =>
      exact ⟨fun i => skew A i 0, fun i j => by
        have := h i j 0; unfold curl at this; simp only [skew]; grind⟩
  · rintro ⟨a, h⟩ i j k
    have h1 := h i j; have h2 := h j k; have h3 := h k i
    unfold curl; grind

/-- Row form: a symmetric matrix plus a number that depends only on the row. -/
theorem zeroCurl_iff_rowShift {n : Nat} (A : Mat n) :
    ZeroCurl A ↔ ∃ (S : Mat n) (c : Vec n), IsSymm S ∧ ∀ i j, A i j = S i j + c i := by
  rw [zeroCurl_iff_coboundary]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨fun i j => A i j - a i, a, fun i j => by have := h i j; grind, fun i j => by grind⟩
  · rintro ⟨S, c, hS, h⟩
    exact ⟨c, fun i j => by rw [h i j, h j i, hS i j]; grind⟩

/-- Column form: a symmetric matrix plus a number that depends only on the column. -/
theorem zeroCurl_iff_columnShift {n : Nat} (A : Mat n) :
    ZeroCurl A ↔ ∃ (S : Mat n) (b : Vec n), IsSymm S ∧ ∀ i j, A i j = S i j + b j := by
  rw [zeroCurl_iff_coboundary]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨fun i j => A i j + a j, fun j => -a j,
      fun i j => by have := h i j; grind, fun i j => by grind⟩
  · rintro ⟨S, b, hS, h⟩
    exact ⟨fun i => -b i, fun i j => by rw [h i j, h j i, hS i j]; grind⟩

/-- A row shift is invisible on tangent vectors, as an equation of vectors. -/
theorem apply_rowShift {n : Nat} (S : Mat n) (c : Vec n) (v : Vec n) (hv : Tangent v) :
    apply (fun i j => S i j + c i) v = apply S v := by
  funext i
  unfold apply
  rw [sum_congr (g := fun j => S i j * v j + c i * v j) (fun j => by grind), sum_add,
    sum_mul_left, hv]
  grind

/-- A column shift moves every entry of the output by the same amount. -/
theorem apply_columnShift {n : Nat} (S : Mat n) (b : Vec n) (v : Vec n) (i : Fin n) :
    apply (fun i j => S i j + b j) v i = apply S v i + sum (fun j => b j * v j) := by
  unfold apply
  rw [← sum_add]; exact sum_congr fun j => by grind

/-- The five forms of zero curl, for every finite size. -/
theorem zeroCurl_equivalences {n : Nat} (A : Mat n) :
    (ZeroCurl A ↔ ∀ u v, Tangent u → Tangent v → Omega A u v = 0) ∧
    (ZeroCurl A ↔ ∃ a : Vec n, ∀ i j, A i j - A j i = a i - a j) ∧
    (ZeroCurl A ↔ ∃ (S : Mat n) (c : Vec n), IsSymm S ∧ ∀ i j, A i j = S i j + c i) ∧
    (ZeroCurl A ↔ ∃ (S : Mat n) (b : Vec n), IsSymm S ∧ ∀ i j, A i j = S i j + b j) :=
  ⟨zeroCurl_iff_omega A, zeroCurl_iff_coboundary A, zeroCurl_iff_rowShift A,
    zeroCurl_iff_columnShift A⟩

/-- Averaging the curl over the third corner gives exactly the part of `skew A`
that the row averages do not explain. -/
theorem sum_curl {n : Nat} (A : Mat n) (i j : Fin n) :
    sum (fun k => curl A i j k) =
      (n : Rat) * skew A i j - (sum (fun k => skew A i k) - sum (fun k => skew A j k)) := by
  rw [← sum_const, ← sum_sub, ← sum_sub]
  exact sum_congr fun k => by unfold curl skew; grind

/-- Adding the transpose removes all curl. -/
theorem zeroCurl_add_transpose {n : Nat} (N : Mat n) : ZeroCurl (fun i j => N i j + N j i) := by
  intro i j k; unfold curl; grind

theorem zeroCurl_symmetrize {n : Nat} (A : Mat n) :
    ZeroCurl (fun i j => (A i j + A j i) / 2) := by
  intro i j k; unfold curl; grind

end SimplexCurl
