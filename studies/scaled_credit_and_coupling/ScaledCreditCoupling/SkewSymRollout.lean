import ScaledCreditCoupling.Matrix

/-!
# Repeated linear steps: skew, isometric and contracting

`K` is skew when `K^T = -K`. The step `1 + h K` never shrinks a vector and stretches it unless
`K v = 0`. The Cayley step, which solves `(1 - h K) C = 1 + h K`, keeps every length. The step
`(1 - d)` times the identity shrinks. The file compares how a change made by one step develops over
`m` further steps. Vectors are matrices with any number of columns.
-/

namespace ScaledCreditCoupling

open Mat

variable {n p : Nat}

/-- The sum of the products of matching entries. -/
def inner (u v : Mat n p) : Rat := trace (u * v.T)

theorem inner_eq (u v : Mat n p) : inner u v = sum fun i => sum fun j => u i j * v i j := rfl

theorem normSq_eq_inner (v : Mat n p) : normSq v = inner v v := rfl

theorem inner_comm (u v : Mat n p) : inner u v = inner v u :=
  sum_congr fun _ => sum_congr fun _ => Rat.mul_comm _ _

theorem inner_add_left (u v w : Mat n p) : inner (u + v) w = inner u w + inner v w := by
  unfold inner; rw [add_mul, trace_add]

theorem inner_smul_left (c : Rat) (u w : Mat n p) : inner (c * u) w = c * inner u w := by
  unfold inner; rw [smul_mul]; exact (mul_sum _ _).symm

/-- `|u + c v|^2 = |u|^2 + 2 c (u, v) + c^2 |v|^2`. -/
theorem normSq_add_smul (u v : Mat n p) (c : Rat) :
    normSq (u + c * v) = normSq u + 2 * c * inner u v + c * c * normSq v := by
  simp only [normSq_eq_inner]
  rw [inner_add_left, inner_smul_left, inner_comm u (u + c * v), inner_comm v (u + c * v),
    inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_comm v u]
  grind

/-- `K^T = -K`. -/
def Skew (K : Mat n n) : Prop := K.T = -K

theorem Skew.apply {K : Mat n n} (h : Skew K) (i j : Fin n) : K j i = -K i j :=
  congrFun (congrFun h i) j

/-- A skew matrix sends every `v` to something orthogonal to `v`. -/
theorem Skew.inner_self {K : Mat n n} (h : Skew K) (v : Mat n p) : inner v (K * v) = 0 := by
  have h1 : inner v (K * v) = trace (v * v.T * K.T) := by unfold inner; rw [T_mul, mul_assoc]
  have h2 : inner (K * v) v = trace (v * v.T * K) := by
    unfold inner; rw [mul_assoc, trace_mul_comm]
  have h3 : trace (v * v.T * K.T) = -trace (v * v.T * K) := by
    rw [h, trace, trace, ← sum_neg]
    refine sum_congr fun i => ?_
    simp only [mul_apply (v * v.T), neg_apply, ← sum_neg]
    exact sum_congr fun j => by grind
  have h4 := inner_comm v (K * v)
  grind

/-- The step `1 + h K`. -/
def eulerStep (h : Rat) (K : Mat n n) : Mat n n := one n + h * K

theorem eulerStep_mul (h : Rat) (K : Mat n n) (v : Mat n p) :
    eulerStep h K * v = v + h * (K * v) := by
  unfold eulerStep; rw [add_mul, one_mul, smul_mul]

/-- **Exact growth.** `|(1 + h K) v|^2 = |v|^2 + h^2 |K v|^2` for skew `K`. -/
theorem euler_normSq {K : Mat n n} (hK : Skew K) (h : Rat) (v : Mat n p) :
    normSq (eulerStep h K * v) = normSq v + h * h * normSq (K * v) := by
  rw [eulerStep_mul, normSq_add_smul, hK.inner_self]; grind

theorem euler_normSq_ge {K : Mat n n} (hK : Skew K) (h : Rat) (v : Mat n p) :
    normSq v ≤ normSq (eulerStep h K * v) := by
  rw [euler_normSq hK]
  have := Rat.mul_nonneg (sq_nonneg h) (normSq_nonneg (K * v))
  grind

/-- The growth is strict exactly when `h` and `K v` are both nonzero. -/
theorem euler_expands_iff {K : Mat n n} (hK : Skew K) (h : Rat) (v : Mat n p) :
    normSq v < normSq (eulerStep h K * v) ↔ h ≠ 0 ∧ K * v ≠ 0 := by
  rw [euler_normSq hK]
  constructor
  · intro h1
    constructor
    · intro h2; subst h2; grind
    · intro h2; rw [normSq_eq_zero.2 h2] at h1; grind
  · rintro ⟨h1, h2⟩
    have h3 : 0 < normSq (K * v) := by
      have := normSq_nonneg (K * v)
      have := mt normSq_eq_zero.1 h2
      grind
    have h4 : 0 < h * h := by
      have := sq_nonneg h
      have := mt (sq_eq_zero (x := h)) h1
      grind
    have := Rat.mul_pos h4 h3
    grind

/-! ## The Cayley step -/

/-- The two halves of the Cayley step have equal length. With `h / 2` for `h` this is the usual
form. -/
theorem cayley_halves {K : Mat n n} (hK : Skew K) (h : Rat) (v : Mat n p) :
    normSq (eulerStep h K * v) = normSq (eulerStep (-h) K * v) := by
  rw [euler_normSq hK, euler_normSq hK]; grind

/-- `1 - h K` has no kernel. -/
theorem cayley_injective {K : Mat n n} (hK : Skew K) (h : Rat) {v : Mat n p}
    (h0 : eulerStep (-h) K * v = 0) : v = 0 := by
  have h1 := euler_normSq_ge hK (-h) v
  rw [h0, normSq_eq_zero.2 rfl] at h1
  have h2 := normSq_nonneg v
  exact normSq_eq_zero.1 (by grind)

/-- `C` is the Cayley step for `K` and `h`: `(1 - h K) C = 1 + h K`. -/
def IsCayley (h : Rat) (K C : Mat n n) : Prop := eulerStep (-h) K * C = eulerStep h K

/-- **The Cayley step is an exact isometry.** -/
theorem IsCayley.normSq {K C : Mat n n} {h : Rat} (hC : IsCayley h K C) (hK : Skew K)
    (v : Mat n p) : normSq (C * v) = Mat.normSq v := by
  have e : eulerStep (-h) K * (C * v) = eulerStep h K * v := by rw [← mul_assoc, hC]
  have e1 : C * v + (-1 : Rat) * v = h * (K * (C * v + v)) := by
    rw [eulerStep_mul, eulerStep_mul] at e
    ext i j
    have := congrFun (congrFun e i) j
    simp only [add_apply, smul_apply, mul_add] at this ⊢
    grind
  have h1 : inner (C * v + (-1 : Rat) * v) (C * v + v) = 0 := by
    rw [e1, inner_smul_left, inner_comm, hK.inner_self, Rat.mul_zero]
  rw [inner_add_left, inner_smul_left, inner_comm (C * v) (C * v + v), inner_comm v (C * v + v),
    inner_add_left, inner_add_left, inner_comm v (C * v)] at h1
  rw [normSq_eq_inner, normSq_eq_inner]
  grind

/-- A matrix with `(v, M v) > 0` for every nonzero column `v` has a right inverse. -/
theorem exists_right_inverse : ∀ {n : Nat} (M : Mat n n),
    (∀ v : Mat n 1, v ≠ 0 → 0 < inner v (M * v)) → ∃ X : Mat n n, M * X = one n := by
  intro n
  induction n with
  | zero => intro M _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ n ih =>
    intro M hM
    obtain ⟨A, B, C, D, rfl⟩ : ∃ (A : Mat n n) (B : Mat n 1) (C : Mat 1 n) (D : Mat 1 1),
        M = blocks A B C D :=
      ⟨M.top.left, M.top.right, M.bottom.left, M.bottom.right, by
        rw [blocks, hcat_left_right, hcat_left_right, vcat_top_bottom]⟩
    have mulv : ∀ {q : Nat} (x : Mat n q) (y : Mat 1 q),
        blocks A B C D * vcat x y = vcat (A * x + B * y) (C * x + D * y) := fun x y => by
      rw [blocks, vcat_mul, hcat_mul_vcat, hcat_mul_vcat]
    have innerv : ∀ (x x' : Mat n 1) (y y' : Mat 1 1),
        inner (vcat x y) (vcat x' y') = inner x x' + inner y y' := fun x x' y y' => by
      simp only [inner_eq, sum_split, vcat, Fin.addCases_left, Fin.addCases_right]
    have zero_right : ∀ {l m q : Nat} (Z : Mat l m), Z * (0 : Mat m q) = 0 := fun Z => by
      ext i j; simp only [mul_apply, zero_apply, Rat.mul_zero, sum_zero]
    obtain ⟨X, hX⟩ := ih A fun v hv => by
      have h1 := hM (vcat v 0) fun h0 => hv (by
        have := congrArg Mat.top h0
        ext i j
        have := congrFun (congrFun this i) j
        simpa [top, vcat, zero_apply] using this)
      rw [mulv, innerv, zero_right] at h1
      have e1 : A * v + 0 = A * v := by ext i j; simp only [add_apply, zero_apply]; grind
      have e2 : ∀ z : Mat 1 1, inner 0 z = 0 := fun z => by
        simp only [inner_eq, zero_apply, Rat.zero_mul, sum_zero]
      rw [e1, e2, Rat.add_zero] at h1
      exact h1
    -- the Schur complement, a single number
    have hS : 0 < (D - C * (X * B)) 0 0 := by
      have h1 := hM (vcat (0 - X * B) (one 1)) fun h0 => by
        have h2 := congrFun (congrFun h0 (Fin.natAdd n 0)) 0
        simp [vcat, zero_apply, one] at h2
      have e1 : A * (0 - X * B) + B * one 1 = 0 := by
        rw [mul_sub, ← mul_assoc, hX, one_mul, mul_one, zero_right]
        ext i j; simp only [add_apply, sub_apply, zero_apply]; grind
      have e2 : C * (0 - X * B) + D * one 1 = D - C * (X * B) := by
        rw [mul_sub, mul_one, zero_right]
        ext i j; simp only [add_apply, sub_apply, zero_apply]; grind
      rw [mulv, innerv, e1, e2] at h1
      have e3 : ∀ z : Mat n 1, inner z 0 = 0 := fun z => by
        simp only [inner_eq, zero_apply, Rat.mul_zero, sum_zero]
      have e4 : inner (one 1) (D - C * (X * B)) = (D - C * (X * B)) 0 0 := by
        have l : Fin.last 0 = (0 : Fin 1) := rfl
        simp only [inner_eq, sum, l, one, ite_true]; grind
      rw [e3, e4] at h1
      grind
    have hSm : ∀ {q : Nat} (y : Mat 1 q),
        (D - C * (X * B)) * ((1 / (D - C * (X * B)) 0 0) * y) = y := fun y => by
      ext i j
      have l : Fin.last 0 = (0 : Fin 1) := rfl
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [mul_smul]
      simp only [smul_apply, mul_apply, sum, l]
      generalize (D - C * (X * B)) 0 0 = s at hS
      have : s ≠ 0 := by grind
      grind
    generalize hσ : 1 / (D - C * (X * B)) 0 0 = σ at hSm
    -- solve for any right side
    have solve : ∀ {q : Nat} (x : Mat n q) (y : Mat 1 q),
        ∃ Z : Mat (n + 1) q, blocks A B C D * Z = vcat x y := by
      intro q x y
      let w : Mat 1 q := σ * (y - C * (X * x))
      refine ⟨vcat (X * x - X * B * w) w, ?_⟩
      have e1 : A * (X * x - X * B * w) + B * w = x := by
        rw [mul_sub, ← mul_assoc A X x, ← mul_assoc A (X * B) w, ← mul_assoc A X B, hX, one_mul,
          one_mul]
        ext i j; simp only [add_apply, sub_apply]; grind
      have e2 : C * (X * x - X * B * w) + D * w = y := by
        have h1 : (D - C * (X * B)) * w = y - C * (X * x) := hSm _
        rw [sub_mul] at h1
        rw [mul_sub, ← mul_assoc C (X * B) w]
        ext i j
        have := congrFun (congrFun h1 i) j
        simp only [add_apply, sub_apply] at this ⊢; grind
      rw [mulv, e1, e2]
    obtain ⟨Z, hZ⟩ := solve (one (n + 1)).top (one (n + 1)).bottom
    exact ⟨Z, by rw [hZ, vcat_top_bottom]⟩

/-- The Cayley step exists for every skew matrix and every `h`. -/
theorem cayley_exists {K : Mat n n} (hK : Skew K) (h : Rat) : ∃ C, IsCayley h K C := by
  obtain ⟨X, hX⟩ := exists_right_inverse (eulerStep (-h) K) fun v hv => by
    rw [eulerStep_mul, inner_comm, inner_add_left, inner_smul_left, inner_comm (K * v) v,
      hK.inner_self, ← normSq_eq_inner]
    have := normSq_nonneg v
    have := mt normSq_eq_zero.1 hv
    grind
  exact ⟨X * eulerStep h K, by rw [IsCayley, ← mul_assoc, hX, one_mul]⟩

/-- There is only one. -/
theorem cayley_unique {K C C' : Mat n n} (hK : Skew K) {h : Rat} (hC : IsCayley h K C)
    (hC' : IsCayley h K C') : C = C' := by
  have h1 : eulerStep (-h) K * (C - C') = 0 := by
    rw [mul_sub, hC, hC']; ext i j; simp only [sub_apply, zero_apply]; grind
  have h2 := cayley_injective hK h h1
  ext i j
  have := congrFun (congrFun h2 i) j
  simp only [sub_apply, zero_apply] at this
  grind

/-! ## Diagonal matrices do not see a skew matrix -/

theorem Skew.diag {K : Mat n n} (h : Skew K) (i : Fin n) : K i i = 0 := by
  have := h.apply i i
  grind

/-- `D` is diagonal. -/
def Diagonal (D : Mat n n) : Prop := ∀ i j, i ≠ j → D i j = 0

/-- If the diagonal of `K` is zero, `tr (D K) = 0` for every diagonal `D`. -/
theorem trace_diagonal_mul {D K : Mat n n} (hD : Diagonal D) (hK : ∀ i, K i i = 0) :
    trace (D * K) = 0 := by
  unfold trace
  rw [sum_congr (g := fun _ => 0) fun i => ?_, sum_zero]
  rw [mul_apply, sum_congr (g := fun _ => 0) fun j => ?_, sum_zero]
  by_cases h : i = j
  · subst h; rw [hK, Rat.mul_zero]
  · rw [hD i j h, Rat.zero_mul]

theorem Skew.trace_diagonal {D K : Mat n n} (hD : Diagonal D) (h : Skew K) :
    trace (D * K) = 0 := trace_diagonal_mul hD h.diag

/-- No diagonal matrix is closer to `1 + K` than the identity is. -/
theorem Skew.diagonal_distance {D K : Mat n n} (hD : Diagonal D) (h : Skew K) :
    normSq (one n + K - D) = normSq (one n - D) + normSq K := by
  unfold normSq
  rw [← sum_add]
  refine sum_congr fun i => ?_
  rw [← sum_add]
  refine sum_congr fun j => ?_
  simp only [sub_apply, add_apply]
  by_cases hij : i = j
  · subst hij; rw [h.diag]; grind
  · rw [hD i j hij, one]; simp only [hij, ite_false]; grind

/-! ## A change carried through `m` steps -/

/-- `m` steps of `S`. -/
def steps (S : Mat n n) : Nat → Mat n p → Mat n p
  | 0, v => v
  | m + 1, v => S * steps S m v

theorem steps_sub (S : Mat n n) (m : Nat) (u v : Mat n p) :
    steps S m u - steps S m v = steps S m (u - v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [steps, steps, steps, ← ih, mul_sub]

/-- If one step scales every squared length by `c`, then `m` steps scale it by `c^m`. -/
theorem steps_normSq {S : Mat n n} {c : Rat} (h : ∀ v : Mat n p, normSq (S * v) = c * normSq v)
    (m : Nat) (v : Mat n p) : normSq (steps S m v) = c ^ m * normSq v := by
  induction m with
  | zero => rw [steps, Rat.pow_zero, Rat.one_mul]
  | succ m ih => rw [steps, h, ih, Rat.pow_succ]; grind

/-- The effect after `m` further steps of leaving out one step: `|S^m (S v) - S^m v|^2`. -/
def effect (S : Mat n n) (m : Nat) (v : Mat n p) : Rat :=
  normSq (steps S m (S * v) - steps S m v)

theorem effect_eq {S : Mat n n} {c : Rat} (h : ∀ v : Mat n p, normSq (S * v) = c * normSq v)
    (m : Nat) (v : Mat n p) : effect S m v = c ^ m * normSq (S * v - v) := by
  rw [effect, steps_sub, steps_normSq h]

/-- The step `(1 - d)` times the identity. -/
def shrink (n : Nat) (d : Rat) : Mat n n := (1 - d) * one n

theorem shrink_mul (d : Rat) (v : Mat n p) : shrink n d * v = (1 - d) * v := by
  unfold shrink; rw [smul_mul, one_mul]

theorem normSq_smul (c : Rat) (v : Mat n p) : normSq (c * v) = c * c * normSq v := by
  rw [normSq_eq_inner, inner_smul_left, inner_comm, inner_smul_left, normSq_eq_inner]; grind

/-- For the contraction the effect fades like `(1 - d)^(2 m)`. -/
theorem effect_shrink (d : Rat) (m : Nat) (v : Mat n p) :
    effect (shrink n d) m v = ((1 - d) * (1 - d)) ^ m * (d * d * normSq v) := by
  rw [effect_eq (c := (1 - d) * (1 - d)) fun v => by rw [shrink_mul, normSq_smul]]
  congr 1
  have : shrink n d * v - v = (-d) * v := by
    rw [shrink_mul]; ext i j; simp only [sub_apply, smul_apply]; grind
  rw [this, normSq_smul]; grind

theorem euler_sub (h : Rat) (K : Mat n n) (v : Mat n p) :
    eulerStep h K * v - v = h * (K * v) := by
  rw [eulerStep_mul]; ext i j; simp only [add_apply, sub_apply]; grind

/-- For a skew `K` that scales every squared length by `c`, the effect grows like
`(1 + h^2 c)^m`. -/
theorem effect_euler {K : Mat n n} (hK : Skew K) {c : Rat}
    (hc : ∀ v : Mat n p, normSq (K * v) = c * normSq v) (h : Rat) (m : Nat) (v : Mat n p) :
    effect (eulerStep h K) m v = (1 + h * h * c) ^ m * (h * h * c * normSq v) := by
  rw [effect_eq (c := 1 + h * h * c) fun v => by rw [euler_normSq hK, hc]; grind]
  congr 1
  rw [euler_sub, normSq_smul, hc]; grind

/-- For any skew `K` at all, the effect never fades. -/
theorem effect_euler_ge {K : Mat n n} (hK : Skew K) (h : Rat) (m : Nat) (v : Mat n p) :
    h * h * normSq (K * v) ≤ effect (eulerStep h K) m v := by
  rw [effect, steps_sub, euler_sub, ← normSq_smul]
  induction m with
  | zero => exact Rat.le_refl
  | succ m ih => exact Rat.le_trans ih (euler_normSq_ge hK _ _)

/-- For the Cayley step the effect stays exactly the same. -/
theorem effect_cayley {K C : Mat n n} (hK : Skew K) {h : Rat} (hC : IsCayley h K C) (m : Nat)
    (v : Mat n p) : effect C m v = normSq (C * v - v) := by
  rw [effect_eq (c := 1) fun v => by rw [hC.normSq hK, Rat.one_mul]]
  have : (1 : Rat) ^ m = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Rat.pow_succ, ih, Rat.one_mul]
  rw [this, Rat.one_mul]

/-! ## Exact examples in the plane -/

/-- The quarter turn. -/
def J : Mat 2 2 := ofRows [[0, -1], [1, 0]]

theorem J_skew : Skew J := by unfold Skew; decide +kernel

theorem J_normSq (v : Mat 2 p) : normSq (J * v) = 1 * normSq v := by
  have l0 : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
  have l1 : Fin.last 1 = (1 : Fin 2) := rfl
  have l2 : Fin.last 0 = (0 : Fin 1) := rfl
  have e0 : ∀ j, (J * v) 0 j = -v 1 j := fun j => by
    simp only [mul_apply, sum, l0, l1, l2, show J 0 0 = 0 from rfl, show J 0 1 = -1 from rfl]; grind
  have e1 : ∀ j, (J * v) 1 j = v 0 j := fun j => by
    simp only [mul_apply, sum, l0, l1, l2, show J 1 0 = 1 from rfl, show J 1 1 = 0 from rfl]; grind
  unfold normSq
  simp only [sum.eq_2 (n := 1), sum.eq_2 (n := 0), sum.eq_1, l0, l1, l2, e0, e1]
  rw [sum_congr (f := fun j => -v 1 j * -v 1 j) (g := fun j => v 1 j * v 1 j) fun j => by grind]
  grind

/-- **Five times per step.** With step size `1/2` both steps move `v` by the same distance, and each
further step multiplies the ratio of the two effects by exactly `5`. -/
theorem effect_ratio (m : Nat) (v : Mat 2 p) :
    normSq (eulerStep (1 / 2) J * v - v) = normSq (shrink 2 (1 / 2) * v - v) ∧
      effect (eulerStep (1 / 2) J) m v = 5 ^ m * effect (shrink 2 (1 / 2)) m v := by
  have h0 : ∀ m, effect (eulerStep (1 / 2) J) m v = 5 ^ m * effect (shrink 2 (1 / 2)) m v := by
    intro m
    rw [effect_euler J_skew J_normSq, effect_shrink, ← Rat.mul_assoc]
    have e : ∀ m : Nat, (1 + 1 / 2 * (1 / 2) * 1 : Rat) ^ m =
        5 ^ m * ((1 - 1 / 2) * (1 - 1 / 2)) ^ m := fun m => by
      induction m with
      | zero => simp only [Rat.pow_zero, Rat.one_mul]
      | succ m ih => rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.pow_succ]; grind
    rw [e]; grind
  refine ⟨?_, h0 m⟩
  have := h0 0
  rw [Rat.pow_zero, Rat.one_mul] at this
  exact this

/-- After four further steps the ratio is `625`. -/
theorem effect_ratio_four (v : Mat 2 p) :
    effect (eulerStep (1 / 2) J) 4 v = 625 * effect (shrink 2 (1 / 2)) 4 v := by
  rw [(effect_ratio 4 v).2, show (5 : Rat) ^ 4 = 625 by decide +kernel]

/-- The first unit vector. -/
def e1 : Mat 2 1 := ofRows [[1], [0]]

theorem effect_example : effect (eulerStep (1 / 2) J) 4 e1 = 625 / 1024 ∧
    effect (shrink 2 (1 / 2)) 4 e1 = 1 / 1024 := by
  constructor <;> decide +kernel

/-- The Cayley step for the quarter turn at `7/24`, a rational rotation. -/
def turn : Mat 2 2 := ofRows [[527 / 625, -336 / 625], [336 / 625, 527 / 625]]

theorem turn_isCayley : IsCayley (7 / 24) J turn := by unfold IsCayley; decide +kernel

/-- Three steps that move `e1` by the same distance `14/25`. After any number `m >= 1` of further
steps the contraction has the least effect, the rotation keeps `(14/25)^2`, and the skew step has
the greatest. -/
theorem three_way (m : Nat) (hm : 1 ≤ m) :
    normSq (shrink 2 (14 / 25) * e1 - e1) = 14 / 25 * (14 / 25) ∧
    normSq (turn * e1 - e1) = 14 / 25 * (14 / 25) ∧
    normSq (eulerStep (14 / 25) J * e1 - e1) = 14 / 25 * (14 / 25) ∧
    effect (shrink 2 (14 / 25)) m e1 < effect turn m e1 ∧
    effect turn m e1 = 14 / 25 * (14 / 25) ∧
    effect turn m e1 < effect (eulerStep (14 / 25) J) m e1 := by
  have h1 : normSq (turn * e1 - e1) = 14 / 25 * (14 / 25) := by decide +kernel
  have h2 : normSq e1 = 1 := by decide +kernel
  have h3 : effect turn m e1 = 14 / 25 * (14 / 25) := by
    rw [effect_cayley J_skew turn_isCayley, h1]
  refine ⟨by decide +kernel, h1, by decide +kernel, ?_, h3, ?_⟩
  · rw [h3, effect_shrink, h2]
    have : ∀ k : Nat, ((1 - 14 / 25) * (1 - 14 / 25) : Rat) ^ (k + 1) < 1 := fun k => by
      induction k with
      | zero => decide +kernel
      | succ k ih => rw [Rat.pow_succ]; grind
    have h4 := this (m - 1)
    rw [show m - 1 + 1 = m by omega] at h4
    grind
  · rw [h3, effect_euler J_skew J_normSq, h2]
    have : ∀ k : Nat, 1 < ((1 + 14 / 25 * (14 / 25) * 1 : Rat)) ^ (k + 1) := fun k => by
      induction k with
      | zero => decide +kernel
      | succ k ih => rw [Rat.pow_succ]; grind
    have h4 := this (m - 1)
    rw [show m - 1 + 1 = m by omega] at h4
    grind

end ScaledCreditCoupling
