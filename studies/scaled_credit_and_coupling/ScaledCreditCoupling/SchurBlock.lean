import ScaledCreditCoupling.Matrix

/-!
# Quadratic error, Schur complements and their nesting

All matrices are rational, of any finite size. No inverse is needed for the general statements: it
is enough that `W` solves the linear equation `W GAA = GBA`. The equation may have several
solutions when `GAA` is singular.
-/

namespace ScaledCreditCoupling

open Mat

variable {a b c d e : Nat}

/-- The quadratic error `GBB - W GAB - GBA W^T + W GAA W^T`. -/
def errorMat (GBB : Mat b b) (GAB : Mat a b) (GBA : Mat b a) (GAA : Mat a a) (W : Mat b a) :
    Mat b b := GBB - W * GAB - GBA * W.T + W * GAA * W.T

/-- With data `X` and `Y`, the error is the Gram matrix of the residual `Y - W X`. -/
theorem errorMat_gram (X : Mat a c) (Y : Mat b c) (W : Mat b a) :
    errorMat (Y * Y.T) (X * Y.T) (Y * X.T) (X * X.T) W = (Y - W * X) * (Y - W * X).T := by
  unfold errorMat
  simp only [T_sub, T_mul, mul_sub, sub_mul, mul_assoc]
  ext i j
  simp only [add_apply, sub_apply]
  grind

section
variable {GBB : Mat b b} {GAB : Mat a b} {GBA : Mat b a} {GAA : Mat a a} {Ws : Mat b a}

/-- **Pythagorean identity.** If `Ws GAA = GBA`, with `GAA` symmetric and `GAB = GBA^T`, then for
every `W` the error splits into the Schur complement and a quadratic term. -/
theorem pythagorean (hW : Ws * GAA = GBA) (hs : GAA.T = GAA) (hAB : GAB = GBA.T) (W : Mat b a) :
    errorMat GBB GAB GBA GAA W = (GBB - Ws * GAB) + (W - Ws) * GAA * (W - Ws).T := by
  have h1 : GAB = GAA * Ws.T := by rw [hAB, ← hW, T_mul, hs]
  unfold errorMat
  rw [h1, ← hW]
  simp only [T_sub, mul_sub, sub_mul, mul_assoc]
  ext i j
  simp only [add_apply, sub_apply]
  grind

/-- With `M = L^T L` and `GAA = R^T R`, the excess of the weighted error is a sum of squares. -/
theorem trace_error (L : Mat d b) (R : Mat e a) (hG : GAA = R.T * R) (hW : Ws * GAA = GBA)
    (hAB : GAB = GBA.T) (W : Mat b a) :
    trace (L.T * L * errorMat GBB GAB GBA GAA W) =
      trace (L.T * L * (GBB - Ws * GAB)) + normSq (L * (W - Ws) * R.T) := by
  have hs : GAA.T = GAA := by rw [hG, T_mul, T_T]
  rw [pythagorean hW hs hAB, mul_add, trace_add]
  congr 1
  rw [normSq_eq_trace, hG, mul_assoc L.T L, trace_mul_comm L.T]
  simp only [T_mul, T_T, mul_assoc]

/-- The weighted error is least at `Ws`. -/
theorem trace_error_ge (L : Mat d b) (R : Mat e a) (hG : GAA = R.T * R) (hW : Ws * GAA = GBA)
    (hAB : GAB = GBA.T) (W : Mat b a) :
    trace (L.T * L * (GBB - Ws * GAB)) ≤ trace (L.T * L * errorMat GBB GAB GBA GAA W) := by
  rw [trace_error L R hG hW hAB]
  have := normSq_nonneg (L * (W - Ws) * R.T)
  grind

/-- Equality holds exactly when `L (W - Ws) R^T = 0`. -/
theorem trace_error_eq_iff (L : Mat d b) (R : Mat e a) (hG : GAA = R.T * R)
    (hW : Ws * GAA = GBA) (hAB : GAB = GBA.T) (W : Mat b a) :
    trace (L.T * L * errorMat GBB GAB GBA GAA W) = trace (L.T * L * (GBB - Ws * GAB)) ↔
      L * (W - Ws) * R.T = 0 := by
  rw [trace_error L R hG hW hAB, ← normSq_eq_zero]
  constructor <;> intro h <;> grind

/-- The error exceeds the Schur complement by a positive semidefinite matrix. -/
theorem error_sub_schur_psd (hW : Ws * GAA = GBA) (hs : GAA.T = GAA) (hAB : GAB = GBA.T)
    (hp : IsPSD GAA) (W : Mat b a) :
    IsPSD (errorMat GBB GAB GBA GAA W - (GBB - Ws * GAB)) := by
  have h : errorMat GBB GAB GBA GAA W - (GBB - Ws * GAB) = (W - Ws) * GAA * (W - Ws).T := by
    rw [pythagorean hW hs hAB]
    ext i j
    simp only [add_apply, sub_apply]
    grind
  rw [h]
  exact hp.conj _

end

/-- The hypothesis `GAB = GBA^T` cannot be dropped: a counterexample of size one. -/
theorem pythagorean_needs_symmetry :
    let GAA : Mat 1 1 := one 1
    let GBA : Mat 1 1 := one 1
    let GAB : Mat 1 1 := 0
    let GBB : Mat 1 1 := one 1
    let Ws : Mat 1 1 := one 1
    Ws * GAA = GBA ∧ GAA.T = GAA ∧
      errorMat GBB GAB GBA GAA 0 ≠ (GBB - Ws * GAB) + (0 - Ws) * GAA * (0 - Ws).T := by
  decide +kernel

/-! ## Nested Schur complements -/

/-- The symmetric data of three blocks, with solutions of the linear equations for `B` given `A`,
for `C` given `A`, and for `C` given `A` and `B` together. -/
structure ThreeBlocks (GAA : Mat a a) (GBB : Mat b b) (GCC : Mat c c) (GBA : Mat b a)
    (GCA : Mat c a) (GCB : Mat c b) (UB : Mat b a) (UC : Mat c a) (W : Mat c (a + b)) : Prop where
  symA : GAA.T = GAA
  symB : GBB.T = GBB
  solB : UB * GAA = GBA
  solC : UC * GAA = GCA
  solAB : W * blocks GAA GBA.T GBA GBB = hcat GCA GCB

section
variable {GAA : Mat a a} {GBB : Mat b b} {GCC : Mat c c} {GBA : Mat b a} {GCA : Mat c a}
  {GCB : Mat c b} {UB : Mat b a} {UC : Mat c a} {W : Mat c (a + b)}

theorem ThreeBlocks.parts (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    W.left * GAA + W.right * GBA = GCA ∧ W.left * GBA.T + W.right * GBB = GCB := by
  have h1 := h.solAB
  rw [← hcat_left_right W, blocks, hcat_mul_vcat, mul_hcat, mul_hcat, hcat_add] at h1
  exact hcat_inj h1

/-- `GAB = GAA UB^T`. -/
theorem ThreeBlocks.solB' (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    GBA.T = GAA * UB.T := by rw [← h.solB, T_mul, h.symA]

theorem ThreeBlocks.solC' (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    GCA.T = GAA * UC.T := by rw [← h.solC, T_mul, h.symA]

/-- The cross term given `A` is the `B` part of the joint solution times the Schur complement. -/
theorem ThreeBlocks.cross (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    GCB - UC * GBA.T = W.right * (GBB - UB * GBA.T) := by
  obtain ⟨h1, h2⟩ := h.parts
  have h3 : UC * GBA.T = W.left * GBA.T + W.right * (UB * GBA.T) := by
    rw [h.solB', ← mul_assoc UC, h.solC, ← h1, add_mul, mul_assoc, mul_assoc, ← h.solB, mul_assoc]
  rw [h3, ← h2, mul_sub]
  ext i j
  simp only [add_apply, sub_apply]
  grind

theorem ThreeBlocks.schur_symm (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    (GBB - UB * GBA.T).T = GBB - UB * GBA.T := by
  rw [T_sub, h.symB, T_mul, T_T]
  congr 1
  rw [← h.solB, T_mul, h.symA, mul_assoc]

theorem ThreeBlocks.cross' (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    GCB.T - UB * GCA.T = (GBB - UB * GBA.T) * W.right.T := by
  have h1 := congrArg Mat.T h.cross
  rw [T_mul, h.schur_symm, T_sub, T_mul, T_T] at h1
  rw [← h1, h.solC', ← mul_assoc, h.solB]

/-- The drop of the Schur complement of `C` when `B` joins `A`, as one product. -/
theorem ThreeBlocks.drop (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) :
    (GCC - UC * GCA.T) - (GCC - W * vcat GCA.T GCB.T) =
      W.right * (GBB - UB * GBA.T) * W.right.T := by
  obtain ⟨h1, _⟩ := h.parts
  have h3 : UC * GCA.T = W.left * GCA.T + W.right * (UB * GCA.T) := by
    rw [h.solC', ← mul_assoc UC, h.solC]
    conv => lhs; rw [← h1]
    rw [add_mul, mul_assoc, mul_assoc, ← h.solB, mul_assoc]
  have h4 : W * vcat GCA.T GCB.T = W.left * GCA.T + W.right * GCB.T := by
    conv => lhs; rw [← hcat_left_right W]
    exact hcat_mul_vcat _ _ _ _
  rw [mul_assoc, ← h.cross', h3, h4, mul_sub]
  ext i j
  simp only [add_apply, sub_apply]
  grind

/-- **Nesting identity.** `S(C|A) - S(C|A,B) = S(CB|A) V S(BC|A)` for every `V` that satisfies
`S V S = S` with `S = S(B|A)`. The inverse of `S` is such a `V`, and so is every generalized inverse
of a singular `S`. -/
theorem ThreeBlocks.nested (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W) {V : Mat b b}
    (hV : (GBB - UB * GBA.T) * V * (GBB - UB * GBA.T) = GBB - UB * GBA.T) :
    (GCC - UC * GCA.T) - (GCC - W * vcat GCA.T GCB.T) =
      (GCB - UC * GBA.T) * V * (GCB.T - UB * GCA.T) := by
  rw [h.drop, h.cross, h.cross']
  conv => lhs; rw [← hV]
  simp only [mul_assoc]

/-- If the joint matrix of `A` and `B` is positive semidefinite, so is `S(B|A)`. -/
theorem ThreeBlocks.schur_psd (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W)
    (hp : IsPSD (blocks GAA GBA.T GBA GBB)) : IsPSD (GBB - UB * GBA.T) := by
  have h1 := hp.conj (hcat (0 - UB) (one b))
  have e : hcat (0 - UB) (one b) * blocks GAA GBA.T GBA GBB * (hcat (0 - UB) (one b)).T =
      GBB - UB * GBA.T := by
    rw [blocks, hcat_mul_vcat, mul_hcat, mul_hcat, hcat_add, T_hcat, hcat_mul_vcat, T_one, mul_one,
      one_mul, one_mul]
    have e1 : (0 - UB) * GAA + GBA = 0 := by
      rw [sub_mul, h.solB, zero_mul]
      ext i j
      simp only [add_apply, sub_apply, zero_apply]
      grind
    rw [e1, zero_mul, sub_mul, zero_mul]
    ext i j
    simp only [add_apply, sub_apply, zero_apply]
    grind
  rwa [e] at h1

/-- **Monotonicity.** Adding `B` can only lower the Schur complement of `C`. -/
theorem ThreeBlocks.monotone (h : ThreeBlocks GAA GBB GCC GBA GCA GCB UB UC W)
    (hp : IsPSD (blocks GAA GBA.T GBA GBB)) :
    IsPSD ((GCC - UC * GCA.T) - (GCC - W * vcat GCA.T GCB.T)) := by
  rw [h.drop]
  exact (h.schur_psd hp).conj _

/-- The nesting identity in the familiar form with three inverses. -/
theorem nested_schur_inverse {IA : Mat a a} {IP : Mat (a + b) (a + b)} {IS : Mat b b}
    (hA : GAA.T = GAA) (hB : GBB.T = GBB) (h1 : IA * GAA = one a)
    (h2 : IP * blocks GAA GBA.T GBA GBB = one (a + b))
    (h3 : IS * (GBB - GBA * IA * GBA.T) = one b) :
    (GCC - GCA * IA * GCA.T) - (GCC - hcat GCA GCB * IP * vcat GCA.T GCB.T) =
      (GCB - GCA * IA * GBA.T) * IS * (GCB.T - GBA * IA * GCA.T) := by
  have h : ThreeBlocks GAA GBB GCC GBA GCA GCB (GBA * IA) (GCA * IA) (hcat GCA GCB * IP) :=
    ⟨hA, hB, by rw [mul_assoc, h1, mul_one], by rw [mul_assoc, h1, mul_one],
      by rw [mul_assoc, h2, mul_one]⟩
  exact h.nested (by rw [mul_assoc, h3, mul_one])

end

/-! ## Exact examples -/

namespace SchurExample

def XA : Mat 2 6 := ofRows [[1, 0, 1, 2, 0, 1], [0, 1, 1, -1, 1, 0]]
def XB : Mat 2 6 := ofRows [[1, 1, 2, 1, 2, 0], [0, 1, 0, 2, -1, 1]]
def XC : Mat 2 6 := ofRows [[2, 1, 3, 0, 3, 1], [-1, 2, 1, 4, -1, 2]]

/-- The same as `XB` with its first row in both places, so that `S(B|A)` is singular. -/
def XB' : Mat 2 6 := ofRows [[1, 1, 2, 1, 2, 0], [1, 1, 2, 1, 2, 0]]

def UB : Mat 2 2 := ofRows [[8/9, 11/9], [2/3, -1/3]]
def UB' : Mat 2 2 := ofRows [[8/9, 11/9], [8/9, 11/9]]
def UC : Mat 2 2 := ofRows [[31/27, 55/27], [38/27, -4/27]]
def W : Mat 2 (2 + 2) := ofRows [[14/9, 14/9, 1/6, -5/6], [-2/9, 1/9, 1/3, 2]]
def W' : Mat 2 (2 + 2) := ofRows [[5/9, 11/9, 1/3, 1/3], [98/45, 41/45, -13/30, -13/30]]
def V : Mat 2 2 := ofRows [[3/4, 1/4], [1/4, 5/12]]
def V' : Mat 2 2 := ofRows [[3/20, 3/20], [3/20, 3/20]]

/-- The trace of the drop is exactly `358/27` when all blocks are nonsingular. -/
theorem drop_nonsingular :
    ThreeBlocks (XA * XA.T) (XB * XB.T) (XC * XC.T) (XB * XA.T) (XC * XA.T) (XC * XB.T) UB UC W ∧
    V * (XB * XB.T - UB * (XB * XA.T).T) = one 2 ∧
    trace ((XC * XC.T - UC * (XC * XA.T).T) -
      (XC * XC.T - W * vcat (XC * XA.T).T (XC * XB.T).T)) = 358 / 27 ∧
    trace ((XC * XB.T - UC * (XB * XA.T).T) * V * ((XC * XB.T).T - UB * (XC * XA.T).T)) =
      358 / 27 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The trace of the drop is exactly `269/135` for the singular block. Here `V'` is a generalized
inverse, and no inverse exists because a nonzero row vector maps `S(B|A)` to `0`. -/
theorem drop_singular :
    ThreeBlocks (XA * XA.T) (XB' * XB'.T) (XC * XC.T) (XB' * XA.T) (XC * XA.T) (XC * XB'.T)
      UB' UC W' ∧
    (XB' * XB'.T - UB' * (XB' * XA.T).T) * V' * (XB' * XB'.T - UB' * (XB' * XA.T).T) =
      XB' * XB'.T - UB' * (XB' * XA.T).T ∧
    (ofRows [[1, -1]] : Mat 1 2) * (XB' * XB'.T - UB' * (XB' * XA.T).T) = 0 ∧
    trace ((XC * XC.T - UC * (XC * XA.T).T) -
      (XC * XC.T - W' * vcat (XC * XA.T).T (XC * XB'.T).T)) = 269 / 135 ∧
    trace ((XC * XB'.T - UC * (XB' * XA.T).T) * V' * ((XC * XB'.T).T - UB' * (XC * XA.T).T)) =
      269 / 135 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Four choices of `W` -/

def GAA : Mat 2 2 := ofRows [[100, 0], [0, 1]]
def GBA : Mat 2 2 := ofRows [[10, 0], [0, 3]]
def GBB : Mat 2 2 := ofRows [[2, 0], [0, 10]]

/-- The trace of the error. -/
def err (W : Mat 2 2) : Rat := trace (errorMat GBB GBA.T GBA GAA W)

/-- The exact solution gives `2`, the best matrix of rank one gives `3`, the matrix of rank one that
keeps the largest raw entry of `GBA` gives `11`, and the identity gives `87`. -/
theorem four_errors :
    (ofRows [[1/10, 0], [0, 3]] : Mat 2 2) * GAA = GBA ∧
    err (ofRows [[1/10, 0], [0, 3]]) = 2 ∧ err (ofRows [[0, 0], [0, 3]]) = 3 ∧
    err (ofRows [[1/10, 0], [0, 0]]) = 11 ∧ err (one 2) = 87 := by
  decide +kernel

theorem err_eq (W : Mat 2 2) : err W =
    2 + (10 * W 0 0 - 1) * (10 * W 0 0 - 1) + W 0 1 * W 0 1 +
      (10 * W 1 0) * (10 * W 1 0) + (W 1 1 - 3) * (W 1 1 - 3) := by
  have l0 : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
  have l1 : Fin.last 1 = (1 : Fin 2) := rfl
  have l2 : Fin.last 0 = (0 : Fin 1) := rfl
  simp only [err, trace, errorMat, add_apply, sub_apply, mul_apply, T_apply, sum, l0, l1, l2]
  rw [show GBB 0 0 = 2 from rfl, show GBB 1 1 = 10 from rfl, show GBA 0 0 = 10 from rfl,
    show GBA 0 1 = 0 from rfl, show GBA 1 0 = 0 from rfl, show GBA 1 1 = 3 from rfl,
    show GAA 0 0 = 100 from rfl, show GAA 0 1 = 0 from rfl, show GAA 1 0 = 0 from rfl,
    show GAA 1 1 = 1 from rfl]
  grind

/-- **`3` is the least error of any matrix of rank at most one.** -/
theorem rank_one_ge (u v : Mat 2 1) : 3 ≤ err (u * v.T) := by
  have hdet : (u * v.T) 0 0 * (u * v.T) 1 1 = (u * v.T) 0 1 * (u * v.T) 1 0 := by
    simp only [mul_apply, T_apply, sum]; grind
  rw [err_eq]
  generalize (u * v.T) 0 0 = x at *
  generalize (u * v.T) 0 1 = y at *
  generalize (u * v.T) 1 0 = z at *
  generalize (u * v.T) 1 1 = w at *
  have h1 := sq_nonneg (y - 10 * z)
  have h2 := sq_nonneg (y + 10 * z)
  by_cases hx : 0 ≤ x
  · by_cases hw : 0 ≤ w
    · have := sq_nonneg (10 * x + w - 3)
      grind
    · have h3 : 0 ≤ x * -w := Rat.mul_nonneg hx (by grind)
      have := sq_nonneg (10 * x - 1)
      have := sq_nonneg w
      have := sq_nonneg y
      have := sq_nonneg z
      grind
  · by_cases hw : 0 ≤ w
    · have := sq_nonneg (w - 3)
      have := sq_nonneg x
      have := sq_nonneg y
      have := sq_nonneg z
      grind
    · have := sq_nonneg w
      have := sq_nonneg x
      have := sq_nonneg y
      have := sq_nonneg z
      grind

/-! ### The weight changes the best choice -/

def HBA : Mat 2 2 := ofRows [[2, 0], [0, 1]]
def HBB : Mat 2 2 := ofRows [[4, 0], [0, 1]]

/-- The error with weight `M`, for `GAA` the identity. -/
def werr (M W : Mat 2 2) : Rat := trace (M * errorMat HBB HBA.T HBA (one 2) W)

/-- Two matrices of rank one change places when the weight changes from the identity to
`diag(0, 1)`. -/
theorem weight_matters :
    werr (one 2) (ofRows [[2, 0], [0, 0]]) = 1 ∧ werr (one 2) (ofRows [[0, 0], [0, 1]]) = 4 ∧
    werr (ofRows [[0, 0], [0, 1]]) (ofRows [[2, 0], [0, 0]]) = 1 ∧
    werr (ofRows [[0, 0], [0, 1]]) (ofRows [[0, 0], [0, 1]]) = 0 := by
  decide +kernel

end SchurExample
end ScaledCreditCoupling
