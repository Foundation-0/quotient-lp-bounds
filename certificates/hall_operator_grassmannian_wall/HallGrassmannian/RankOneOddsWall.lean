import HallGrassmannian.NuclearNorm

/-!
# The scalar odds-ratio wall and descent across a violating cut

A profile is a pair of positive vectors `u`, `v` with the same squared length `N`. The target
matrix is `u vᵀ`, whose nuclear norm is `N`. A dual certificate is a matrix `Y` on the observed
cells with `Y v = u` and `Yᵀ u = v`. Its residual is `W = Y - u vᵀ / N`. With `N = 1` these are unit
vectors. Allowing `N` covers uniform profiles, whose unit vectors are irrational.
-/

namespace HallGrassmannian

section
variable {m n : Nat}

/-- Positive vectors with common squared length `N`. -/
structure Profile (u : Vec m) (v : Vec n) (N : Rat) : Prop where
  posu : ∀ i, 0 < u i
  posv : ∀ j, 0 < v j
  posN : 0 < N
  lenu : nsq u = N
  lenv : nsq v = N

/-- A supported matrix that satisfies both tangent equations. Entries may have any sign. -/
structure IsCert (Ω : Mask m n) (u : Vec m) (v : Vec n) (Y : Mat m n) : Prop where
  supp : Supported Ω Y
  row : mv Y v = u
  col : mv (tr Y) u = v

/-- The normal part `Y - u vᵀ / N`. -/
def resid (u : Vec m) (v : Vec n) (N : Rat) (Y : Mat m n) : Mat m n := Y - N⁻¹ * outer u v

/-- The share of the squared length of `x` on `S`. -/
def share (N : Rat) (x : Vec m) (S : Sel m) : Rat := nsq (res S x) / N

/-- The part of `x` on `S`, made orthogonal to `x`. -/
def cutVec (N : Rat) (x : Vec m) (S : Sel m) : Vec m := res S x - share N x S * x

theorem resid_mv (u : Vec m) (v : Vec n) (N : Rat) (Y : Mat m n) (y : Vec n) :
    mv (resid u v N Y) y = mv Y y - (N⁻¹ * dot v y) * u := by
  rw [resid, sub_mv, smul_mv, outer_mv]
  funext i; simp only [sub_apply, smul_apply]; grind

theorem nsq_res_share {N : Rat} (hN : 0 < N) (x : Vec m) (S : Sel m) :
    nsq (res S x) = N * share N x S := by unfold share; grind

theorem cutVec_orth {N : Rat} (hN : 0 < N) {x : Vec m} (hx : nsq x = N) (S : Sel m) :
    dot (cutVec N x S) x = 0 := by
  rw [cutVec, dot_sub_left, dot_smul_left, ← nsq_res, nsq_res_share hN]
  change _ - _ * nsq x = 0; rw [hx]; grind

theorem nsq_cutVec {N : Rat} (hN : 0 < N) {x : Vec m} (hx : nsq x = N) (S : Sel m) :
    nsq (cutVec N x S) = N * (share N x S * (1 - share N x S)) := by
  rw [cutVec, nsq_sub, nsq_smul, dot_smul_right, ← nsq_res, nsq_res_share hN, hx]; grind

/-- The cross term across a cut is `N a (1 - b)`, whatever the certificate is. -/
theorem cut_cross {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N) (hu : nsq u = N)
    (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) (S : Sel m) :
    dot (cutVec N u S) (mv (resid u v N Y) (cutVec N v (nbhd Ω S))) =
      N * (share N u S * (1 - share N v (nbhd Ω S))) := by
  have h0 := missing_block hY.supp S u v
  rw [res_compl, mv_sub, hY.row, dot_sub_right, ← nsq_res, nsq_res_share hN] at h0
  have h1 : dot u (mv Y (res (nbhd Ω S) v)) = N * share N v (nbhd Ω S) := by
    rw [adjoint, hY.col, dot_comm, ← nsq_res, nsq_res_share hN]
  have h2 : dot v (cutVec N v (nbhd Ω S)) = 0 := by rw [dot_comm]; exact cutVec_orth hN hv _
  have h3 : dot (res S u) u = N * share N u S := by rw [← nsq_res, nsq_res_share hN]
  have h4 : dot u u = N := hu
  rw [resid_mv, dot_sub_right, h2, dot_smul_right]
  generalize ha : share N u S = a at *
  generalize hb : share N v (nbhd Ω S) = b at *
  simp only [cutVec, ha, hb, mv_sub, mv_smul, hY.row, dot_sub_right, dot_smul_right, dot_sub_left,
    dot_smul_left, h1, h3, h4]
  grind

/-- **Scalar odds-ratio wall.** The two explicit test vectors of a cut have squared lengths
`N a (1 - a)` and `N b (1 - b)` and cross term `N a (1 - b)`. -/
theorem cut_test_vectors {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) (S : Sel m) :
    nsq (cutVec N u S) = N * (share N u S * (1 - share N u S)) ∧
    nsq (cutVec N v (nbhd Ω S)) = N * (share N v (nbhd Ω S) * (1 - share N v (nbhd Ω S))) ∧
    dot (cutVec N u S) (mv (resid u v N Y) (cutVec N v (nbhd Ω S))) =
      N * (share N u S * (1 - share N v (nbhd Ω S))) :=
  ⟨nsq_cutVec hN hu S, nsq_cutVec hN hv _, cut_cross hN hu hv hY S⟩

/-- The squared odds ratio of a cut with shares `a` and `b`. -/
def oddsSq (a b : Rat) : Rat := a * (1 - b) / ((1 - a) * b)

theorem oddsSq_gt {a b : Rat} (ha : a < 1) (hb : 0 < b) : 1 < oddsSq a b ↔ b < a := by
  unfold oddsSq; rw [lt_div_iff' (Rat.mul_pos (by grind) hb)]; grind

theorem oddsSq_eq {a b : Rat} (ha : a < 1) (hb : 0 < b) : oddsSq a b = 1 ↔ a = b := by
  have h := Rat.mul_pos (a := 1 - a) (b := b) (by grind) hb
  have h1 := div_le_iff' (a := a * (1 - b)) (b := 1) h
  have h2 := le_div_iff' (a := 1) (b := a * (1 - b)) h
  unfold oddsSq
  constructor
  · intro h0; rw [h0] at h1 h2; have := h1.1 (by grind); have := h2.1 (by grind); grind
  · intro h0; subst h0
    have := h1.2 (by grind); have := h2.2 (by grind); grind

theorem div_eq_div' {a b c d : Rat} (hc : c ≠ 0) (hd : d ≠ 0) (h : a * d = b * c) :
    a / c = b / d := by grind

/-- The Rayleigh quotient of the two test vectors is the squared odds ratio of the cut. -/
theorem cut_quotient {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) (S : Sel m)
    (ha0 : 0 < share N u S) (ha1 : share N u S < 1)
    (hb0 : 0 < share N v (nbhd Ω S)) (hb1 : share N v (nbhd Ω S) < 1) :
    dot (cutVec N u S) (mv (resid u v N Y) (cutVec N v (nbhd Ω S))) *
        dot (cutVec N u S) (mv (resid u v N Y) (cutVec N v (nbhd Ω S))) /
      (nsq (cutVec N u S) * nsq (cutVec N v (nbhd Ω S))) =
      oddsSq (share N u S) (share N v (nbhd Ω S)) := by
  obtain ⟨h1, h2, h3⟩ := cut_test_vectors hN hu hv hY S
  rw [h1, h2, h3]
  generalize share N u S = a at *
  generalize share N v (nbhd Ω S) = b at *
  have e1 : 0 < 1 - a := by grind
  have e2 : 0 < 1 - b := by grind
  exact div_eq_div'
    (Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos hN (Rat.mul_pos ha0 e1))
      (Rat.mul_pos hN (Rat.mul_pos hb0 e2))))
    (Rat.ne_of_gt (Rat.mul_pos e1 hb0)) (by grind)

/-- Every certificate has squared residual norm at least the squared odds ratio of every cut. -/
theorem odds_wall {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) {s : Rat}
    (hs : BoundSq (resid u v N Y) s) (S : Sel m)
    (ha0 : 0 < share N u S) (ha1 : share N u S < 1)
    (hb0 : 0 < share N v (nbhd Ω S)) (hb1 : share N v (nbhd Ω S) < 1) :
    oddsSq (share N u S) (share N v (nbhd Ω S)) ≤ s := by
  rw [← cut_quotient hN hu hv hY S ha0 ha1 hb0 hb1]
  obtain ⟨h1, h2, _⟩ := cut_test_vectors hN hu hv hY S
  exact hs.lower_of_vectors _ _
    (by rw [h1]; exact Rat.mul_pos hN (Rat.mul_pos ha0 (by grind)))
    (by rw [h2]; exact Rat.mul_pos hN (Rat.mul_pos hb0 (by grind)))

/-- The polynomial form of the wall needs no condition on the shares. -/
theorem odds_wall_poly {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) {s : Rat}
    (hs : BoundSq (resid u v N Y) s) (S : Sel m) :
    (share N u S * (1 - share N v (nbhd Ω S))) * (share N u S * (1 - share N v (nbhd Ω S))) ≤
      s * ((share N u S * (1 - share N u S)) *
        (share N v (nbhd Ω S) * (1 - share N v (nbhd Ω S)))) := by
  obtain ⟨h1, h2, h3⟩ := cut_test_vectors hN hu hv hY S
  have h := hs.bilin (cutVec N u S) (cutVec N v (nbhd Ω S))
  rw [h1, h2, h3] at h
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hN hN)
  grind

/-! ### The trace-norm formula for a step across one missing rectangle -/

/-- The target with the missing rectangle `S × T'` scaled by `1 - t`. -/
def stepMat (u : Vec m) (v : Vec n) (S : Sel m) (T' : Sel n) (t : Rat) : Mat m n :=
  outer u v - t * outer (res S u) (res T' v)

theorem ip_outer_outer (x x' : Vec m) (y y' : Vec n) :
    ip (outer x y) (outer x' y') = dot x x' * dot y y' := by
  rw [ip_outer, outer_mv, dot_smul_right, dot_comm x]; grind

/-- Trace of the Gram matrix: with `a = |u_S|² / N`, `b = |v_T|² / N` and `x = a (1 - b)` the squared
Frobenius norm of the step is `N² (1 - 2 t x + t² x)`. -/
theorem stepMat_fsq {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N) (hu : nsq u = N)
    (hv : nsq v = N) (S : Sel m) (T : Sel n) (t : Rat) :
    fsq (stepMat u v S (compl T) t) =
      N * N * (1 - 2 * t * (share N u S * (1 - share N v T)) +
        t * t * (share N u S * (1 - share N v T))) := by
  have h1 : dot u (res S u) = N * share N u S := by rw [dot_comm, ← nsq_res, nsq_res_share hN]
  have h2 : dot v (res (compl T) v) = N * (1 - share N v T) := by
    rw [res_compl, dot_sub_right, dot_comm v (res T v), ← nsq_res, nsq_res_share hN]
    change nsq v - _ = _; rw [hv]; grind
  have h3 : dot (res S u) (res S u) = N * share N u S := by rw [← nsq_res_share hN]; rfl
  have h4 : dot (res (compl T) v) (res (compl T) v) = N * (1 - share N v T) := by
    rw [dot_res_res, dot_comm, h2]
  have h5 : dot u u = N := hu
  have h6 : dot v v = N := hv
  rw [stepMat, fsq_sub, fsq_smul, ip_smul_right]
  simp only [fsq, ip_outer_outer, h1, h2, h3, h4, h5, h6]; grind

theorem mm_outer_outer (x : Vec m) (y z : Vec n) {l : Nat} (w : Vec l) :
    mm (outer x y) (outer z w) = dot y z * outer x w :=
  mat_ext fun q => by
    simp only [mm_mv, outer_mv, mv_smul, smul_mv]
    funext i; simp only [smul_apply]; grind

/-- Squared determinant of the reduced two by two block: half of `trace² - ‖M Mᵀ‖²` equals
`N⁴ t² x y` with `x = a (1 - b)` and `y = (1 - a) b`. -/
theorem stepMat_det {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N) (hu : nsq u = N)
    (hv : nsq v = N) (S : Sel m) (T : Sel n) (t : Rat) :
    fsq (stepMat u v S (compl T) t) * fsq (stepMat u v S (compl T) t) -
        fsq (mm (stepMat u v S (compl T) t) (tr (stepMat u v S (compl T) t))) =
      2 * (N * N * N * N) * (t * t * ((share N u S * (1 - share N v T)) *
        ((1 - share N u S) * share N v T))) := by
  have h1 : dot u (res S u) = N * share N u S := by rw [dot_comm, ← nsq_res, nsq_res_share hN]
  have h1' : dot (res S u) u = N * share N u S := by rw [dot_comm, h1]
  have h2 : dot v (res (compl T) v) = N * (1 - share N v T) := by
    rw [res_compl, dot_sub_right, dot_comm v (res T v), ← nsq_res, nsq_res_share hN]
    change nsq v - _ = _; rw [hv]; grind
  have h2' : dot (res (compl T) v) v = N * (1 - share N v T) := by rw [dot_comm, h2]
  have h3 : dot (res S u) (res S u) = N * share N u S := by rw [← nsq_res_share hN]; rfl
  have h4 : dot (res (compl T) v) (res (compl T) v) = N * (1 - share N v T) := by
    rw [dot_res_res, h2']
  have h5 : dot u u = N := hu
  have h6 : dot v v = N := hv
  rw [stepMat_fsq hN hu hv]
  simp only [stepMat, tr_sub, tr_smul, tr_outer, mm_sub_left, mm_sub_right, mm_smul_left,
    mm_smul_right, mm_outer_outer, fsq, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    ip_outer_outer, h1, h1', h2, h2', h3, h4, h5, h6]
  grind

/-- **Two singular values.** If `p, q ≥ 0` have `p² + q² = 1 - 2 t x + t² x` and
`(p q)² = t² x y`, then `(p + q)² = 1 - 2 t x + t² x + 2 |t| w` for `w ≥ 0` with `w² = x y`. The
absolute value of `t` is needed: for `t < 0` the last term is still positive. -/
theorem singular_sum_sq {p q t x y w : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hw2 : w * w = x * y) (htr : p * p + q * q = 1 - 2 * t * x + t * t * x)
    (hdet : p * q * (p * q) = t * t * (x * y)) :
    (p + q) * (p + q) = 1 - 2 * t * x + t * t * x + 2 * ((if 0 ≤ t then t else -t) * w) := by
  have key : ∀ c, 0 ≤ c → c * c = t * t → p * q = c * w := by
    intro c hc hcc
    have h1 := Rat.mul_nonneg hp hq
    have h2 := Rat.mul_nonneg hc hw
    have h3 : (p * q - c * w) * (p * q + c * w) = 0 := by
      have : c * w * (c * w) = t * t * (x * y) := by rw [← hw2, ← hcc]; grind
      grind
    rcases Rat.mul_eq_zero.1 h3 with h | h <;> grind
  split
  · have := key t (by assumption) rfl; grind
  · have := key (-t) (by grind) (by grind); grind

/-- At a tight cut `a = b` the increment is `x t²` for `t ≥ 0` and `x (t² - 4 t)` for `t < 0`,
where `x = a (1 - a)`. Both are positive for `t ≠ 0`. -/
theorem tight_step {p q t a : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha0 : 0 < a) (ha1 : a < 1)
    (htr : p * p + q * q = 1 - 2 * t * (a * (1 - a)) + t * t * (a * (1 - a)))
    (hdet : p * q * (p * q) = t * t * ((a * (1 - a)) * ((1 - a) * a))) :
    (0 ≤ t → (p + q) * (p + q) - 1 = a * (1 - a) * (t * t)) ∧
    (t < 0 → (p + q) * (p + q) - 1 = a * (1 - a) * (t * t - 4 * t)) ∧
    (t ≠ 0 → 1 < (p + q) * (p + q)) := by
  have hx := Rat.mul_pos ha0 (b := 1 - a) (by grind)
  have h := singular_sum_sq hp hq (Rat.le_of_lt hx) (by grind) htr hdet
  have hA : 0 ≤ t → (p + q) * (p + q) - 1 = a * (1 - a) * (t * t) := fun ht => by
    rw [h]; simp only [ht, ite_true]; grind
  have hB : t < 0 → (p + q) * (p + q) - 1 = a * (1 - a) * (t * t - 4 * t) := fun ht => by
    rw [h]; have : ¬ 0 ≤ t := by grind
    simp only [this, ite_false]; grind
  refine ⟨hA, hB, fun h0 => ?_⟩
  by_cases ht : 0 ≤ t
  · have := Rat.mul_pos hx (sq_pos h0); have := hA ht; grind
  · have := Rat.mul_pos hx (b := t * t - 4 * t) (by have := sq_pos h0; grind)
    have := hB (by grind); grind

/-- For `x > y ≥ 0` the rational step `t = (x - y) / (2 x)` lies in `(0, 1)` and brings the sum of
the two singular values below one. -/
theorem hellinger_step {x y p q w : Rat} (hy : 0 ≤ y) (hxy : y < x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hw2 : w * w = x * y) (t : Rat) (ht : t = (x - y) / (2 * x))
    (htr : p * p + q * q = 1 - 2 * t * x + t * t * x)
    (hdet : p * q * (p * q) = t * t * (x * y)) :
    0 < t ∧ t < 1 ∧ 4 * y < (2 - t) * (2 - t) * x ∧ (p + q) * (p + q) < 1 := by
  have hx : 0 < x := by grind
  have ht' : 2 * x * t = x - y := by subst ht; grind
  have h0 : 0 < t := by subst ht; exact div_pos' (by grind) (by grind)
  have h1 : t < 1 := by
    subst ht; rw [div_lt_iff' (by grind)]; grind
  have h2 : 4 * y < (2 - t) * (2 - t) * x := by
    have := Rat.mul_pos (Rat.mul_pos h0 h0) hx
    have e : (2 - t) * (2 - t) * x = 4 * x - 2 * (2 * x * t) + t * t * x := by grind
    rw [e, ht']; have : y = x - 2 * x * t := by grind
    have := Rat.mul_pos hx h0; grind
  refine ⟨h0, h1, h2, ?_⟩
  have h := singular_sum_sq hp hq hw hw2 htr hdet
  simp only [Rat.le_of_lt h0, ite_true] at h
  rw [h]
  have h3 : 2 * w < (2 - t) * x := by
    apply Classical.byContradiction
    intro hn
    have h4 := sq_le_sq (g := (2 - t) * x) (c := 2 * w)
      (Rat.mul_nonneg (by grind) (Rat.le_of_lt hx)) (by grind)
    have h5 := Rat.mul_pos (a := (2 - t) * (2 - t) * x - 4 * y) (b := x) (by grind) hx
    grind
  have := Rat.mul_pos h0 (b := (2 - t) * x - 2 * w) (by grind)
  grind

/-! ### Strict descent for the matrix itself -/

/-- One column matrix. -/
def colMat (x : Vec m) : Mat m 1 := fun i _ => x i

theorem mm_colMat (x : Vec m) (y : Vec n) : mm (colMat x) (tr (colMat y)) = outer x y := by
  funext i j; simp only [mm, colMat, tr, outer]; rw [fsum_succ]; simp [List.finRange_zero]; grind

theorem ip_colMat (x y : Vec m) : ip (colMat x) (colMat y) = dot x y := by
  refine fsum_congr fun i => ?_
  simp only [dot, colMat]; rw [fsum_succ]; simp [List.finRange_zero]; grind

/-- **Strict primal descent.** If a cut has `a > b`, then changing only unobserved cells gives a
matrix of strictly smaller nuclear norm. The factorization is rational and explicit. -/
theorem primal_descent {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) (S : Sel m)
    (hab : share N v (nbhd Ω S) < share N u S) :
    ∃ τ : Rat, 0 < τ ∧ NucLt (stepMat u v S (compl (nbhd Ω S)) (τ * τ)) N := by
  generalize hT : nbhd Ω S = T at *
  have hx := nsq_cutVec hN hu S
  have hy := nsq_cutVec hN hv T
  have ox : dot u (cutVec N u S) = 0 := by rw [dot_comm]; exact cutVec_orth hN hu S
  have oy : dot v (cutVec N v T) = 0 := by rw [dot_comm]; exact cutVec_orth hN hv T
  have e1 : dot v (res (compl T) v) = N * (1 - share N v T) := by
    rw [res_compl, dot_sub_right, dot_comm v (res T v), ← nsq_res, nsq_res_share hN]
    change nsq v - _ = _; rw [hv]; grind
  have hd : res S u = share N u S * u + cutVec N u S := by
    funext i; simp only [cutVec, add_apply, sub_apply, smul_apply]; grind
  have hc : res (compl T) v = (1 - share N v T) * v - cutVec N v T := by
    rw [res_compl]; funext i; simp only [cutVec, sub_apply, smul_apply]; grind
  have key := factor_descent (colMat u) (colMat (-(1 - share N v T) * cutVec N u S))
    (colMat v) (colMat (-(share N u S) * res (compl T) v)) (colMat (cutVec N u S))
    (colMat (cutVec N v T)) (by
      simp only [fsq, ip_colMat, dot_smul_right, ox, e1]
      change 0 < _ - (nsq _ + nsq _) / 2
      rw [hx, hy]
      have := Rat.mul_pos hN (b := share N u S - share N v T) (by grind)
      have := Rat.mul_nonneg (Rat.le_of_lt hN) (sq_nonneg' (share N u S - share N v T))
      grind)
  obtain ⟨τ, h1, h2⟩ := key
  refine ⟨τ, h1, ?_⟩
  simp only [mm_colMat, fsq, ip_colMat] at h2
  have e2 : (dot u u + dot v v) / 2 = N := by
    change (nsq u + nsq v) / 2 = N; rw [hu, hv]; grind
  rw [e2] at h2
  have e3 : stepMat u v S (compl T) (τ * τ) = outer u v + τ * τ *
      (outer u (-(share N u S) * res (compl T) v) +
        outer (-(1 - share N v T) * cutVec N u S) v + outer (cutVec N u S) (cutVec N v T)) := by
    refine mat_ext fun z => ?_
    simp only [stepMat, sub_mv, add_mv, smul_mv, outer_mv, dot_smul_left]
    rw [show dot (res (compl T) v) z = (1 - share N v T) * dot v z - dot (cutVec N v T) z by
      rw [hc, dot_sub_left, dot_smul_left], hd]
    funext i; simp only [sub_apply, add_apply, smul_apply]; grind
  rw [e3]; exact h2

/-- The descended matrix agrees with the target on every observed cell. -/
theorem stepMat_observed {Ω : Mask m n} (u : Vec m) (v : Vec n) (S : Sel m) (t : Rat) (i : Fin m)
    (j : Fin n) (h : Ω i j = true) :
    stepMat u v S (compl (nbhd Ω S)) t i j = u i * v j := by
  simp only [stepMat, msub_apply, sub_apply, msmul_apply, smul_apply, outer, res_apply, compl]
  by_cases hS : S i = true
  · have : nbhd Ω S j = true := nbhd_iff.2 ⟨i, hS, h⟩
    simp [this]; grind
  · simp [hS]; grind

end

end HallGrassmannian
