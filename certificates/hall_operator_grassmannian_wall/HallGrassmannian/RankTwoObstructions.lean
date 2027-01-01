import HallGrassmannian.HoleCertificates
import HallGrassmannian.BibdConverse

/-!
# Strict matrix Hall does not give recovery at rank two

At rank one a connected mask with weak Hall recovers the target. At rank two this fails. The
examples below satisfy the matrix cut test strictly on every nonempty missing rectangle, and still
every certificate has residual norm above one. In each case an explicit argument produces a
completion with smaller nuclear norm.

* A `3 × 4` target with only two unobserved cells. Every squared cut wall is at most `9/16`, the
  least squared residual norm is exactly `9/8`, and a rational factorization of cost
  `307147/153600 < 2` matches all ten observed cells.
* A `4 × 4` target with 14 observed cells and the same constants.
* A `4 × 4` target with the diagonal unobserved. The least residual norm is exactly `31/25`.
* A `6 × 6` circulant mask with four observed cells per row and residual norm above `5/4`.
-/

namespace HallGrassmannian

/-- A sum of squares with nonnegative weights that equals `s I - Wᵀ W` proves a norm bound. -/
theorem boundSq_of_weighted {k m n : Nat} {W : Mat m n} {s : Rat} (hs : 0 ≤ s) (w : Vec k)
    (Q : Mat k n) (hw : ∀ l, 0 ≤ w l)
    (h : ∀ i j, s * one i j = mm (tr W) W i j + mm (tr Q) (fun l j => w l * Q l j) i j) :
    BoundSq W s := ⟨hs, fun x => by
  have e : s * (one : Mat n n) = mm (tr W) W + mm (tr Q) (fun l j => w l * Q l j) := mat_eq h
  have e1 := congrArg (fun A => dot x (mv A x)) e
  simp only [smul_mv, one_mv, add_mv, mm_mv, dot_add_right, dot_smul_right] at e1
  rw [adjoint (tr W), tr_tr, adjoint (tr Q), tr_tr] at e1
  have e2 : 0 ≤ dot (mv Q x) (mv (fun l j => w l * Q l j) x) := fsum_nonneg fun l => by
    have : mv (fun l j => w l * Q l j) x l = w l * mv Q x l := by
      simp only [mv, dot, ← sum_mul_left]; exact fsum_congr fun j => by grind
    rw [this]
    have := Rat.mul_nonneg (hw l) (sq_nonneg' (mv Q x l)); grind
  change dot (mv W x) (mv W x) ≤ s * dot x x
  grind⟩

/-! ### Three rows, four columns, two unobserved cells -/

/-- All cells except `(0, 0)` and `(1, 1)`. -/
def rectMask : Mask 3 4 := fun i j => !(decide (i.val = j.val) && decide (j.val < 2))
/-- Row frame. -/
def rectU : Mat 3 2 := mat [[1 / 3, -2 / 3], [-2 / 3, 1 / 3], [2 / 3, 2 / 3]]
/-- Column frame. -/
def rectV : Mat 4 2 := mat [[0, 3 / 5], [3 / 5, 0], [0, 4 / 5], [4 / 5, 0]]
/-- A certificate of least residual norm. -/
def rectY : Mat 3 4 := mat [[0, 36 / 60, -50 / 60, -2 / 60], [36 / 60, 0, -2 / 60, -50 / 60],
  [36 / 60, 36 / 60, 23 / 60, 23 / 60]]
/-- Ones on the two unobserved cells. -/
def rectD : Mat 3 4 := mat [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0]]
/-- Left factor of the normal part of `rectD`. -/
def rectH : Mat 3 1 := mat [[2 / 3], [2 / 3], [1 / 3]]
/-- Right factor of the normal part of `rectD`. -/
def rectK : Mat 4 1 := mat [[32 / 75], [32 / 75], [-24 / 75], [-24 / 75]]

theorem rectU_frame : Frame rectU := mat_eq (by decide +kernel)
theorem rectV_frame : Frame rectV := mat_eq (by decide +kernel)

/-- Ten cells are observed. -/
theorem rect_observed :
    ((List.finRange 3).map fun i => ((List.finRange 4).filter (rectMask i)).length).sum = 10 := by
  decide +kernel

theorem rect_normal : normalProj rectU rectV rectD = mm rectH (tr rectK) :=
  mat_eq (by decide +kernel)

/-- **Every cut has squared wall at most `(3/4)²`.** -/
theorem rect_cut_wall : CutWallLe rectMask rectU rectV (3 / 4 * (3 / 4)) :=
  cutWall_of_cells rectU_frame rectV_frame (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The value `3/4` is attained by both single cells. -/
theorem rect_cell_wall : ∀ i j, rectMask i j = false →
    mm rectU (tr rectV) i j * mm rectU (tr rectV) i j =
      3 / 4 * (3 / 4) * ((1 - nsq (rectU i)) * (1 - nsq (rectV j))) := by decide +kernel

/-- Strict matrix Hall holds on every cut with a nonempty missing rectangle. -/
theorem rect_strict_hall : StrictMatrixHall rectMask rectU rectV :=
  strictMatrixHall_of_cells (by decide +kernel) (by decide +kernel)

/-- Weak matrix Hall holds on every cut. -/
theorem rect_weak_hall (S : Sel 3) :
    LoewnerLE (compress rectU S) (compress rectV (nbhd rectMask S)) :=
  rect_cut_wall.loewner rectU_frame rectV_frame (by decide +kernel) S

/-- The restriction to nonempty rectangles in `rect_strict_hall` is needed. The first two rows
together see every column, and `B - A` has the null vector `(1, -1)`. -/
theorem rect_full_cut_singular : let S : Sel 3 := fun i => decide (i.val < 2)
    (∀ j, nbhd rectMask S j = true) ∧
      ¬ LoewnerLT (compress rectU S) (compress rectV (nbhd rectMask S)) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := h (vec [1, -1]) (fun h0 => absurd (congrFun h0 0) (by decide +kernel))
  exact absurd h1 (by decide +kernel)

theorem rect_cert : FrameCert rectMask rectU rectV rectY :=
  ⟨by unfold Supported; decide +kernel, mat_eq (by decide +kernel), mat_eq (by decide +kernel)⟩

/-- Every certificate has squared residual norm at least `9/8`. -/
theorem rect_lower {Y : Mat 3 4} {s : Rat} (hY : FrameCert rectMask rectU rectV Y)
    (hs : BoundSq (frameResid rectU rectV Y) s) : 9 / 8 ≤ s := by
  have h := hole_lower_bound rectU_frame rectV_frame hY (D := rectD)
    (by unfold OnHoles; decide +kernel) hs rectH rectK rect_normal
  have e1 : ip (mm rectU (tr rectV)) rectD = -4 / 5 := by decide +kernel
  have e2 : fsq rectH * fsq rectK = 128 / 225 := by decide +kernel
  rw [e1, e2] at h; grind

/-- **The least squared residual norm is exactly `9/8`**, over all signed certificates. -/
theorem rect_optimum : MinResidSq rectMask rectU rectV (9 / 8) := by
  refine ⟨⟨rectY, rect_cert, ?_⟩, fun Y t hY ht => rect_lower hY ht⟩
  have h := boundSq_fsq (frameResid rectU rectV rectY)
  have e : fsq (frameResid rectU rectV rectY) = 9 / 8 := by decide +kernel
  rw [e] at h; exact h

/-- Gain direction for the rows. -/
def rectG : Mat 3 2 := mm rectD rectV
/-- Gain direction for the columns. -/
def rectHc : Mat 4 2 := mm (one - mm rectV (tr rectV)) (mm (tr rectD) rectU)

/-- Left factor of the cheaper completion. -/
def rectL : Mat 3 6 := hcat (hcat (rectU + (1 / 64 : Rat) * rectG)
  ((1 / 8 : Rat) * mm rectH (mat [[2 / 5, 4 / 5]] : Mat 1 2))) ((1 / 64 : Rat) * rectG)
/-- Right factor of the cheaper completion. -/
def rectR : Mat 4 6 := hcat (hcat (rectV + (1 / 64 : Rat) * rectHc)
  ((1 / 8 : Rat) * mm rectK (mat [[1 / 2, 1]] : Mat 1 2))) ((-1 / 64 : Rat) * rectHc)

/-- **An explicit cheaper completion.** The rational factors `rectL` and `rectR` reproduce all ten
observed cells of the target and cost `307147/153600`, which is less than the nuclear norm `2` of
the target. -/
theorem rect_cheaper :
    FrameAgrees rectMask rectU rectV (mm rectL (tr rectR)) ∧
      mm rectL (tr rectR) = mm rectU (tr rectV) + (1 / 64 : Rat) * rectD ∧
      (fsq rectL + fsq rectR) / 2 = 307147 / 153600 ∧ (307147 / 153600 : Rat) < 2 :=
  ⟨by unfold FrameAgrees; decide +kernel, mat_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

/-- The target has nuclear norm exactly `2`, and another completion has a smaller one. -/
theorem rect_not_minimizer :
    (NucLe (mm rectU (tr rectV)) 2 ∧ ¬ NucLt (mm rectU (tr rectV)) 2) ∧
      ∃ X, FrameAgrees rectMask rectU rectV X ∧ NucLe X (307147 / 153600) ∧ NucLt X 2 :=
  ⟨frame_target rectU_frame rectV_frame, _, rect_cheaper.1,
    nucLe_of_factor rectL rectR rfl (by have := rect_cheaper.2.2.1; grind),
    ⟨_, rectL, rectR, rfl, by have := rect_cheaper.2.2; grind⟩⟩

/-! ### Fourteen observed cells of sixteen -/

/-- All cells except `(0, 0)` and `(1, 1)`. -/
def splitMask : Mask 4 4 := fun i j => !(decide (i.val = j.val) && decide (j.val < 2))
/-- The last row of `rectU` split with weights `3/5` and `4/5`. -/
def splitU : Mat 4 2 := mat [[1 / 3, -2 / 3], [-2 / 3, 1 / 3], [6 / 15, 6 / 15], [8 / 15, 8 / 15]]
/-- The last row of `rectY` split in the same way. -/
def splitY : Mat 4 4 := mat [[0, 36 / 60, -50 / 60, -2 / 60], [36 / 60, 0, -2 / 60, -50 / 60],
  [108 / 300, 108 / 300, 69 / 300, 69 / 300], [144 / 300, 144 / 300, 92 / 300, 92 / 300]]
/-- Ones on the two unobserved cells. -/
def splitD : Mat 4 4 := mat [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
/-- Left factor of the normal part of `splitD`. -/
def splitH : Mat 4 1 := mat [[2 / 3], [2 / 3], [3 / 15], [4 / 15]]

theorem splitU_frame : Frame splitU := mat_eq (by decide +kernel)

/-- **Fourteen observations are not enough either.** The square example has the same cut wall `3/4`
and the same least squared residual norm `9/8`, and it is not a nuclear norm minimizer. -/
theorem split_obstruction :
    ((List.finRange 4).map fun i => ((List.finRange 4).filter (splitMask i)).length).sum = 14 ∧
      CutWallLe splitMask splitU rectV (3 / 4 * (3 / 4)) ∧ StrictMatrixHall splitMask splitU rectV ∧
      MinResidSq splitMask splitU rectV (9 / 8) ∧
      ∃ X, FrameAgrees splitMask splitU rectV X ∧ NucLt X 2 := by
  have hD : OnHoles splitMask splitD := by unfold OnHoles; decide +kernel
  have hN : normalProj splitU rectV splitD = mm splitH (tr rectK) := mat_eq (by decide +kernel)
  have e1 : ip (mm splitU (tr rectV)) splitD = -4 / 5 := by decide +kernel
  refine ⟨by decide +kernel, cutWall_of_cells splitU_frame rectV_frame (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    strictMatrixHall_of_cells (by decide +kernel) (by decide +kernel), ⟨⟨splitY,
      ⟨by unfold Supported; decide +kernel, mat_eq (by decide +kernel),
        mat_eq (by decide +kernel)⟩, ?_⟩, fun Y t hY ht => ?_⟩, ?_⟩
  · have h := boundSq_fsq (frameResid splitU rectV splitY)
    have e : fsq (frameResid splitU rectV splitY) = 9 / 8 := by decide +kernel
    rw [e] at h; exact h
  · have h := hole_lower_bound splitU_frame rectV_frame hY hD ht splitH rectK hN
    have e2 : fsq splitH * fsq rectK = 128 / 225 := by decide +kernel
    rw [e1, e2] at h; grind
  · exact hole_descent splitU_frame rectV_frame hD splitH rectK hN
      (by rw [e1]; decide +kernel)

/-! ### Order four with an unobserved diagonal -/

/-- Row frame. All rows have squared length `1/2`. -/
def diagU : Mat 4 2 := mat [[1 / 2, 1 / 2], [-1 / 2, 1 / 2], [1 / 2, 1 / 2], [-1 / 2, 1 / 2]]
/-- Column frame. All rows have squared length `1/2`. -/
def diagV : Mat 4 2 := mat [[-1 / 10, 7 / 10], [1 / 10, 7 / 10], [-7 / 10, -1 / 10],
  [-7 / 10, 1 / 10]]
/-- A certificate of least residual norm. -/
def diagY : Mat 4 4 := mat [[0, 72 / 125, -100 / 125, 21 / 125], [72 / 125, 0, -21 / 125, 100 / 125],
  [75 / 125, 28 / 125, 0, -96 / 125], [28 / 125, 75 / 125, 96 / 125, 0]]
/-- The hole matrix `diag (-1, -1, 7, -7)`. -/
def diagD : Mat 4 4 := mat [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 7, 0], [0, 0, 0, -7]]
/-- Left factor of the normal part of `diagD`. -/
def diagL : Mat 4 1 := mat [[9 / 8], [9 / 8], [-9 / 8], [-9 / 8]]
/-- Right factor of the normal part of `diagD`. -/
def diagR : Mat 4 1 := mat [[-2 / 9], [-2 / 9], [-14 / 9], [14 / 9]]

theorem diagU_frame : Frame diagU := mat_eq (by decide +kernel)
theorem diagV_frame : Frame diagV := mat_eq (by decide +kernel)
theorem diag_holes : OnHoles (offDiag 4) diagD := by unfold OnHoles; decide +kernel
theorem diag_normal : normalProj diagU diagV diagD = mm diagL (tr diagR) :=
  mat_eq (by decide +kernel)
theorem diag_pairing : ip (mm diagU (tr diagV)) diagD = -31 / 5 := by decide +kernel

theorem diag_cert : FrameCert (offDiag 4) diagU diagV diagY :=
  ⟨by unfold Supported; decide +kernel, mat_eq (by decide +kernel), mat_eq (by decide +kernel)⟩

/-- **The least residual norm of the regular example is exactly `31/25`.** -/
theorem diag_optimum : MinResidSq (offDiag 4) diagU diagV (31 / 25 * (31 / 25)) := by
  refine ⟨⟨diagY, diag_cert, boundSq_tr.1 ?_⟩, fun Y t hY ht => ?_⟩
  · exact boundSq_of_weighted (by decide +kernel)
      (vec [961 / 2500, 961 / 2500, 672 / 2500] : Vec 3)
      (mat [[1, 1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1]]) (by decide +kernel) (by decide +kernel)
  · have h := hole_lower_bound diagU_frame diagV_frame hY diag_holes ht diagL diagR diag_normal
    have e2 : fsq diagL * fsq diagR = 25 := by decide +kernel
    rw [diag_pairing, e2] at h; grind

/-- **The regular square obstruction.** Three observed cells in every row and column, all frame rows
of squared length `1/2`, every cut wall at most `4/5`, strict matrix Hall on every nonempty missing
rectangle, and still the target is not a nuclear norm minimizer. -/
theorem diag_obstruction :
    Regular (offDiag 4) 3 ∧ (∀ i, nsq (diagU i) = 1 / 2) ∧ (∀ j, nsq (diagV j) = 1 / 2) ∧
      CutWallLe (offDiag 4) diagU diagV (4 / 5 * (4 / 5)) ∧
      StrictMatrixHall (offDiag 4) diagU diagV ∧
      ∃ X, FrameAgrees (offDiag 4) diagU diagV X ∧ NucLt X 2 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    cutWall_of_cells diagU_frame diagV_frame (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    strictMatrixHall_of_cells (by decide +kernel) (by decide +kernel),
    hole_descent diagU_frame diagV_frame diag_holes diagL diagR diag_normal
      (by rw [diag_pairing]; decide +kernel)⟩

/-! ### Order six, four observed cells per row -/

/-- Cell `(i, j)` is observed when `j - i` is `0, 1, 2` or `3` modulo six. -/
def circMask : Mask 6 6 := fun i j => decide ((j.val + 6 - i.val) % 6 < 4)
/-- Row frame. -/
def circU : Mat 6 2 := mat [[1 / 6, 3 / 6], [2 / 6, -3 / 6], [2 / 6, 3 / 6], [3 / 6, 2 / 6],
  [3 / 6, -2 / 6], [3 / 6, -1 / 6]]
/-- Column frame. -/
def circV : Mat 6 2 := mat [[17 / 30, -6 / 30], [15 / 30, 5 / 30], [5 / 30, -15 / 30],
  [-6 / 30, -17 / 30], [1 / 30, -18 / 30], [18 / 30, 1 / 30]]
/-- A certificate. -/
def circY : Mat 6 6 := (1 / 100 : Rat) * mat [[-110, 159, -3, 0, 0, 0], [0, 30, 110, 0, 0, 0],
  [0, 0, 0, -156, 64, 0], [120, 0, 0, 64, -156, 0], [0, 260, 0, 0, 120, -140],
  [30, -233, -39, 0, 0, 260]]
/-- A hole matrix. -/
def circD : Mat 6 6 := (1 / 200 : Rat) * mat [[0, 0, 0, 0, 49, 64], [-135, 0, 0, 0, 0, -166],
  [-44, -199, 0, 0, 0, 0], [0, -216, 49, 0, 0, 0], [0, 0, 53, -59, 0, 0], [0, 0, 0, -105, -72, 0]]
/-- Left factor of the normal part of `circD`. -/
def circL : Mat 6 4 := (1 / 3600 : Rat) * mat [[2347, -21, 52, 1], [1184, -141, -49, -52],
  [-328, 393, -139, -16], [-1305, -272, 93, -15], [-57, 884, 57, 21], [9, -773, -42, 39]]
/-- Right factor of the normal part of `circD`. -/
def circR : Mat 6 4 := (1 / 78119208 : Rat) * mat [[-27012449, -14155965, -1292124, 73406],
  [50122069, -8080086, 1876305, -160957], [-8349713, -1886544, -169743, 1463975],
  [6609830, -7410093, 3735681, -599195], [22919795, 12016359, -2374728, -751022],
  [-13007314, 17489361, 1081059, -499865]]

theorem circU_frame : Frame circU := mat_eq (by decide +kernel)
theorem circV_frame : Frame circV := mat_eq (by decide +kernel)
theorem circ_holes : OnHoles circMask circD := by unfold OnHoles; decide +kernel
theorem circ_normal : normalProj circU circV circD = mm circL (tr circR) :=
  mat_eq (by decide +kernel)
theorem circ_gain : -ip (mm circU (tr circV)) circD = 3999 / 4000 := by decide +kernel
theorem circ_cost : (fsq circL + fsq circR) / 2 = 135395056062845371 / 169516962737424000 := by
  decide +kernel

theorem circ_cert : FrameCert circMask circU circV circY :=
  ⟨by unfold Supported; decide +kernel, mat_eq (by decide +kernel), mat_eq (by decide +kernel)⟩

/-- **Every certificate of the six-row example has residual norm above `5/4`.** -/
theorem circ_lower {Y : Mat 6 6} {s : Rat} (hY : FrameCert circMask circU circV Y)
    (hs : BoundSq (frameResid circU circV Y) s) :
    (169474583496739644 / 135395056062845371 : Rat) *
        (169474583496739644 / 135395056062845371) ≤ s ∧
      (5 / 4 : Rat) < 169474583496739644 / 135395056062845371 := by
  refine ⟨?_, by decide +kernel⟩
  have h := hs.lower_of_factor circL circR (g := 3999 / 4000)
    (c := 135395056062845371 / 169516962737424000)
    (by rw [← circ_normal, resid_pairing circU_frame circV_frame hY circ_holes, circ_gain])
    (by decide +kernel) (by have := circ_cost; grind)
  have e : (3999 / 4000 : Rat) / (135395056062845371 / 169516962737424000) =
      169474583496739644 / 135395056062845371 := by decide +kernel
  rw [e] at h; exact h

/-- Strict matrix Hall holds on every nonempty missing rectangle of the six-row example. -/
theorem circ_strict_hall : StrictMatrixHall circMask circU circV := by
  rintro S ⟨i, j, hi, hj⟩
  have h := forall_sel_of_all (p := fun S : Sel 6 =>
    !(decide (∃ i, S i = true) && decide (∃ j, nbhd circMask S j = false)) ||
      decide (StrictTest (compress circU S) (compress circV (nbhd circMask S))))
    (by decide +kernel) S
  have h1 : ∃ i, S i = true := ⟨i, hi⟩
  have h2 : ∃ j, nbhd circMask S j = false := ⟨j, hj⟩
  simp only [h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h
  exact h.loewner

/-- The six-row target is feasible for the tangent equations, passes the cut test, and is not a
nuclear norm minimizer. -/
theorem circ_obstruction :
    FrameCert circMask circU circV circY ∧ StrictMatrixHall circMask circU circV ∧
      ∃ X, FrameAgrees circMask circU circV X ∧ NucLt X 2 :=
  ⟨circ_cert, circ_strict_hall, hole_descent circU_frame circV_frame circ_holes circL circR
    circ_normal (by rw [circ_gain]; have := circ_cost
                    have h : (135395056062845371 / 169516962737424000 : Rat) < 3999 / 4000 := by
                      decide +kernel
                    grind)⟩

end HallGrassmannian
