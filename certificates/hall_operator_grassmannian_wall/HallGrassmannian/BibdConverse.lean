import HallGrassmannian.UniformStars

/-!
# Regular masks that reach the single-row wall are block designs

Take equal weights and a mask with exactly `k` observed cells in every row and column of a `v` by
`v` table. The cut of a single row forces every certificate to have squared residual norm at least
`(v - k) / ((v - 1) k)`. This file proves that a symmetric block design attains this value, and
conversely that any certificate attaining it, with entries of any sign, must be uniform on a mask
that is a symmetric block design.
-/

namespace HallGrassmannian

section
variable {v k lam : Nat}

/-- The incidence matrix of a mask. -/
def inc (Ω : Mask v v) : Mat v v := fun i j => if Ω i j then 1 else 0

/-- Every row and every column has exactly `k` observed cells. -/
structure Regular (Ω : Mask v v) (k : Nat) : Prop where
  row : ∀ i, ∑ j, inc Ω i j = k
  col : ∀ j, ∑ i, inc Ω i j = k

/-- A symmetric block design: a regular mask with `A Aᵀ = (k - lam) I + lam J`. -/
structure IsBibd (Ω : Mask v v) (k lam : Nat) : Prop extends Regular Ω k where
  gram : ∀ i j, mm (inc Ω) (tr (inc Ω)) i j = (k - lam) * one i j + lam

/-- The single-row wall. -/
def singleWall (v k : Nat) : Rat := (v - k) / ((v - 1) * k)

theorem gram_apply (A : Mat v v) (i j : Fin v) : mm A (tr A) i j = dot (A i) (A j) := rfl

theorem dot_ones_left {n : Nat} (x : Vec n) : dot (ones n) x = ∑ i, x i :=
  fsum_congr fun i => by simp only [ones]; grind

theorem nsq_ones (n : Nat) : nsq (ones n) = n := by
  rw [nsq, dot_ones_left]; simp only [ones]; rw [fsum_const]; grind

theorem ones_profile (hv : 0 < v) : Profile (ones v) (ones v) v :=
  ⟨fun _ => by simp only [ones]; decide, fun _ => by simp only [ones]; decide,
    by exact_mod_cast hv, nsq_ones v, nsq_ones v⟩

theorem inc_sq (Ω : Mask v v) (i j : Fin v) : inc Ω i j * inc Ω i j = inc Ω i j := by
  unfold inc; split <;> grind

/-- The uniform certificate `A / k`. -/
theorem uniform_isCert {Ω : Mask v v} (hk : 0 < k) (h : Regular Ω k) :
    IsCert Ω (ones v) (ones v) ((k : Rat)⁻¹ * inc Ω) := by
  have hk' : (k : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hk)
  refine ⟨fun i j hij => by simp [inc, hij], funext fun i => ?_, funext fun j => ?_⟩
  · rw [smul_mv, smul_apply, mv_apply, dot_comm, dot_ones_left, h.row]; simp only [ones]; grind
  · rw [tr_smul, smul_mv, smul_apply, mv_apply, dot_comm, dot_ones_left]
    change _ * (∑ i, inc Ω i j) = _
    rw [h.col]; simp only [ones]; grind

/-- The count identity `k (k - 1) = lam (v - 1)`. -/
theorem bibd_count {Ω : Mask v v} (hv : 0 < v) (h : IsBibd Ω k lam) :
    (k : Rat) * (k - 1) = lam * (v - 1) := by
  let i : Fin v := ⟨0, hv⟩
  have h1 : ∑ j, mm (inc Ω) (tr (inc Ω)) i j = k * k := by
    simp only [mm, tr]
    rw [sum_comm, fsum_congr fun l => sum_mul_left _ _ _, fsum_congr fun l => by rw [h.col l],
      sum_mul_right, h.row]
  rw [fsum_congr (h.gram i), sum_add, sum_mul_left, fsum_const] at h1
  have : ∑ j, (one i j : Rat) = 1 := by
    rw [← fsum_single' i fun _ => 1]; exact fsum_congr fun j => rfl
  rw [this] at h1; grind

/-- For a design both formulas for the wall agree. -/
theorem bibd_wall_eq {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : IsBibd Ω k lam) :
    ((k : Rat) - lam) / (k * k) = singleWall v k := by
  have hc := bibd_count (by omega) h
  have h1 : (0 : Rat) < k := by exact_mod_cast hk
  have h2 : (k : Rat) < v := by exact_mod_cast hkv
  have h3 : (1 : Rat) ≤ k := by exact_mod_cast hk
  unfold singleWall
  exact div_eq_div' (Rat.ne_of_gt (Rat.mul_pos h1 h1))
    (Rat.ne_of_gt (Rat.mul_pos (by grind) h1)) (by grind)

/-- **Every nonconstant singular value of a design is the same.** The transposed residual of `A / k`
scales the part orthogonal to the constant vector by exactly `(k - lam) / k²` in squared length. -/
theorem bibd_residual {Ω : Mask v v} (hk : 0 < k) (hv : 0 < v) (h : IsBibd Ω k lam) (x : Vec v) :
    nsq (mv (tr (resid (ones v) (ones v) v ((k : Rat)⁻¹ * inc Ω))) x) =
      (k - lam) / (k * k) * (nsq x - (∑ i, x i) * (∑ i, x i) / v) := by
  have hk' : (k : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hk)
  have hv' : (v : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hv)
  have hc := bibd_count hv h
  have e1 : nsq (mv (tr (inc Ω)) x) = (k - lam) * nsq x + lam * ((∑ i, x i) * ∑ i, x i) := by
    rw [nsq, ← adjoint, ← mm_mv]
    have : mm (inc Ω) (tr (inc Ω)) = (k - lam : Rat) * one + (lam : Rat) * outer (ones v) (ones v) := by
      funext i j
      rw [h.gram]
      simp only [madd_apply, add_apply, msmul_apply, smul_apply, outer, ones]; grind
    rw [this, add_mv, smul_mv, smul_mv, outer_mv, one_mv, dot_add_right, dot_smul_right,
      dot_smul_right, dot_smul_right, dot_comm x (ones v), dot_ones_left]
    rfl
  have e2 : dot (mv (tr (inc Ω)) x) (ones v) = k * ∑ i, x i := by
    rw [← adjoint]
    have : mv (inc Ω) (ones v) = (k : Rat) * ones v := by
      funext i; rw [mv_apply, dot_comm, dot_ones_left, h.row]; simp only [smul_apply, ones]; grind
    rw [this, dot_smul_right, dot_comm, dot_ones_left]
  have e3 : mv (tr (resid (ones v) (ones v) v ((k : Rat)⁻¹ * inc Ω))) x =
      (k : Rat)⁻¹ * mv (tr (inc Ω)) x - ((v : Rat)⁻¹ * ∑ i, x i) * ones v := by
    rw [resid, tr_sub, tr_smul, tr_smul, tr_outer, sub_mv, smul_mv, smul_mv, outer_mv,
      dot_ones_left]
    funext i; simp only [sub_apply, smul_apply]; grind
  rw [e3, nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right, e1, e2, nsq_ones]
  generalize ∑ i, x i = σ
  generalize nsq x = n
  have e4 : (lam : Rat) = (k * k - k + lam) / v := by grind
  grind

theorem size_single (i : Fin v) : size (fun x => decide (x = i)) = 1 := by
  exact (fsum_congr fun x => by simp).trans (fsum_single i fun _ => 1)

theorem size_nbhd_single {Ω : Mask v v} (h : Regular Ω k) (i : Fin v) :
    size (nbhd Ω fun x => decide (x = i)) = k := by
  rw [← h.row i]; unfold size
  refine fsum_congr fun j => ?_
  have : nbhd Ω (fun x => decide (x = i)) j = Ω i j := by
    rw [Bool.eq_iff_iff, nbhd_iff]
    exact ⟨fun ⟨x, hx, ho⟩ => by have : x = i := by simpa using hx
                                 exact this ▸ ho, fun ho => ⟨i, by simp, ho⟩⟩
  rw [this]; rfl

/-- The single-row wall is the squared odds ratio of the cut of one row. -/
theorem single_odds {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : Regular Ω k) (i : Fin v) :
    oddsSq (share v (ones v) fun x => decide (x = i))
      (share v (ones v) (nbhd Ω fun x => decide (x = i))) = singleWall v k := by
  have h1 : (1 : Rat) ≤ k := by exact_mod_cast hk
  have h2 : (k : Rat) < v := by exact_mod_cast hkv
  rw [share_ones, share_ones, size_single, size_nbhd_single h]
  unfold oddsSq singleWall
  have hv : (v : Rat) ≠ 0 := by grind
  have e1 : (1 / v : Rat) * (1 - k / v) = (v - k) / (v * v) := by grind
  have e2 : (1 - 1 / v : Rat) * (k / v) = (v - 1) * k / (v * v) := by grind
  rw [e1, e2]
  have h4 := Rat.mul_pos (a := (v : Rat) - 1) (b := k) (by grind) (by grind)
  have h5 := Rat.mul_pos (a := (v : Rat)) (b := v) (by grind) (by grind)
  exact div_eq_div' (Rat.ne_of_gt (div_pos' h4 h5)) (Rat.ne_of_gt h4) (by grind)

/-- Every certificate on a regular mask obeys the single-row wall. -/
theorem single_wall_le {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : Regular Ω k) {Y : Mat v v}
    (hY : IsCert Ω (ones v) (ones v) Y) {s : Rat}
    (hs : BoundSq (resid (ones v) (ones v) v Y) s) : singleWall v k ≤ s := by
  have h1 : (1 : Rat) ≤ k := by exact_mod_cast hk
  have h2 : (k : Rat) < v := by exact_mod_cast hkv
  have hv : (0 : Rat) < v := by grind
  let i : Fin v := ⟨0, by omega⟩
  rw [← single_odds hk hkv h i]
  apply odds_wall hv (nsq_ones v) (nsq_ones v) hY hs <;> rw [share_ones] <;>
    first | rw [size_single] | rw [size_nbhd_single h]
  · exact div_pos' (by decide) hv
  · rw [div_lt_iff' hv]; grind
  · exact div_pos' (by grind) hv
  · rw [div_lt_iff' hv]; grind

/-- **Designs attain the wall.** The signed optimum equals the squared odds ratio of one row. -/
theorem bibd_opt {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : IsBibd Ω k lam) :
    SignedOpt Ω (ones v) (ones v) v (singleWall v k) ∧
      BoundSq (resid (ones v) (ones v) v ((k : Rat)⁻¹ * inc Ω)) (singleWall v k) := by
  have h1 : (1 : Rat) ≤ k := by exact_mod_cast hk
  have h2 : (k : Rat) < v := by exact_mod_cast hkv
  have hw : 0 ≤ singleWall v k :=
    div_nonneg' (by grind) (Rat.mul_nonneg (by grind) (by grind))
  have hb : BoundSq (resid (ones v) (ones v) v ((k : Rat)⁻¹ * inc Ω)) (singleWall v k) := by
    refine boundSq_tr.1 ⟨hw, fun x => ?_⟩
    rw [bibd_residual hk (by omega) h, bibd_wall_eq hk hkv h]
    have := Rat.mul_nonneg hw (sq_div_nonneg (a := ∑ i, x i) (N := v) (by grind))
    grind
  exact ⟨⟨⟨_, uniform_isCert hk h.toRegular, hb⟩, fun Y s hY hs =>
    single_wall_le hk hkv h.toRegular hY hs⟩, hb⟩

/-! ### The converse -/

/-- Standard basis vector. -/
def basis (i : Fin v) : Vec v := fun x => if x = i then 1 else 0

theorem dot_basis (x : Vec v) (i : Fin v) : dot x (basis i) = x i := by
  rw [← fsum_single i x]; exact fsum_congr fun j => by simp only [basis]; split <;> grind

theorem sum_basis (i : Fin v) : ∑ j, basis i j = 1 := by
  rw [← dot_ones_left, dot_basis]; rfl

theorem nsq_basis (i : Fin v) : nsq (basis i) = 1 := by rw [nsq, dot_basis]; simp [basis]

/-- **Converse for signed weights.** If any certificate on a `k`-regular mask attains the single-row
wall, then it equals `1/k` on every observed cell, and the mask is a symmetric block design. -/
theorem wall_forces_bibd {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : Regular Ω k) {Y : Mat v v}
    (hY : IsCert Ω (ones v) (ones v) Y)
    (hs : BoundSq (resid (ones v) (ones v) v Y) (singleWall v k)) :
    (∀ i j, Ω i j = true → Y i j = 1 / k) ∧
      ∃ lam : Nat, IsBibd Ω k lam ∧ (k : Rat) * (k - 1) = lam * (v - 1) := by
  have h1 : (1 : Rat) ≤ k := by exact_mod_cast hk
  have h2 : (k : Rat) < v := by exact_mod_cast hkv
  have hv : (0 : Rat) < v := by grind
  have hk0 : (k : Rat) ≠ 0 := by grind
  have hv0 : (v : Rat) ≠ 0 := by grind
  have hv1 : (v : Rat) - 1 ≠ 0 := by grind
  have hwall : singleWall v k * (v - 1) = v / k - 1 := by unfold singleWall; grind
  have hrow : ∀ i, ∑ j, Y i j = 1 := fun i => by
    have := congrFun hY.row i
    rw [mv_apply, dot_comm, dot_ones_left] at this; exact this
  generalize hW : resid (ones v) (ones v) v Y = W at hs
  have hWe : ∀ i j, W i j = Y i j - (v : Rat)⁻¹ := fun i j => by
    subst hW; simp only [resid, msub_apply, sub_apply, msmul_apply, smul_apply, outer, ones]; grind
  have hcol : ∀ j, ∑ i, Y i j = 1 := fun j => by
    have := congrFun hY.col j
    rw [mv_apply, dot_comm, dot_ones_left] at this; exact this
  have hW1 : mv (tr W) (ones v) = vzero := funext fun j => by
    rw [mv_apply, dot_comm, dot_ones_left]
    change ∑ i, W i j = 0
    rw [fsum_congr fun i => hWe i j, sum_sub, hcol, fsum_const]; grind
  -- every quadratic value of the slack is nonnegative
  have hslack : ∀ x : Vec v, nsq (mv (tr W) x) ≤
      singleWall v k * (nsq x - (∑ i, x i) * (∑ i, x i) / v) := fun x => by
    have h3 := hs.transpose.2 (perp (ones v) v x)
    rw [nsq_perp hv (nsq_ones v), dot_ones_left] at h3
    have e : mv (tr W) (perp (ones v) v x) = mv (tr W) x := by
      rw [perp, mv_sub, mv_smul, hW1]
      funext i; simp only [sub_apply, smul_apply, vzero_apply]; grind
    rwa [e] at h3
  have hbasis : ∀ i, mv (tr W) (basis i) = W i := fun i => funext fun j => dot_basis _ i
  have hrowW : ∀ i, nsq (W i) ≤ singleWall v k * (1 - 1 / v) := fun i => by
    have := hslack (basis i)
    rw [hbasis, nsq_basis, sum_basis] at this; grind
  -- the total slack is zero, which forces uniform weights
  have hsum : ∑ i, ∑ j, ((Y i j - (k : Rat)⁻¹ * inc Ω i j) * (Y i j - (k : Rat)⁻¹ * inc Ω i j)) ≤ 0 := by
    have e1 : ∀ i, ∑ j, ((Y i j - (k : Rat)⁻¹ * inc Ω i j) * (Y i j - (k : Rat)⁻¹ * inc Ω i j)) =
        nsq (W i) + (1 / v - 1 / k) := fun i => by
      have e2 : ∀ j, (Y i j - (k : Rat)⁻¹ * inc Ω i j) * (Y i j - (k : Rat)⁻¹ * inc Ω i j) =
          W i j * W i j + (2 * (v : Rat)⁻¹ - 2 * (k : Rat)⁻¹) * Y i j +
            (k : Rat)⁻¹ * (k : Rat)⁻¹ * inc Ω i j - (v : Rat)⁻¹ * (v : Rat)⁻¹ := fun j => by
        have e3 : Y i j * inc Ω i j = Y i j := by
          by_cases ho : Ω i j = true
          · simp [inc, ho]
          · rw [hY.supp i j (by simpa using ho)]; grind
        have e4 := inc_sq Ω i j
        rw [hWe]
        generalize inc Ω i j = a at *
        have : (Y i j - (k : Rat)⁻¹ * a) * (Y i j - (k : Rat)⁻¹ * a) =
          Y i j * Y i j - 2 * (k : Rat)⁻¹ * (Y i j * a) + (k : Rat)⁻¹ * (k : Rat)⁻¹ * (a * a) := by grind
        rw [this, e3, e4]; grind
      rw [fsum_congr e2, sum_sub, sum_add, sum_add, sum_mul_left, sum_mul_left, hrow, h.row,
        fsum_const]
      change nsq (W i) + _ + _ - _ = _
      have a1 : (k : Rat)⁻¹ * (k : Rat)⁻¹ * k = 1 / k := by grind
      have a2 : (v : Rat) * ((v : Rat)⁻¹ * (v : Rat)⁻¹) = 1 / v := by grind
      rw [a1, a2]; grind
    refine Rat.le_trans (fsum_le fun i => ?_) (by rw [sum_zero]; exact Rat.le_refl)
    rw [e1]
    have h3 := hrowW i
    have h4 : singleWall v k * (1 - 1 / v) = 1 / k - 1 / v := by
      have : singleWall v k * (1 - 1 / v) = singleWall v k * (v - 1) / v := by grind
      rw [this, hwall]; grind
    rw [h4] at h3; grind
  have hzero : ∀ i j, Y i j = (k : Rat)⁻¹ * inc Ω i j := fun i j => by
    have h0 : ∀ i j, 0 ≤ (Y i j - (k : Rat)⁻¹ * inc Ω i j) * (Y i j - (k : Rat)⁻¹ * inc Ω i j) :=
      fun i j => sq_nonneg' _
    have h3 := le_fsum (fun i => fsum_nonneg (h0 i)) i
    have h4 := le_fsum (h0 i) j
    have h5 : (Y i j - (k : Rat)⁻¹ * inc Ω i j) * (Y i j - (k : Rat)⁻¹ * inc Ω i j) = 0 := by
      have := h0 i j; grind
    have := (Rat.mul_eq_zero.1 h5).elim id id; grind
  refine ⟨fun i j ho => by rw [hzero]; simp only [inc, ho, ite_true]; grind, ?_⟩
  -- inner products of two residual rows
  have hdotW : ∀ i j, dot (W i) (W j) = dot (inc Ω i) (inc Ω j) / (k * k) - 1 / v := fun i j => by
    have e2 : ∀ l, W i l * W j l = (k : Rat)⁻¹ * (k : Rat)⁻¹ * (inc Ω i l * inc Ω j l) -
        (v : Rat)⁻¹ * (Y i l + Y j l) + (v : Rat)⁻¹ * (v : Rat)⁻¹ := fun l => by
      rw [hWe, hWe, hzero i l, hzero j l]; grind
    unfold dot
    rw [fsum_congr e2, sum_add, sum_sub, sum_mul_left, sum_mul_left, sum_add, hrow, hrow, fsum_const]
    have a2 : (v : Rat) * ((v : Rat)⁻¹ * (v : Rat)⁻¹) = 1 / v := by grind
    rw [a2]; grind
  have hself : ∀ i, dot (inc Ω i) (inc Ω i) = k := fun i => by
    rw [← h.row i]; exact fsum_congr fun j => inc_sq Ω i j
  have hs1 : singleWall v k = (1 / k - 1 / v) * v / (v - 1) := by
    have : (1 / k - 1 / v : Rat) * v = singleWall v k * (v - 1) := by rw [hwall]; grind
    rw [this]; grind
  have hoff : ∀ i j, i ≠ j → dot (W i) (W j) = -(singleWall v k / v) := fun i j hij => by
    have hb : dot (basis i) (basis j) = 0 := by rw [dot_basis]; simp [basis, Ne.symm hij]
    have hr : ∀ i, nsq (W i) = 1 / k - 1 / v := fun i => by
      rw [nsq, hdotW, hself]; grind
    have h3 := hslack (basis i + basis j)
    have h4 := hslack (basis i - basis j)
    rw [mv_add, hbasis, hbasis, nsq_add, nsq_add, hb, hr, hr, nsq_basis, nsq_basis] at h3
    rw [mv_sub, hbasis, hbasis, nsq_sub, nsq_sub, hb, hr, hr, nsq_basis, nsq_basis] at h4
    have s1 : ∑ x, (basis i + basis j) x = 2 := by
      rw [fsum_congr fun x => add_apply (basis i) (basis j) x, sum_add, sum_basis, sum_basis]; grind
    have s2 : ∑ x, (basis i - basis j) x = 0 := by
      rw [fsum_congr fun x => sub_apply (basis i) (basis j) x, sum_sub, sum_basis, sum_basis]; grind
    rw [s1] at h3
    rw [s2] at h4
    have hq : (1 / k - 1 / v : Rat) = singleWall v k - singleWall v k / v := by
      have : (1 / k - 1 / v : Rat) = singleWall v k * (v - 1) / v := by rw [hwall]; grind
      rw [this]; grind
    rw [hq] at h3 h4
    have e5 : singleWall v k * (1 + 2 * 0 + 1 - 2 * 2 / v) =
        2 * singleWall v k - 4 * (singleWall v k / v) := by grind
    have e6 : singleWall v k * (1 - 2 * 0 + 1 - 0 * 0 / v) = 2 * singleWall v k := by grind
    rw [e5] at h3
    rw [e6] at h4
    grind
  -- the common intersection size is a natural number
  have hnat : ∀ i j, ∃ l : Nat, dot (inc Ω i) (inc Ω j) = l := fun i j => by
    obtain ⟨l, hl, -⟩ := size_nat fun x => Ω i x && Ω j x
    refine ⟨l, ?_⟩
    rw [← hl]
    refine fsum_congr fun x => ?_
    by_cases a : Ω i x = true <;> by_cases b : Ω j x = true <;> simp [inc, a, b]
  have hv2 : 2 ≤ v := by omega
  obtain ⟨lam, hlam⟩ := hnat ⟨0, by omega⟩ ⟨1, by omega⟩
  have hval : ∀ i j, i ≠ j → dot (inc Ω i) (inc Ω j) = lam := fun i j hij => by
    have h3 := hoff i j hij
    have h4 := hoff ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    rw [hdotW] at h3 h4
    rw [← hlam]
    have h5 : dot (inc Ω i) (inc Ω j) / (k * k : Rat) =
      dot (inc Ω ⟨0, by omega⟩) (inc Ω ⟨1, by omega⟩) / (k * k : Rat) := by grind
    grind
  have hB : IsBibd Ω k lam := ⟨h, fun i j => by
    rw [gram_apply]
    by_cases hij : i = j
    · subst hij; rw [hself]; simp only [one, ite_true]; grind
    · rw [hval i j hij]; simp only [one, hij, ite_false]; grind⟩
  exact ⟨lam, hB, bibd_count (by omega) hB⟩

/-- **Saturation characterizes symmetric designs.** -/
theorem wall_attained_iff_bibd {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : Regular Ω k) :
    (∃ Y, IsCert Ω (ones v) (ones v) Y ∧
      BoundSq (resid (ones v) (ones v) v Y) (singleWall v k)) ↔ ∃ lam, IsBibd Ω k lam :=
  ⟨fun ⟨_, hY, hs⟩ => (wall_forces_bibd hk hkv h hY hs).2.imp fun _ h => h.1,
    fun ⟨_, hB⟩ => ⟨_, uniform_isCert hk h, (bibd_opt hk hkv hB).2⟩⟩

end

/-! ### Instances -/

/-- All cells off the diagonal: a complete bipartite graph minus a perfect matching. -/
def offDiag (m : Nat) : Mask m m := fun i j => decide (i ≠ j)

theorem inc_offDiag {m : Nat} (i j : Fin m) : inc (offDiag m) i j = 1 - if j = i then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [inc, offDiag]; grind
  · simp [inc, offDiag, h, Ne.symm h]; grind

/-- The complete graph minus a perfect matching is a design with `k = m - 1`, `lam = m - 2`. -/
theorem offDiag_bibd (t : Nat) : IsBibd (offDiag (t + 2)) (t + 1) t := by
  have hr : ∀ i, ∑ j, inc (offDiag (t + 2)) i j = ((t + 1 : Nat) : Rat) := fun i => by
    rw [fsum_congr fun j => inc_offDiag i j, sum_sub, fsum_const, fsum_single i fun _ => 1,
      Rat.natCast_add, Rat.natCast_add]
    change (t + 2 : Rat) * 1 - 1 = t + 1; grind
  have hsym : ∀ i j, inc (offDiag (t + 2)) i j = inc (offDiag (t + 2)) j i := fun i j => by
    rw [inc_offDiag, inc_offDiag]; simp only [eq_comm]
  refine ⟨⟨hr, fun j => by rw [fsum_congr fun i => hsym i j]; exact hr j⟩, fun i j => ?_⟩
  rw [gram_apply]
  by_cases hij : i = j
  · subst hij
    have : dot (inc (offDiag (t + 2)) i) (inc (offDiag (t + 2)) i) = ((t + 1 : Nat) : Rat) := by
      rw [← hr i]; exact fsum_congr fun j => inc_sq _ i j
    rw [this]; simp only [one, ite_true]; grind
  · have e : ∀ l, inc (offDiag (t + 2)) i l * inc (offDiag (t + 2)) j l =
        1 - (if l = i then 1 else 0) - if l = j then 1 else 0 := fun l => by
      rw [inc_offDiag, inc_offDiag]
      by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp only [h1, h2, ite_true, ite_false]
      · exact absurd (h1.symm.trans h2) hij
      all_goals grind
    unfold dot
    rw [fsum_congr e, sum_sub, sum_sub, fsum_const, fsum_single i fun _ => 1,
      fsum_single j fun _ => 1, Rat.natCast_add]
    simp only [one, hij, ite_false]
    change (t + 2 : Rat) * 1 - 1 - 1 = _; grind

/-- Points and lines of the plane of order two, from the difference set `{0, 1, 3}` modulo 7. -/
def fano : Mask 7 7 := fun i j => [0, 1, 3].contains ((j.val + 7 - i.val) % 7)

theorem fano_bibd : IsBibd fano 3 1 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- Points and lines of the plane of order three, from `{0, 1, 3, 9}` modulo 13. -/
def planeThree : Mask 13 13 := fun i j => [0, 1, 3, 9].contains ((j.val + 13 - i.val) % 13)

theorem planeThree_bibd : IsBibd planeThree 4 1 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- The Heawood graph has squared optimum `2/9`. -/
theorem fano_opt : SignedOpt fano (ones 7) (ones 7) 7 (2 / 9) := by
  have h := (bibd_opt (by decide) (by decide) fano_bibd).1
  have e : singleWall 7 3 = 2 / 9 := by decide +kernel
  rw [e] at h; exact h

/-- The cycle of length eight as a four by four mask. -/
def cycleEight : Mask 4 4 := fun i j => decide (i = j) || decide ((i.val + 1) % 4 = j.val)

/-- **The cycle of length eight does not reach the wall.** Its largest squared odds ratio is `1/3`,
while its squared signed optimum is `1/2`. -/
theorem cycleEight_gap :
    SignedOpt cycleEight (ones 4) (ones 4) 4 (1 / 2) ∧
      MaxOdds cycleEight (ones 4) (ones 4) 4 (1 / 3) ∧ singleWall 4 2 = 1 / 3 ∧
      ¬ ∃ lam, IsBibd cycleEight 2 lam := by
  have hreg : Regular cycleEight 2 := ⟨by decide +kernel, by decide +kernel⟩
  have hopt : SignedOpt cycleEight (ones 4) (ones 4) 4 (1 / 2) := by
    constructor
    · refine ⟨_, uniform_isCert (by decide) hreg, resid_bound_of_perp (by decide) (nsq_ones 4)
        (uniform_isCert (by decide) hreg) (by decide +kernel) fun z hz => ?_⟩
      rw [dot_ones_left, fsum_four] at hz
      have e : ∀ i j, inc cycleEight i j = mat (m := 4) (n := 4)
        [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]] i j := by decide +kernel
      have e' : inc cycleEight = mat [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]] :=
        funext fun i => funext (e i)
      rw [smul_mv, nsq_smul, e']
      simp only [nsq, dot, mv, fsum_four]
      change ((2 : Nat) : Rat)⁻¹ * ((2 : Nat) : Rat)⁻¹ *
        ((1 * z 0 + 1 * z 1 + 0 * z 2 + 0 * z 3) * (1 * z 0 + 1 * z 1 + 0 * z 2 + 0 * z 3) +
        (0 * z 0 + 1 * z 1 + 1 * z 2 + 0 * z 3) * (0 * z 0 + 1 * z 1 + 1 * z 2 + 0 * z 3) +
        (0 * z 0 + 0 * z 1 + 1 * z 2 + 1 * z 3) * (0 * z 0 + 0 * z 1 + 1 * z 2 + 1 * z 3) +
        (1 * z 0 + 0 * z 1 + 0 * z 2 + 1 * z 3) * (1 * z 0 + 0 * z 1 + 0 * z 2 + 1 * z 3)) ≤ _
      have e2 : ((2 : Nat) : Rat)⁻¹ = 1 / 2 := by decide +kernel
      rw [e2]
      have h1 := sq_nonneg' (z 0 + z 2)
      have h2 : z 1 + z 3 = -(z 0 + z 2) := by grind
      have h3 : (z 0 + z 2) * (z 1 + z 3) = -((z 0 + z 2) * (z 0 + z 2)) := by rw [h2]; grind
      grind
    · intro Y s hY hs
      have hr := fun i => congrFun hY.row i
      have hc := fun i => congrFun hY.col i
      simp only [mv, dot, fsum_four, tr, ones] at hr hc
      have z02 := hY.supp 0 2 (by decide); have z03 := hY.supp 0 3 (by decide)
      have z10 := hY.supp 1 0 (by decide); have z13 := hY.supp 1 3 (by decide)
      have z20 := hY.supp 2 0 (by decide); have z21 := hY.supp 2 1 (by decide)
      have z31 := hY.supp 3 1 (by decide); have z32 := hY.supp 3 2 (by decide)
      have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3
      have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
      have h := hs.2 (vec [1, 0, -1, 0])
      have o : dot (ones 4) (vec [1, 0, -1, 0]) = 0 := by decide +kernel
      have n : nsq (vec [1, 0, -1, 0] : Vec 4) = 2 := by decide +kernel
      have e : mv (resid (ones 4) (ones 4) 4 Y) (vec [1, 0, -1, 0]) = mv Y (vec [1, 0, -1, 0]) := by
        rw [resid_mv, o]; funext i; simp only [sub_apply, smul_apply]; grind
      have v0 : (vec [1, 0, -1, 0] : Vec 4) 0 = 1 := rfl
      have v1 : (vec [1, 0, -1, 0] : Vec 4) 1 = 0 := rfl
      have v2 : (vec [1, 0, -1, 0] : Vec 4) 2 = -1 := rfl
      have v3 : (vec [1, 0, -1, 0] : Vec 4) 3 = 0 := rfl
      rw [e, n] at h
      simp only [nsq, dot, mv, fsum_four, v0, v1, v2, v3, z02, z03, z10, z13, z20, z21, z31,
        z32] at h r0 r1 r2 r3 c0 c1 c2 c3
      have p1 : Y 1 2 = 1 - Y 0 0 := by grind
      have p2 : Y 2 2 = Y 0 0 := by grind
      have p3 : Y 3 0 = 1 - Y 0 0 := by grind
      rw [p1, p2, p3] at h
      have := sq_nonneg' (2 * Y 0 0 - 1); grind
  have hw : singleWall 4 2 = 1 / 3 := by decide +kernel
  refine ⟨hopt, ⟨⟨fun i => decide (i = 0), ⟨0, by decide⟩, ⟨1, by decide⟩, by decide +kernel⟩,
    fun S h h' => ?_⟩, hw, fun ⟨lam, hB⟩ => ?_⟩
  · have := forall_sel_of_all (p := fun S : Sel 4 => !(decide (∃ i, S i = true) &&
      decide (∃ i, S i = false)) || decide (oddsSq (share 4 (ones 4) S)
        (share 4 (ones 4) (nbhd cycleEight S)) ≤ 1 / 3)) (by decide +kernel) S
    simpa [h, h'] using this
  · have h1 := hopt.unique (bibd_opt (by decide) (by decide) hB).1
    rw [hw] at h1; exact absurd h1 (by decide +kernel)

end HallGrassmannian
