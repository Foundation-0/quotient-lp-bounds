import HallGrassmannian.GrassmannianRankRWall

/-!
# Tests built from the unobserved cells

A matrix `D` that lives on the unobserved cells pairs to zero with every certificate. Projecting `D`
away from the column spaces of `U` and `V` therefore gives a number that every residual must
reproduce. This file turns that number into a lower bound for every certificate and into a strictly
cheaper completion. It also reduces the cut test to single cells when no two unobserved cells share
a row or a column.
-/

namespace HallGrassmannian

section
variable {k m n r : Nat}

theorem mat_eq {A B : Mat m n} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext (h i)

/-- `D` vanishes on every observed cell. -/
def OnHoles (Ω : Mask m n) (D : Mat m n) : Prop := ∀ i j, Ω i j = true → D i j = 0

/-- The part `(I - U Uᵀ) D (I - V Vᵀ)` of `D` that is normal to both frames. -/
def normalProj (U : Mat m r) (V : Mat n r) (D : Mat m n) : Mat m n :=
  mm (one - mm U (tr U)) (mm D (one - mm V (tr V)))

theorem tr_proj (U : Mat m r) : tr (one - mm U (tr U)) = one - mm U (tr U) := by
  rw [tr_sub, tr_one, tr_mm, tr_tr]

theorem resid_left {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) :
    mm (tr (one - mm U (tr U))) (frameResid U V Y) = frameResid U V Y := by
  have h : mm (tr U) (frameResid U V Y) = tr V - tr V := by
    rw [frameResid, mm_sub_right, hY.col, ← mm_assoc, hU, one_mm]
  rw [tr_proj, mm_sub_left, one_mm, mm_assoc, h, mm_sub_right]
  funext i j; simp only [msub_apply, sub_apply]; grind

theorem resid_right {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hV : Frame V) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) :
    mm (frameResid U V Y) (tr (one - mm V (tr V))) = frameResid U V Y := by
  have h : mm (frameResid U V Y) V = U - U := by
    rw [frameResid, mm_sub_left, hY.row, mm_assoc, hV, mm_one]
  rw [tr_proj, mm_sub_right, mm_one, ← mm_assoc, h, mm_sub_left]
  funext i j; simp only [msub_apply, sub_apply]; grind

/-- **Every certificate has the same pairing with a hole matrix.** -/
theorem resid_pairing {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V)
    {Y D : Mat m n} (hY : FrameCert Ω U V Y) (hD : OnHoles Ω D) :
    ip (frameResid U V Y) (normalProj U V D) = -ip (mm U (tr V)) D := by
  have h0 : ip Y D = 0 := by
    rw [← sum_zero (List.finRange m)]
    refine fsum_congr fun i => ?_
    rw [← sum_zero (List.finRange n)]
    refine fsum_congr fun j => ?_
    by_cases h : Ω i j = true
    · rw [hD i j h]; grind
    · rw [hY.supp i j (by simpa using h)]; grind
  rw [normalProj, ip_mm_left, resid_left hU hY, ip_mm_right, resid_right hV hY, frameResid,
    ip_sub_left, h0]
  grind

/-- A hole matrix whose normal part factors as `L Rᵀ` bounds every certificate from below. -/
theorem hole_lower_bound {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y D : Mat m n} (hY : FrameCert Ω U V Y) (hD : OnHoles Ω D) {s : Rat}
    (hs : BoundSq (frameResid U V Y) s) (L : Mat m k) (R : Mat n k)
    (hN : normalProj U V D = mm L (tr R)) :
    ip (mm U (tr V)) D * ip (mm U (tr V)) D ≤ s * (fsq L * fsq R) := by
  have h := hs.ip_factor L R
  rw [← hN, resid_pairing hU hV hY hD] at h
  grind

/-- **A hole matrix with more gain than cost gives a strictly better completion.** -/
theorem hole_descent {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {D : Mat m n} (hD : OnHoles Ω D) (L : Mat m k) (R : Mat n k)
    (hN : normalProj U V D = mm L (tr R)) (h : fsq L + fsq R < 2 * -ip (mm U (tr V)) D) :
    ∃ X, FrameAgrees Ω U V X ∧ NucLt X r := by
  have e1 : ip U (mm D V) = ip (mm U (tr V)) D := ip_mm_right _ _ _
  have e2 : ip V (mm (one - mm V (tr V)) (mm (tr D) U)) = 0 := by
    have h1 : mm (tr (one - mm V (tr V))) V = V - V := by
      rw [tr_proj, mm_sub_left, one_mm, mm_assoc, hV, mm_one]
    rw [ip_mm_left, h1, ip_sub_left]; grind
  obtain ⟨τ, h3, h4⟩ := factor_descent U (mm D V) V (mm (one - mm V (tr V)) (mm (tr D) U)) L R
    (by rw [e1, e2]; grind)
  rw [hU.fsq, hV.fsq] at h4
  have e3 : ((r : Rat) + r) / 2 = r := by grind
  rw [e3, ← hN] at h4
  have e4 : mm U (tr (mm (one - mm V (tr V)) (mm (tr D) U))) + mm (mm D V) (tr V) +
      normalProj U V D = D := by
    rw [tr_mm, tr_mm, tr_tr, tr_proj, normalProj, mm_sub_left, one_mm, mm_assoc (tr U),
      ← mm_assoc U (tr U), mm_sub_right D, mm_one, ← mm_assoc D]
    funext i j; simp only [madd_apply, add_apply, msub_apply, sub_apply]; grind
  rw [e4] at h4
  refine ⟨_, fun i j hij => ?_, h4⟩
  simp only [madd_apply, add_apply, msmul_apply, smul_apply, hD i j hij]; grind

/-- The Frobenius norm bounds the operator norm. -/
theorem boundSq_fsq (W : Mat m n) : BoundSq W (fsq W) := ⟨fsq_nonneg W, fun x => by
  unfold fsq ip
  rw [← sum_mul_right]
  exact fsum_le fun i => cauchy (W i) x⟩

/-- `s` is the least squared residual norm among all certificates, signed or not. -/
def MinResidSq (Ω : Mask m n) (U : Mat m r) (V : Mat n r) (s : Rat) : Prop :=
  (∃ Y, FrameCert Ω U V Y ∧ BoundSq (frameResid U V Y) s) ∧
    ∀ Y t, FrameCert Ω U V Y → BoundSq (frameResid U V Y) t → s ≤ t

/-! ### The cut test -/

/-- For every row set `S`, the target on the missing rectangle `S × N(S)ᶜ` is bounded by `s` times
the squared lengths of the normal parts. This is the squared wall of every cut at once. Test vectors
may vanish on part of the rectangle, so cuts that start from columns are included. -/
def CutWallLe (Ω : Mask m n) (U : Mat m r) (V : Mat n r) (s : Rat) : Prop :=
  ∀ (S : Sel m) (x : Vec m) (y : Vec n),
    dot (res S x) (mv (mm U (tr V)) (res (compl (nbhd Ω S)) y)) *
        dot (res S x) (mv (mm U (tr V)) (res (compl (nbhd Ω S)) y)) ≤
      s * (nsq (normalPart U (res S x)) * nsq (normalPart V (res (compl (nbhd Ω S)) y)))

/-- A wall of at most one is weak matrix Hall for every cut. -/
theorem CutWallLe.loewner {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {s : Rat} (hs : s ≤ 1) (h : CutWallLe Ω U V s) (S : Sel m) :
    LoewnerLE (compress U S) (compress V (nbhd Ω S)) :=
  (cut_wall_iff_loewner hU hV S _).1 fun x y => by
    have h1 := h S x y
    have h2 := Rat.mul_nonneg (a := 1 - s) (by grind) (Rat.mul_nonneg
      (nsq_nonneg (normalPart U (res S x)))
      (nsq_nonneg (normalPart V (res (compl (nbhd Ω S)) y))))
    grind

/-- The set with one element. -/
def only (i : Fin n) : Sel n := fun l => decide (l = i)

/-- The vector with a one in position `i`. -/
def unit (i : Fin n) : Vec n := fun l => if l = i then 1 else 0

theorem dot_unit (x : Vec n) (i : Fin n) : dot x (unit i) = x i := by
  rw [← fsum_single i x]; exact fsum_congr fun l => by simp only [unit]; split <;> grind

theorem mv_unit (A : Mat m n) (j : Fin n) (i : Fin m) : mv A (unit j) i = A i j := dot_unit _ _

theorem nsq_unit (i : Fin n) : nsq (unit i) = 1 := by rw [nsq, dot_unit, unit]; simp

theorem nsq_normal_unit {U : Mat m r} (hU : Frame U) (a : Rat) (i : Fin m) :
    nsq (normalPart U (a * unit i)) = a * a * (1 - nsq (U i)) := by
  have h : mv (tr U) (unit i) = U i := funext fun l => mv_unit _ _ _
  rw [nsq_normalPart hU, mv_smul, nsq_smul, nsq_smul, h, nsq_unit]; grind

/-- **Reduction to single cells.** If no two unobserved cells share a row or a column, the only
nonempty missing rectangles are single cells, and a bound on those bounds every cut. -/
theorem cutWall_of_cells {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) (hr : ∀ i j j', Ω i j = false → Ω i j' = false → j = j')
    (hc : ∀ i i' j, Ω i j = false → Ω i' j = false → i = i') {s : Rat} (hs : 0 ≤ s)
    (h : ∀ i j, Ω i j = false → mm U (tr V) i j * mm U (tr V) i j ≤
      s * ((1 - nsq (U i)) * (1 - nsq (V j)))) : CutWallLe Ω U V s := by
  intro S x y
  by_cases hE : ∃ i j, S i = true ∧ nbhd Ω S j = false
  · obtain ⟨i, j, hi, hj⟩ := hE
    have hij := nbhd_false.1 hj i hi
    have ex : res S x = x i * unit i := by
      funext l
      simp only [res_apply, smul_apply, unit]
      by_cases hl : l = i
      · subst hl; simp [hi]
      · have : S l = false := by
          cases h1 : S l
          · rfl
          · exact absurd (hc _ _ _ (nbhd_false.1 hj l h1) hij) hl
        simp [hl, this]
    have ey : res (compl (nbhd Ω S)) y = y j * unit j := by
      funext l
      simp only [res_apply, smul_apply, unit, compl]
      by_cases hl : l = j
      · subst hl; simp [hj]
      · have : nbhd Ω S l = true := by
          cases h1 : nbhd Ω S l
          · exact absurd (hr _ _ _ (nbhd_false.1 h1 i hi) hij) hl
          · rfl
        simp [hl, this]
    have e : dot (x i * unit i) (mv (mm U (tr V)) (y j * unit j)) =
        x i * y j * mm U (tr V) i j := by
      rw [dot_comm, mv_smul, dot_smul_right, dot_smul_left, dot_unit, mv_unit]; grind
    rw [ex, ey, nsq_normal_unit hU, nsq_normal_unit hV, e]
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (sq_nonneg' (x i)) (sq_nonneg' (y j)))
      (b := s * ((1 - nsq (U i)) * (1 - nsq (V j))) - mm U (tr V) i j * mm U (tr V) i j)
      (by have := h i j hij; grind)
    grind
  · have h0 : dot (res S x) (mv (mm U (tr V)) (res (compl (nbhd Ω S)) y)) = 0 := by
      by_cases hS : ∃ i, S i = true
      · obtain ⟨i, hi⟩ := hS
        have : res (compl (nbhd Ω S)) y = vzero := by
          funext j
          have hj : nbhd Ω S j = true := by
            cases h1 : nbhd Ω S j
            · exact absurd ⟨i, j, hi, h1⟩ hE
            · rfl
          simp [res_apply, compl, hj]
        rw [this, mv_vzero, dot_vzero_right]
      · have : res S x = vzero := by
          funext i
          have hi : S i = false := by
            cases h1 : S i
            · rfl
            · exact absurd ⟨i, h1⟩ hS
          simp [res_apply, hi]
        rw [this, dot_vzero_left]
    rw [h0]
    have := Rat.mul_nonneg hs (Rat.mul_nonneg (nsq_nonneg (normalPart U (res S x)))
      (nsq_nonneg (normalPart V (res (compl (nbhd Ω S)) y))))
    grind

/-- Under the same assumption a cut with a nonempty missing rectangle is a single row. -/
theorem cut_eq_only {Ω : Mask m n} (hc : ∀ i i' j, Ω i j = false → Ω i' j = false → i = i')
    {S : Sel m} {i : Fin m} {j : Fin n} (hi : S i = true) (hj : nbhd Ω S j = false) :
    S = only i := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [only, hi]
  · cases h1 : S l
    · simp [only, hl]
    · exact absurd (hc _ _ _ (nbhd_false.1 hj l h1) (nbhd_false.1 hj i hi)) hl

/-- The order two test for `A < B`, in a form that is checked by evaluation. -/
def StrictTest (A B : Mat 2 2) : Prop :=
  (B - A) 0 1 = (B - A) 1 0 ∧ 0 < (B - A) 0 0 ∧
    0 < (B - A) 0 0 * (B - A) 1 1 - (B - A) 0 1 * (B - A) 1 0

instance (A B : Mat 2 2) : Decidable (StrictTest A B) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem StrictTest.loewner {A B : Mat 2 2} (h : StrictTest A B) : LoewnerLT A B :=
  isPD_two h.1 h.2.1 h.2.2

/-- Strict matrix Hall on every cut whose missing rectangle is nonempty. -/
def StrictMatrixHall (Ω : Mask m n) (U : Mat m r) (V : Mat n r) : Prop :=
  ∀ S : Sel m, (∃ i j, S i = true ∧ nbhd Ω S j = false) →
    LoewnerLT (compress U S) (compress V (nbhd Ω S))

theorem strictMatrixHall_of_cells {Ω : Mask m n} {U : Mat m 2} {V : Mat n 2}
    (hc : ∀ i i' j, Ω i j = false → Ω i' j = false → i = i')
    (h : ∀ i j, Ω i j = false → StrictTest (compress U (only i)) (compress V (nbhd Ω (only i)))) :
    StrictMatrixHall Ω U V := by
  rintro S ⟨i, j, hi, hj⟩
  have hij := nbhd_false.1 hj i hi
  rw [cut_eq_only hc hi hj]; exact (h i j hij).loewner

end

end HallGrassmannian
