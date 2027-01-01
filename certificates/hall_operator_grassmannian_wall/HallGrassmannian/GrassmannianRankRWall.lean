import HallGrassmannian.WeakHallUniqueness

/-!
# The matrix odds-ratio wall at every rank

The target is now `U Vᵀ` with orthonormal columns in `U` and `V`. A cut gives two symmetric
matrices of order `r`: the compression `A = Uᵀ P_S U` of the row projector and the compression
`B = Vᵀ P_T V` of the projector on the neighbourhood. They need not commute. The scalar wall, the
necessity of Hall's condition and the strict descent all extend, with `A ≤ B` in the Loewner order in
place of `a ≤ b`.
-/

namespace HallGrassmannian

section
variable {m n r : Nat}

/-- Orthonormal columns. -/
def Frame (U : Mat m r) : Prop := mm (tr U) U = one

/-- Rows outside `S` set to zero. -/
def keepRows (S : Sel m) (U : Mat m r) : Mat m r := fun i => if S i then U i else vzero

/-- The compression `Uᵀ P_S U`. -/
def compress (U : Mat m r) (S : Sel m) : Mat r r := mm (tr U) (keepRows S U)

/-- A supported solution of both tangent equations `Y V = U` and `Uᵀ Y = Vᵀ`. -/
structure FrameCert (Ω : Mask m n) (U : Mat m r) (V : Mat n r) (Y : Mat m n) : Prop where
  supp : Supported Ω Y
  row : mm Y V = U
  col : mm (tr U) Y = tr V

/-- The normal part `Y - U Vᵀ`. -/
def frameResid (U : Mat m r) (V : Mat n r) (Y : Mat m n) : Mat m n := Y - mm U (tr V)

/-- The test vector `P_S U c - U A c` of a cut. -/
def frameCut (U : Mat m r) (S : Sel m) (c : Vec r) : Vec m :=
  res S (mv U c) - mv U (mv (compress U S) c)

/-- The part of `x` orthogonal to the columns of `U`. -/
def normalPart (U : Mat m r) (x : Vec m) : Vec m := x - mv U (mv (tr U) x)

theorem keepRows_mv (S : Sel m) (U : Mat m r) (c : Vec r) : mv (keepRows S U) c = res S (mv U c) := by
  funext i
  simp only [mv, keepRows, res_apply]
  split
  · rfl
  · exact dot_vzero_left _

theorem compress_mv (U : Mat m r) (S : Sel m) (c : Vec r) :
    mv (compress U S) c = mv (tr U) (res S (mv U c)) := by
  rw [compress, mm_mv, keepRows_mv]

theorem compress_symm (U : Mat m r) (S : Sel m) (c d : Vec r) :
    dot c (mv (compress U S) d) = dot (mv (compress U S) c) d := by
  rw [compress_mv, compress_mv, adjoint, tr_tr, ← dot_res]
  exact adjoint _ _ _

theorem Frame.mv {U : Mat m r} (hU : Frame U) (c : Vec r) : mv (tr U) (mv U c) = c := by
  rw [← mm_mv, hU, one_mv]

theorem Frame.dot {U : Mat m r} (hU : Frame U) (c d : Vec r) :
    dot (HallGrassmannian.mv U c) (HallGrassmannian.mv U d) = HallGrassmannian.dot c d := by
  rw [adjoint', hU.mv]

theorem compress_quad (U : Mat m r) (S : Sel m) (c : Vec r) :
    dot c (mv (compress U S) c) = nsq (res S (mv U c)) := by
  rw [compress_mv, adjoint, tr_tr, dot_comm, nsq_res]

theorem compress_compl {V : Mat n r} (hV : Frame V) (T : Sel n) (z : Vec r) :
    mv (tr V) (res (compl T) (mv V z)) = z - mv (compress V T) z := by
  rw [res_compl, mv_sub, hV.mv, compress_mv]

theorem normalPart_orth {U : Mat m r} (hU : Frame U) (x : Vec m) : mv (tr U) (normalPart U x) = vzero := by
  rw [normalPart, mv_sub, hU.mv]; funext i; simp only [sub_apply, vzero_apply]; grind

theorem nsq_normalPart {U : Mat m r} (hU : Frame U) (x : Vec m) :
    nsq (normalPart U x) = nsq x - nsq (mv (tr U) x) := by
  rw [normalPart, nsq_sub, adjoint, nsq, nsq, nsq, hU.dot]; grind

theorem frameCut_eq (U : Mat m r) (S : Sel m) (c : Vec r) :
    frameCut U S c = normalPart U (res S (mv U c)) := by rw [frameCut, normalPart, compress_mv]

theorem FrameCert.row_mv {Ω : Mask m n} {U : Mat m r} {V : Mat n r} {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (c : Vec r) : mv Y (mv V c) = mv U c := by rw [← mm_mv, hY.row]

theorem FrameCert.col_mv {Ω : Mask m n} {U : Mat m r} {V : Mat n r} {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (c : Vec r) : mv (tr Y) (mv U c) = mv V c := by
  have h : mm (tr Y) U = V := by
    have := congrArg tr hY.col; rw [tr_mm, tr_tr, tr_tr] at this; exact this
  rw [← mm_mv, h]

theorem frameResid_mv {Ω : Mask m n} {U : Mat m r} {V : Mat n r} {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (y : Vec n) : mv (frameResid U V Y) y = mv Y (normalPart V y) := by
  rw [frameResid, sub_mv, mm_mv, normalPart, mv_sub, hY.row_mv]

theorem frameResid_row {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (c : Vec r) (y : Vec n) :
    dot (mv U c) (mv (frameResid U V Y) y) = 0 := by
  rw [frameResid, sub_mv, mm_mv, dot_sub_right, hU.dot, adjoint, hY.col_mv, adjoint, tr_tr]; grind

/-- The residual only sees normal parts, on both sides. -/
theorem frameResid_normal {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (x : Vec m) (y : Vec n) :
    dot (normalPart U x) (mv (frameResid U V Y) (normalPart V y)) =
      dot x (mv (frameResid U V Y) y) := by
  have e : mv (frameResid U V Y) (normalPart V y) = mv (frameResid U V Y) y := by
    rw [frameResid_mv hY, frameResid_mv hY]
    congr 1
    conv => lhs; rw [normalPart, normalPart_orth hV, mv_vzero]
    funext i; simp only [sub_apply, vzero_apply]; grind
  rw [e, normalPart, dot_sub_left, frameResid_row hU hY]; grind

/-- **The matrix odds-ratio wall.** For every rank, all orthonormal frames, all masks, all row sets
and all signed certificates, the two explicit test vectors have squared lengths `cᵀ A (I - A) c` and
`dᵀ B (I - B) d`, and their residual pairing is `cᵀ A (I - B) d`. -/
theorem grassmannian_wall {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (S : Sel m) (c d : Vec r) :
    nsq (frameCut U S c) =
      dot c (mv (mm (compress U S) (one - compress U S)) c) ∧
    nsq (frameCut V (nbhd Ω S) d) =
      dot d (mv (mm (compress V (nbhd Ω S)) (one - compress V (nbhd Ω S))) d) ∧
    dot (frameCut U S c) (mv (frameResid U V Y) (frameCut V (nbhd Ω S) d)) =
      dot c (mv (mm (compress U S) (one - compress V (nbhd Ω S))) d) := by
  have key : ∀ {k : Nat} {W : Mat k r} (_ : Frame W) (R : Sel k) (c : Vec r),
      nsq (frameCut W R c) = dot c (mv (mm (compress W R) (one - compress W R)) c) := by
    intro k W hW R c
    rw [frameCut_eq, nsq_normalPart hW, ← compress_quad, ← compress_mv, mm_mv, sub_mv, one_mv,
      mv_sub, dot_sub_right, compress_symm W R c (mv (compress W R) c)]
    rfl
  refine ⟨key hU S c, key hV _ d, ?_⟩
  have h0 := missing_block hY.supp S (mv U c) (mv V d)
  rw [res_compl, mv_sub, hY.row_mv, dot_sub_right] at h0
  rw [frameCut_eq, frameCut_eq, frameResid_normal hU hV hY, frameResid, sub_mv, dot_sub_right,
    mm_mv, ← compress_mv, mm_mv, sub_mv, one_mv, mv_sub, dot_sub_right, adjoint U, ← compress_mv,
    compress_symm U S c d, compress_symm U S c (mv (compress V (nbhd Ω S)) d)]
  have h1 : dot (res S (mv U c)) (mv U d) = dot (mv (compress U S) c) d := by
    rw [adjoint, ← compress_mv]
  grind

/-- The bilinear form of the wall. -/
theorem grassmannian_rayleigh {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) {s : Rat}
    (hs : BoundSq (frameResid U V Y) s) (S : Sel m) (c d : Vec r) :
    dot c (mv (mm (compress U S) (one - compress V (nbhd Ω S))) d) *
        dot c (mv (mm (compress U S) (one - compress V (nbhd Ω S))) d) ≤
      s * (dot c (mv (mm (compress U S) (one - compress U S)) c) *
        dot d (mv (mm (compress V (nbhd Ω S)) (one - compress V (nbhd Ω S))) d)) := by
  obtain ⟨h1, h2, h3⟩ := grassmannian_wall hU hV hY S c d
  rw [← h1, ← h2, ← h3]; exact hs.bilin _ _

/-! ### The odds matrix and the resolvent identity -/

/-- `O` is the odds matrix `A (I - A)⁻¹`. -/
def IsOdds (A O : Mat r r) : Prop := mm O (one - A) = A ∧ mm (one - A) O = A

theorem isOdds_of_inverse {A R : Mat r r} (h1 : mm R (one - A) = one) (h2 : mm (one - A) R = one) :
    IsOdds A (mm A R) := by
  refine ⟨by rw [mm_assoc, h1, mm_one], ?_⟩
  have e : mm (one - A) A = mm A (one - A) := by
    rw [mm_sub_left, mm_sub_right, one_mm, mm_one]
  rw [← mm_assoc, e, mm_assoc, h2, mm_one]

/-- **Resolvent identity without inverses.** -/
theorem resolvent_polynomial (A B : Mat r r) :
    mm B (one - A) - mm (one - B) A = B - A := by
  rw [mm_sub_right, mm_sub_left, one_mm, mm_one]
  funext i j; simp only [msub_apply, sub_apply]; grind

/-- **Resolvent identity.** `(I - B) (Odds B - Odds A) (I - A) = B - A`. The matrices need not
commute. -/
theorem resolvent_identity {A B OA OB : Mat r r} (hA : IsOdds A OA) (hB : IsOdds B OB) :
    mm (mm (one - B) (OB - OA)) (one - A) = B - A := by
  rw [mm_sub_right (one - B), mm_sub_left, hB.2, mm_assoc (one - B), hA.1, resolvent_polynomial]

/-! ### Descent across a violating direction -/

/-- **Exact descent identity.** With the same vector `z` in both restricted frames, twice the gain
minus the squared normal costs equals `zᵀ (A - B) z + ‖(A - B) z‖²`. No inverse appears. -/
theorem descent_identity {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) (S : Sel m)
    (T : Sel n) (z : Vec r) :
    2 * dot (res S (mv U z)) (mv (mm U (tr V)) (res (compl T) (mv V z))) -
        nsq (normalPart U (res S (mv U z))) - nsq (normalPart V (res (compl T) (mv V z))) =
      dot z (mv (compress U S - compress V T) z) + nsq (mv (compress U S - compress V T) z) := by
  have e1 : nsq (res (compl T) (mv V z)) = dot z z - dot z (mv (compress V T) z) := by
    rw [nsq_res, adjoint, compress_compl hV, dot_sub_left, dot_comm (mv (compress V T) z)]
  rw [nsq_normalPart hU, nsq_normalPart hV, e1, mm_mv, adjoint U, ← compress_mv,
    compress_compl hV, ← compress_quad, sub_mv]
  generalize mv (compress U S) z = p
  generalize mv (compress V T) z = q
  simp only [nsq, dot_sub_left, dot_sub_right, dot_comm z p, dot_comm z q, dot_comm q p]
  grind

theorem ip_outer_left (A : Mat m n) (x : Vec m) (y : Vec n) : ip (outer x y) A = dot x (mv A y) := by
  rw [ip_comm, ip_outer]

theorem mm_outer (A : Mat m r) (x : Vec r) (y : Vec n) : mm A (outer x y) = outer (mv A x) y :=
  mat_ext fun z => by rw [mm_mv, outer_mv, outer_mv, mv_smul]

theorem outer_mm (A : Mat r n) (x : Vec m) (y : Vec r) : mm (outer x y) A = outer x (mv (tr A) y) :=
  mat_ext fun z => by rw [mm_mv, outer_mv, outer_mv, adjoint]

theorem Frame.fsq {U : Mat m r} (hU : Frame U) : fsq U = r := by
  have h : ∀ l, nsq (tr U l) = 1 := fun l => by
    have : mm (tr U) U l l = one l l := by rw [hU]
    rw [one, ite_eq_left rfl] at this; exact this
  rw [fsq_columns, fsum_congr h, fsum_const]; grind

/-- A direction with positive gain gives a strictly cheaper factorization at every rank. -/
theorem frame_descent {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) (x : Vec m)
    (y : Vec n) (h : nsq (normalPart U x) + nsq (normalPart V y) < 2 * dot x (mv (mm U (tr V)) y)) :
    ∃ τ : Rat, 0 < τ ∧ NucLt (mm U (tr V) - τ * τ * outer x y) r := by
  generalize ha : mv (tr U) x = a
  generalize hb : mv (tr V) y = b
  have ex : x = mv U a + normalPart U x := by
    subst ha; funext i; simp only [normalPart, add_apply, sub_apply]; grind
  have ey : y = mv V b + normalPart V y := by
    subst hb; funext i; simp only [normalPart, add_apply, sub_apply]; grind
  have g0 : dot x (mv (mm U (tr V)) y) = dot a b := by rw [mm_mv, adjoint, ha, hb]
  have h1 : ip U ((-1 : Rat) * outer (normalPart U x) b) = 0 := by
    rw [ip_smul_right, ip_outer, adjoint, normalPart_orth hU, dot_vzero_left]; grind
  have h2 : ip V ((-1 : Rat) * outer y a) = -dot a b := by
    rw [ip_smul_right, ip_outer, adjoint, hb, dot_comm]; grind
  obtain ⟨τ, h3, h4⟩ := factor_descent U ((-1 : Rat) * outer (normalPart U x) b) V
    ((-1 : Rat) * outer y a) (colMat ((-1 : Rat) * normalPart U x)) (colMat (normalPart V y)) (by
      rw [h1, h2]
      simp only [HallGrassmannian.fsq, ip_colMat, dot_smul_left, dot_smul_right]
      change 0 < _ - (-1 * (-1 * nsq _) + nsq _) / 2
      rw [g0] at h; grind)
  refine ⟨τ, h3, ?_⟩
  rw [hU.fsq, hV.fsq] at h4
  have e1 : ((r : Rat) + r) / 2 = r := by grind
  rw [e1] at h4
  have e2 : mm U (tr V) - τ * τ * outer x y = mm U (tr V) + τ * τ *
      (mm U (tr ((-1 : Rat) * outer y a)) + mm ((-1 : Rat) * outer (normalPart U x) b) (tr V) +
        mm (colMat ((-1 : Rat) * normalPart U x)) (tr (colMat (normalPart V y)))) := by
    rw [tr_smul, tr_outer, mm_smul_right, mm_outer, mm_smul_left, outer_mm, tr_tr, mm_colMat]
    funext i j
    have p := congrFun ex i
    have q := congrFun ey j
    simp only [add_apply] at p q
    simp only [msub_apply, sub_apply, madd_apply, add_apply, msmul_apply, smul_apply, outer]
    generalize mv U a i = p1 at *
    generalize normalPart U x i = p2 at *
    generalize mv V b j = q1 at *
    generalize normalPart V y j = q2 at *
    rw [p, q]; grind
  rw [e2]; exact h4

/-- `X` agrees with `U Vᵀ` on every observed cell. -/
def FrameAgrees (Ω : Mask m n) (U : Mat m r) (V : Mat n r) (X : Mat m n) : Prop :=
  ∀ i j, Ω i j = true → X i j = mm U (tr V) i j

/-- **Every violating vector gives strict descent.** If `zᵀ (A - B) z > 0` for some cut, then
changing only unobserved cells along the rank one direction built from `z` gives a completion of
nuclear norm strictly below `r`. -/
theorem violating_vector_descent {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) (S : Sel m) (z : Vec r)
    (hz : 0 < dot z (mv (compress U S - compress V (nbhd Ω S)) z)) :
    ∃ X, FrameAgrees Ω U V X ∧ NucLt X r := by
  have h := descent_identity hU hV S (nbhd Ω S) z
  have h0 := nsq_nonneg (mv (compress U S - compress V (nbhd Ω S)) z)
  obtain ⟨τ, -, h2⟩ := frame_descent hU hV (res S (mv U z)) (res (compl (nbhd Ω S)) (mv V z))
    (by grind)
  refine ⟨_, fun i j hij => ?_, h2⟩
  have : res S (mv U z) i * res (compl (nbhd Ω S)) (mv V z) j = 0 := by
    simp only [res_apply, compl]
    by_cases hS : S i = true
    · have : nbhd Ω S j = true := nbhd_iff.2 ⟨i, hS, hij⟩
      simp [this]
    · simp [hS]
  simp only [msub_apply, sub_apply, msmul_apply, smul_apply, outer, this]; grind

/-! ### Optimality from a certificate and necessity of the Loewner condition -/

theorem frame_cert_contraction {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (hW : BoundSq (frameResid U V Y) 1) :
    BoundSq Y 1 := ⟨by decide, fun y => by
  have e : mv Y y = mv U (mv (tr V) y) + mv (frameResid U V Y) y := by
    rw [frameResid, sub_mv, mm_mv]; funext i; simp only [add_apply, sub_apply]; grind
  have h1 := hW.2 (normalPart V y)
  have e2 : mv (frameResid U V Y) (normalPart V y) = mv (frameResid U V Y) y := by
    rw [frameResid_mv hY, frameResid_mv hY]
    congr 1
    conv => lhs; rw [normalPart, normalPart_orth hV, mv_vzero]
    funext i; simp only [sub_apply, vzero_apply]; grind
  rw [e2, nsq_normalPart hV] at h1
  rw [e, nsq_add, frameResid_row hU hY, nsq, hU.dot]
  change nsq _ + _ + _ ≤ _; grind⟩

/-- A contractive residual makes `U Vᵀ` optimal, with value `r`. -/
theorem frame_cert_optimal {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (hW : BoundSq (frameResid U V Y) 1)
    {X : Mat m n} (hX : FrameAgrees Ω U V X) : ¬ NucLt X r := by
  refine not_nucLt_of_nucLe_dual (frame_cert_contraction hU hV hY hW) ?_
  have e : ip Y X = ip Y (mm U (tr V)) := fsum_congr fun i => fsum_congr fun j => by
    by_cases h : Ω i j = true
    · rw [hX i j h]
    · rw [hY.supp i j (by simpa using h)]; grind
  rw [e, ip_mm_right, tr_tr, hY.row]
  change (r : Rat) ≤ fsq U; rw [hU.fsq]; exact Rat.le_refl

/-- The target itself has nuclear norm exactly `r`. -/
theorem frame_target {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) :
    NucLe (mm U (tr V)) r ∧ ¬ NucLt (mm U (tr V)) r := by
  refine ⟨nucLe_of_factor U V rfl (by rw [hU.fsq, hV.fsq]; grind), ?_⟩
  have hF : BoundSq (mm U (tr V)) 1 := ⟨by decide, fun y => by
    rw [mm_mv, nsq, hU.dot]
    have h1 := nsq_nonneg (normalPart V y)
    rw [nsq_normalPart hV] at h1
    change nsq _ ≤ _; grind⟩
  refine not_nucLt_of_nucLe_dual hF ?_
  rw [ip_mm_right, tr_tr, mm_assoc, hV, mm_one]
  change (r : Rat) ≤ fsq U; rw [hU.fsq]; exact Rat.le_refl

/-- **Weak matrix Hall is necessary.** A certificate with residual norm at most one exists only if
`A ≤ B` in the Loewner order for every row set. -/
theorem weak_matrix_hall {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (hW : BoundSq (frameResid U V Y) 1)
    (S : Sel m) : LoewnerLE (compress U S) (compress V (nbhd Ω S)) := fun z => by
  apply Classical.byContradiction
  intro hn
  obtain ⟨X, h1, h2⟩ := violating_vector_descent (Ω := Ω) hU hV S z (by
    rw [sub_mv, dot_sub_right] at hn ⊢; grind)
  exact frame_cert_optimal hU hV hY hW h1 h2

/-- **Strict matrix Hall is necessary for a strict certificate.** If the residual norm is strictly
below one and `A` and `I - A` are positive, then `A < B`. The endpoint assumption cannot be dropped:
a vector fixed or killed by both compressions gives no strict inequality. -/
theorem strict_matrix_hall {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) {s : Rat} (hs1 : s < 1)
    (hs : BoundSq (frameResid U V Y) s) (S : Sel m) (hA : isPD (compress U S))
    (hA' : isPD (one - compress U S)) :
    LoewnerLT (compress U S) (compress V (nbhd Ω S)) := fun z hz => by
  apply Classical.byContradiction
  intro hn
  have hid := descent_identity hU hV S (nbhd Ω S) z
  have h0 := nsq_nonneg (mv (compress U S - compress V (nbhd Ω S)) z)
  have hq : 0 ≤ dot z (mv (compress U S - compress V (nbhd Ω S)) z) := by
    rw [sub_mv, dot_sub_right] at hn ⊢; grind
  have hx := frameResid_normal hU hV hY (res S (mv U z)) (res (compl (nbhd Ω S)) (mv V z))
  have hb := hs.bilin (normalPart U (res S (mv U z)))
    (normalPart V (res (compl (nbhd Ω S)) (mv V z)))
  rw [hx, frameResid, sub_mv, dot_sub_right, missing_block hY.supp S (mv U z) (mv V z)] at hb
  have n1 := nsq_nonneg (normalPart U (res S (mv U z)))
  have n2 := nsq_nonneg (normalPart V (res (compl (nbhd Ω S)) (mv V z)))
  have hx0 : nsq (normalPart U (res S (mv U z))) = 0 := by
    generalize nsq (normalPart U (res S (mv U z))) = p at *
    generalize nsq (normalPart V (res (compl (nbhd Ω S)) (mv V z))) = q at *
    generalize dot (res S (mv U z)) (mv (mm U (tr V)) (res (compl (nbhd Ω S)) (mv V z))) = g at *
    have h1 := sq_le_sq (g := p + q) (c := 2 * g) (by grind) (by grind)
    have h2 := four_mul_le p q
    have h3 := Rat.mul_nonneg hs.1 (b := (p + q) * (p + q) - 4 * (p * q)) (by grind)
    have h4 : (1 - s) * ((p + q) * (p + q)) ≤ 0 := by grind
    apply Classical.byContradiction
    intro hp
    have := Rat.mul_pos (a := 1 - s) (by grind) (Rat.mul_pos (a := p + q) (b := p + q)
      (by grind) (by grind))
    grind
  have e1 := nsq_eq_zero hx0
  have e2 : res S (mv U z) = mv U (mv (compress U S) z) := by
    funext i
    have := congrFun e1 i
    rw [normalPart, ← compress_mv] at this
    simp only [sub_apply, vzero_apply] at this; grind
  -- `w = A z` is fixed by `A`, so it vanishes
  have e3 : mv (compress U S) (mv (compress U S) z) = mv (compress U S) z := by
    rw [compress_mv U S (mv (compress U S) z), ← e2, res_res, ← compress_mv]
  have e4 : mv (compress U S) z = vzero := by
    apply Classical.byContradiction
    intro hw
    have := hA' _ hw
    rw [sub_mv, one_mv, e3, dot_sub_right] at this; grind
  have := hA z hz
  rw [e4, dot_vzero_right] at this; grind

/-- Elementary discriminant test. -/
theorem sq_le_mul_of_quadratic {g p q : Rat} (hq : 0 ≤ q)
    (h : ∀ t : Rat, 2 * (t * g) ≤ p + t * t * q) : g * g ≤ p * q := by
  by_cases h0 : q = 0
  · subst h0
    by_cases hg : g = 0
    · subst hg; grind
    · have := h ((p + 1) / (2 * g))
      have e : 2 * ((p + 1) / (2 * g) * g) = p + 1 := by grind
      rw [e] at this; grind
  · have hq' : 0 < q := by grind
    have h1 := h (g / q)
    have e : 2 * (g / q * g) = 2 * (g * g / q) := by grind
    have e2 : g / q * (g / q) * q = g * g / q := by grind
    rw [e, e2] at h1
    have : g * g / q ≤ p := by grind
    exact (div_le_iff' hq').1 this

/-- **The wall of one cut is at most one exactly when `A ≤ B`.** The left side bounds the target on
the missing rectangle `S × Tᶜ` by the lengths of the normal parts. No inverse and no commutation is
needed, and singular compressions are allowed. -/
theorem cut_wall_iff_loewner {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) (S : Sel m)
    (T : Sel n) :
    (∀ x y, dot (res S x) (mv (mm U (tr V)) (res (compl T) y)) *
        dot (res S x) (mv (mm U (tr V)) (res (compl T) y)) ≤
      nsq (normalPart U (res S x)) * nsq (normalPart V (res (compl T) y))) ↔
      LoewnerLE (compress U S) (compress V T) := by
  constructor
  · intro h z
    have h1 := h (mv U z) (mv V z)
    have hid := descent_identity hU hV S T z
    have h0 := nsq_nonneg (mv (compress U S - compress V T) z)
    have n1 := nsq_nonneg (normalPart U (res S (mv U z)))
    have n2 := nsq_nonneg (normalPart V (res (compl T) (mv V z)))
    rw [sub_mv, dot_sub_right] at hid ⊢
    generalize nsq (normalPart U (res S (mv U z))) = p at *
    generalize nsq (normalPart V (res (compl T) (mv V z))) = q at *
    generalize dot (res S (mv U z)) (mv (mm U (tr V)) (res (compl T) (mv V z))) = g at *
    have h2 := four_mul_le p q
    have h3 := abs_le_of_sq (g := 2 * g) (c := p + q) (by grind) (by grind)
    rw [sub_mv] at h0; grind
  · intro h x y
    refine sq_le_mul_of_quadratic (nsq_nonneg _) fun t => ?_
    rw [nsq_normalPart hU, nsq_normalPart hV, mm_mv, adjoint]
    generalize hx : res S x = x'
    generalize hy : res (compl T) y = y'
    have hx' : res S x' = x' := by rw [← hx, res_res]
    have hy' : res (compl T) y' = y' := by rw [← hy, res_res]
    generalize hw : mv (tr U) x' + t * mv (tr V) y' = w
    -- `‖w‖²` splits over the two restricted frames
    have e1 : nsq w = dot (res S (mv U w)) x' + t * dot (res (compl T) (mv V w)) y' := by
      rw [dot_res, hx', dot_res, hy', adjoint', adjoint', ← dot_smul_right, ← dot_add_right, hw]
      rfl
    have e2 : nsq (res S (mv U w)) + nsq (res (compl T) (mv V w)) ≤ nsq w := by
      have h1 := h w
      rw [sub_mv, dot_sub_right, compress_quad, compress_quad] at h1
      have h2 : nsq (res (compl T) (mv V w)) = nsq w - nsq (res T (mv V w)) := by
        rw [res_compl, nsq_sub, dot_comm, ← nsq_res, nsq, hV.dot]; simp only [nsq]; grind
      rw [h2]; grind
    have h3 := nsq_nonneg (res S (mv U w) - x')
    have h4 := nsq_nonneg (res (compl T) (mv V w) - t * y')
    rw [nsq_sub] at h3
    rw [nsq_sub, nsq_smul, dot_smul_right] at h4
    have e3 : nsq w = nsq (mv (tr U) x') + 2 * (t * dot (mv (tr U) x') (mv (tr V) y')) +
        t * t * nsq (mv (tr V) y') := by
      rw [← hw, nsq_add, nsq_smul, dot_smul_right]
    grind

end

end HallGrassmannian
