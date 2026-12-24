import HallGrassmannian.WeakHallUniqueness

/-!
# Tight cuts

A cut is tight when its rows hold exactly the mass its neighbourhood accepts. Under weak Hall the
tight cuts are closed under union and intersection, so they form a distributive lattice. Across a
tight cut every contractive certificate is pinned: it maps the restricted `v` to the restricted
`u`, and its transpose maps back. This forces both weighted sums of every signed crossing to vanish.
-/

namespace HallGrassmannian

section
variable {k m n : Nat}

/-- Union of two sets. -/
def join (S R : Sel n) : Sel n := fun i => S i || R i

/-- Intersection of two sets. -/
def meet (S R : Sel n) : Sel n := fun i => S i && R i

/-- The rows of `S` hold exactly what their neighbourhood accepts. -/
def Tight (Ω : Mask m n) (a : Vec m) (b : Vec n) (S : Sel m) : Prop :=
  massOn a S = massOn b (nbhd Ω S)

theorem massOn_modular (a : Vec n) (S R : Sel n) :
    massOn a (join S R) + massOn a (meet S R) = massOn a S + massOn a R := by
  unfold massOn; rw [← sum_add, ← sum_add]
  refine fsum_congr fun i => ?_
  simp only [res_apply, join, meet]
  by_cases h1 : S i = true <;> by_cases h2 : R i = true <;> simp [h1, h2] <;> grind

theorem nbhd_join (Ω : Mask m n) (S R : Sel m) :
    nbhd Ω (join S R) = join (nbhd Ω S) (nbhd Ω R) := funext (nbhd_union Ω S R)

theorem nbhd_meet_le (Ω : Mask m n) (S R : Sel m) (j : Fin n) (h : nbhd Ω (meet S R) j = true) :
    meet (nbhd Ω S) (nbhd Ω R) j = true := by
  obtain ⟨i, hi, ho⟩ := nbhd_iff.1 h
  have hi := Bool.and_eq_true_iff.1 hi
  exact Bool.and_eq_true_iff.2 ⟨nbhd_iff.2 ⟨i, hi.1, ho⟩, nbhd_iff.2 ⟨i, hi.2, ho⟩⟩

/-- The accepted mass of a neighbourhood is submodular. -/
theorem nbhd_submodular (Ω : Mask m n) {b : Vec n} (hb : ∀ j, 0 ≤ b j) (S R : Sel m) :
    massOn b (nbhd Ω (join S R)) + massOn b (nbhd Ω (meet S R)) ≤
      massOn b (nbhd Ω S) + massOn b (nbhd Ω R) := by
  have h1 := massOn_modular b (nbhd Ω S) (nbhd Ω R)
  have h2 := massOn_mono hb (nbhd_meet_le Ω S R)
  rw [nbhd_join]; grind

theorem sel_eq_of_mass {b : Vec n} (hb : ∀ j, 0 < b j) {S T : Sel n}
    (h : ∀ j, S j = true → T j = true) (hm : massOn b T ≤ massOn b S) : S = T := by
  funext j
  have h1 := sum_eq_forall (l := List.finRange n) (f := res S b) (g := res T b) (fun j _ => by
    simp only [res_apply]
    by_cases hS : S j = true
    · simp [hS, h j hS]
    · by_cases hT : T j = true <;> simp [hS, hT, Rat.le_of_lt (hb j)]) hm j (mem_fin j)
  simp only [res_apply] at h1
  have := hb j
  by_cases hS : S j = true
  · rw [hS, h j hS]
  · by_cases hT : T j = true
    · simp [hS, hT] at h1; grind
    · simp_all

/-- **Tight cuts form a lattice.** Union and intersection of tight cuts are tight, and the
neighbourhood of the intersection is the intersection of the neighbourhoods. -/
theorem tight_join_meet {Ω : Mask m n} {a : Vec m} {b : Vec n} (hb : ∀ j, 0 < b j)
    (hH : WeakHall Ω a b) {S R : Sel m} (hS : Tight Ω a b S) (hR : Tight Ω a b R) :
    Tight Ω a b (join S R) ∧ Tight Ω a b (meet S R) ∧
      nbhd Ω (meet S R) = meet (nbhd Ω S) (nbhd Ω R) := by
  have h1 := massOn_modular a S R
  have h2 := nbhd_submodular Ω (fun j => Rat.le_of_lt (hb j)) S R
  have h3 := hH (join S R)
  have h4 := hH (meet S R)
  have h5 := massOn_modular b (nbhd Ω S) (nbhd Ω R)
  unfold Tight at *
  refine ⟨by grind, by grind, sel_eq_of_mass hb (nbhd_meet_le Ω S R) ?_⟩
  rw [nbhd_join] at h3; grind

/-- The two operations distribute over each other. -/
theorem join_meet_distrib (S R T : Sel n) :
    meet S (join R T) = join (meet S R) (meet S T) ∧
      join S (meet R T) = meet (join S R) (join S T) := by
  constructor <;> funext i <;> simp only [join, meet] <;> cases S i <;> cases R i <;> cases T i <;> rfl

/-! ### Saturation of Cauchy-Schwarz -/

/-- Observed cells in the rows of `S` lie in the columns of `T`. -/
def Closed (Ω : Mask m n) (S : Sel m) (T : Sel n) : Prop :=
  ∀ i j, S i = true → Ω i j = true → T j = true

theorem closed_nbhd (Ω : Mask m n) (S : Sel m) : Closed Ω S (nbhd Ω S) :=
  fun i _ hi ho => nbhd_iff.2 ⟨i, hi, ho⟩

theorem closed_block {Ω : Mask m n} {Y : Mat m n} (hY : Supported Ω Y) {S : Sel m} {T : Sel n}
    (hc : Closed Ω S T) (x : Vec m) (y : Vec n) : dot (res S x) (mv Y (res (compl T) y)) = 0 := by
  have : res (compl T) y = res (compl (nbhd Ω S)) (res (compl T) y) := by
    funext j
    simp only [res_apply, compl]
    by_cases hN : nbhd Ω S j = true
    · obtain ⟨i, hi, ho⟩ := nbhd_iff.1 hN
      simp [hN, hc i j hi ho]
    · simp [hN]
  rw [this]; exact missing_block hY S x _

/-- A contraction is pinned on every balanced closed pair. -/
theorem balanced_pinned {Ω : Mask m n} {u : Vec m} {v : Vec n} {Y : Mat m n}
    (hY : IsCert Ω u v Y) (hb : BoundSq Y 1) {S : Sel m} {T : Sel n} (hc : Closed Ω S T)
    (he : nsq (res S u) = nsq (res T v)) :
    mv Y (res T v) = res S u ∧ mv (tr Y) (res S u) = res T v := by
  have h1 := closed_block hY.supp hc u v
  rw [res_compl, mv_sub, hY.row, dot_sub_right, ← nsq_res] at h1
  have h2 := hb.2 (res T v)
  have h3 := hb.transpose.2 (res S u)
  constructor <;> apply eq_of_nsq_sub <;> rw [nsq_sub]
  · rw [dot_comm]; grind
  · rw [← adjoint]; grind

/-- **Saturation at a tight cut.** The residual of a contractive certificate maps the column test
vector to the row test vector and its transpose maps it back. -/
theorem tight_saturation {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Y : Mat m n} (hY : IsCert Ω u v Y) (hW : BoundSq (resid u v N Y) 1) {S : Sel m}
    (hS : Tight Ω (sqv u) (sqv v) S) :
    mv (resid u v N Y) (cutVec N v (nbhd Ω S)) = cutVec N u S ∧
      mv (tr (resid u v N Y)) (cutVec N u S) = cutVec N v (nbhd Ω S) := by
  unfold Tight at hS
  rw [massOn_sqv, massOn_sqv] at hS
  obtain ⟨h1, h2⟩ := balanced_pinned hY ((cert_bound_iff hp.posN hp.lenu hp.lenv hY).1 hW)
    (closed_nbhd Ω S) hS
  have he : share N u S = share N v (nbhd Ω S) := by unfold share; rw [hS]
  constructor
  · have o : dot v (cutVec N v (nbhd Ω S)) = 0 := by
      rw [dot_comm]; exact cutVec_orth hp.posN hp.lenv _
    rw [resid_mv, o, cutVec, mv_sub, mv_smul, h1, hY.row, cutVec, he]
    funext i; simp only [sub_apply, smul_apply]; grind
  · have o : dot u (cutVec N u S) = 0 := by rw [dot_comm]; exact cutVec_orth hp.posN hp.lenu _
    rw [resid, tr_sub, tr_smul, tr_outer, sub_mv, smul_mv, outer_mv, o, cutVec, mv_sub, mv_smul,
      h2, hY.col, cutVec, he]
    funext i; simp only [sub_apply, smul_apply]; grind

/-- **Zero sums of a signed crossing.** For a contractive certificate and a tight cut, the block of
rows outside `S` and columns in the neighbourhood has vanishing weighted row and column sums. -/
theorem crossing_zero_sums {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Y : Mat m n} (hY : IsCert Ω u v Y) (hW : BoundSq (resid u v N Y) 1) {S : Sel m}
    (hS : Tight Ω (sqv u) (sqv v) S) :
    (∀ i, S i = false → dot (Y i) (res (nbhd Ω S) v) = 0) ∧
      ∀ j, nbhd Ω S j = true → dot (tr Y j) (res (compl S) u) = 0 := by
  unfold Tight at hS
  rw [massOn_sqv, massOn_sqv] at hS
  obtain ⟨h1, h2⟩ := balanced_pinned hY ((cert_bound_iff hp.posN hp.lenu hp.lenv hY).1 hW)
    (closed_nbhd Ω S) hS
  constructor
  · intro i hi
    have := congrFun h1 i
    simpa [mv, res_apply, hi] using this
  · intro j hj
    have h3 := congrFun h2 j
    have h4 := congrFun hY.col j
    simp only [mv, res_apply, hj, ite_true] at h3 h4
    rw [res_compl, dot_sub_right, h3, h4]; grind

end

end HallGrassmannian
