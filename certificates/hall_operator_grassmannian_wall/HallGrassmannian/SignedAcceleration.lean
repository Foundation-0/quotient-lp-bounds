import HallGrassmannian.WeakHallUniqueness

/-!
# Signed certificates beat nonnegative ones

A star has one hub row and hub column, `d` matched pairs of leaves, all hub spokes and the hub loop.
For every hub weight `x` and leaf weight `y` this file finds the smallest residual norm over all
signed certificates and over all nonnegative certificates. The signed optimum is strictly smaller
exactly when `2 x² < d y²`. The uniform stars, the star with hub mass `1/9` and the threshold `1/3`
are special cases. A star with different row and column weights is treated separately, because its
signed optimum is irrational.
-/

namespace HallGrassmannian

section
variable {m n d : Nat}

/-- `s` is the smallest squared residual norm over all certificates. -/
def SignedOpt (Ω : Mask m n) (u : Vec m) (v : Vec n) (N s : Rat) : Prop :=
  (∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) s) ∧
    ∀ Y s', IsCert Ω u v Y → BoundSq (resid u v N Y) s' → s ≤ s'

/-- `s` is the smallest squared residual norm over all certificates without negative entries. -/
def NonnegOpt (Ω : Mask m n) (u : Vec m) (v : Vec n) (N s : Rat) : Prop :=
  (∃ Y, IsCert Ω u v Y ∧ (∀ i j, 0 ≤ Y i j) ∧ BoundSq (resid u v N Y) s) ∧
    ∀ Y s', IsCert Ω u v Y → (∀ i j, 0 ≤ Y i j) → BoundSq (resid u v N Y) s' → s ≤ s'

theorem SignedOpt.unique {Ω : Mask m n} {u : Vec m} {v : Vec n} {N s s' : Rat}
    (h : SignedOpt Ω u v N s) (h' : SignedOpt Ω u v N s') : s = s' := by
  obtain ⟨⟨Y, h1, h2⟩, h3⟩ := h
  obtain ⟨⟨Y', h4, h5⟩, h6⟩ := h'
  have := h3 _ _ h4 h5; have := h6 _ _ h1 h2; grind

theorem NonnegOpt.unique {Ω : Mask m n} {u : Vec m} {v : Vec n} {N s s' : Rat}
    (h : NonnegOpt Ω u v N s) (h' : NonnegOpt Ω u v N s') : s = s' := by
  obtain ⟨⟨Y, h1, h0, h2⟩, h3⟩ := h
  obtain ⟨⟨Y', h4, h0', h5⟩, h6⟩ := h'
  have := h3 _ _ h4 h0' h5; have := h6 _ _ h1 h0 h2; grind

/-- Hub row, hub column and matched leaves. -/
def starMask (d : Nat) : Mask (d + 1) (d + 1) :=
  fun i j => decide (i = 0) || decide (j = 0) || decide (i = j)

/-- Weight `x` on the hub and `y` on every leaf. -/
def starVec (x y : Rat) (d : Nat) : Vec (d + 1) := Fin.cases x fun _ => y

/-- Squared length of the star weights. -/
def starN (x y : Rat) (d : Nat) : Rat := x * x + d * (y * y)

@[simp] theorem starVec_zero (x y : Rat) : starVec x y d 0 = x := rfl
@[simp] theorem starVec_succ (x y : Rat) (i : Fin d) : starVec x y d i.succ = y := rfl

theorem dot_succ (a b : Vec (d + 1)) : dot a b = a 0 * b 0 + ∑ i : Fin d, a i.succ * b i.succ :=
  fsum_succ _

theorem dot_starVec (x y : Rat) (z : Vec (d + 1)) :
    dot (starVec x y d) z = x * z 0 + y * ∑ i : Fin d, z i.succ := by
  rw [dot_succ, ← sum_mul_left]; rfl

theorem star_profile {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    Profile (starVec x y d) (starVec x y d) (starN x y d) := by
  have hl : nsq (starVec x y d) = starN x y d := by
    rw [nsq, dot_starVec]; simp only [starVec_zero, starVec_succ, starN]; rw [fsum_const]; grind
  have hpos : ∀ i, 0 < starVec x y d i := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hx
    · exact hy
  refine ⟨hpos, hpos, ?_, hl, hl⟩
  have h1 := Rat.mul_pos hx hx
  have h2 := Rat.mul_nonneg (a := (d : Rat)) (b := y * y) (by exact_mod_cast Nat.zero_le d)
    (sq_nonneg' y)
  unfold starN; grind

/-! ### Two tests that every certificate must pass -/

/-- Difference of two leaves. -/
def leafDiff (i j : Fin d) : Vec (d + 1) :=
  Fin.cases 0 fun a => (if a = i then 1 else 0) - if a = j then 1 else 0

/-- The hub direction orthogonal to the weights. -/
def hubVec (x y : Rat) (d : Nat) : Vec (d + 1) := Fin.cases (d * y) fun _ => -x

theorem dot_leafDiff (i j : Fin d) (z : Vec (d + 1)) :
    dot (leafDiff i j) z = z i.succ - z j.succ := by
  rw [dot_succ]
  have : ∀ a : Fin d, leafDiff i j a.succ * z a.succ =
      (if a = i then z a.succ else 0) - if a = j then z a.succ else 0 := fun a => by
    simp only [leafDiff, Fin.cases_succ]; split <;> split <;> grind
  rw [fsum_congr this, sum_sub, fsum_single i fun a => z a.succ, fsum_single j fun a => z a.succ]
  simp only [leafDiff, Fin.cases_zero]; grind

/-- Sum of the leaf diagonal entries. -/
def leafTrace (Y : Mat (d + 1) (d + 1)) : Rat := ∑ i : Fin d, Y i.succ i.succ

theorem star_margins {x y : Rat} {Y : Mat (d + 1) (d + 1)}
    (hY : IsCert (starMask d) (starVec x y d) (starVec x y d) Y) :
    y * ∑ j : Fin d, Y 0 j.succ = x * (1 - Y 0 0) ∧
    y * ∑ i : Fin d, Y i.succ 0 = x * (1 - Y 0 0) ∧
    leafTrace Y * (y * y) = d * (y * y) - x * x * (1 - Y 0 0) := by
  have h1 := congrFun hY.row 0
  have h2 := congrFun hY.col 0
  have h3 : ∀ i : Fin d, x * Y i.succ 0 + y * Y i.succ i.succ = y := fun i => by
    have h := congrFun hY.row i.succ
    rw [mv_apply, dot_comm, dot_starVec, starVec_succ] at h
    have : ∑ j : Fin d, Y i.succ j.succ = Y i.succ i.succ := by
      rw [← fsum_single i fun j => Y i.succ j.succ]
      refine fsum_congr fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      · rw [hY.supp i.succ j.succ (by
          have : i ≠ j := fun h => hj h.symm
          simp [starMask, Fin.succ_ne_zero, Fin.succ_inj, this])]
        simp [hj]
    rw [this] at h; exact h
  rw [mv_apply, dot_comm, dot_starVec, starVec_zero] at h1 h2
  have h2 : x * Y 0 0 + y * ∑ i : Fin d, Y i.succ 0 = x := h2
  have h4 : ∑ i : Fin d, (x * Y i.succ 0 + y * Y i.succ i.succ) = d * y := by
    rw [fsum_congr h3, fsum_const]
  rw [sum_add, sum_mul_left, sum_mul_left] at h4
  refine ⟨by grind, by grind, ?_⟩
  unfold leafTrace; grind

/-- **Leaf test.** The average of all leaf differences bounds the leaf diagonal. -/
theorem leaf_test {x y : Rat} (hd : 2 ≤ d) {Y : Mat (d + 1) (d + 1)}
    (hY : IsCert (starMask d) (starVec x y d) (starVec x y d) Y) {s t : Rat} {N : Rat}
    (hs : BoundSq (resid (starVec x y d) (starVec x y d) N Y) s) (ht : 0 < t) :
    2 * leafTrace Y ≤ d * (t + s / t) := by
  have h1 : ∀ i j : Fin d, 2 * (if i = j then 0 else Y i.succ i.succ + Y j.succ j.succ) ≤
      (t + s / t) * (if i = j then 0 else 2) := fun i j => by
    have h := hs.two_bilin (leafDiff i j) (leafDiff i j) ht
    have o : dot (starVec x y d) (leafDiff i j) = 0 := by
      rw [dot_comm, dot_leafDiff]; simp only [starVec_succ]; grind
    have e : dot (leafDiff i j) (mv (resid (starVec x y d) (starVec x y d) N Y) (leafDiff i j)) =
        Y i.succ i.succ - Y i.succ j.succ - Y j.succ i.succ + Y j.succ j.succ := by
      rw [resid_mv, o, dot_leafDiff]
      simp only [sub_apply, smul_apply, mv_apply, starVec_succ]
      rw [dot_comm (Y i.succ), dot_comm (Y j.succ), dot_leafDiff, dot_leafDiff]; grind
    have en : nsq (leafDiff i j) = if i = j then 0 else 2 := by
      rw [nsq, dot_leafDiff]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; grind
      · have hji : ¬ j = i := fun h => hij h.symm
        simp only [leafDiff, Fin.cases_succ, hij, hji, ite_true, ite_false]; grind
    rw [e, en] at h
    by_cases hij : i = j
    · simp [hij]
    · have hji : ¬ j = i := fun h => hij h.symm
      have z1 := hY.supp i.succ j.succ (by simp [starMask, Fin.succ_ne_zero, Fin.succ_inj, hij])
      have z2 := hY.supp j.succ i.succ (by simp [starMask, Fin.succ_ne_zero, Fin.succ_inj, hji])
      simp only [hij, ite_false, z1, z2] at h ⊢; grind
  have h2 := fsum_le fun i => fsum_le (h1 i)
  have e1 : ∀ i : Fin d, ∑ j, (2 * (if i = j then 0 else Y i.succ i.succ + Y j.succ j.succ)) =
      2 * ((d - 2) * Y i.succ i.succ + leafTrace Y) := fun i => by
    rw [sum_mul_left]
    have : ∑ j : Fin d, (if i = j then 0 else Y i.succ i.succ + Y j.succ j.succ) =
        ∑ j : Fin d, ((Y i.succ i.succ + Y j.succ j.succ) -
          if i = j then Y i.succ i.succ + Y j.succ j.succ else 0) :=
      fsum_congr fun j => by split <;> grind
    rw [this, sum_sub, sum_add, fsum_const,
      fsum_single' i fun j => Y i.succ i.succ + Y j.succ j.succ]
    unfold leafTrace; grind
  have e2 : ∀ i : Fin d, ∑ j, (t + s / t) * (if i = j then 0 else 2) =
      (t + s / t) * (2 * (d - 1)) := fun i => by
    rw [sum_mul_left]
    have : ∑ j : Fin d, (if i = j then 0 else 2 : Rat) = ∑ j : Fin d, (2 - if i = j then 2 else 0) :=
      fsum_congr fun j => by split <;> grind
    rw [this, sum_sub, fsum_const, fsum_single' i fun _ => 2]; grind
  rw [fsum_congr e1, fsum_congr e2, sum_mul_left, sum_add, sum_mul_left, fsum_const, fsum_const] at h2
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  change 2 * ((d - 2) * leafTrace Y + d * leafTrace Y) ≤ _ at h2
  apply Rat.le_of_mul_le_mul_left _ (c := 2 * ((d : Rat) - 1)) (by grind)
  grind

/-- **Hub test.** The centred hub direction bounds the hub loop from below. -/
theorem hub_test {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d) {Y : Mat (d + 1) (d + 1)}
    (hY : IsCert (starMask d) (starVec x y d) (starVec x y d) Y) {s t : Rat} {N : Rat}
    (hs : BoundSq (resid (starVec x y d) (starVec x y d) N Y) s) (ht : 0 < t) :
    -(2 * (Y 0 0 * starN x y d - x * x)) ≤ d * (y * y) * (t + s / t) := by
  obtain ⟨m1, m2, m3⟩ := star_margins hY
  have hN := (star_profile (d := d) hx hy).posN
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have o : dot (starVec x y d) (hubVec x y d) = 0 := by
    rw [dot_starVec]; simp only [hubVec, Fin.cases_zero, Fin.cases_succ]; rw [fsum_const]; grind
  have hdot : ∀ z : Vec (d + 1), dot (hubVec x y d) z = d * y * z 0 - x * ∑ i : Fin d, z i.succ :=
    fun z => by
    rw [dot_succ]; simp only [hubVec, Fin.cases_zero, Fin.cases_succ]; rw [sum_mul_left]; grind
  have hn : nsq (hubVec x y d) = d * starN x y d := by
    rw [nsq, hdot]; simp only [hubVec, Fin.cases_zero, Fin.cases_succ]; rw [fsum_const, starN]; grind
  have hY0 : mv Y (hubVec x y d) 0 = d * y * Y 0 0 - x * ∑ j : Fin d, Y 0 j.succ := by
    rw [mv_apply, dot_comm, hdot]
  have hYi : ∑ i : Fin d, mv Y (hubVec x y d) i.succ =
      d * y * ∑ i : Fin d, Y i.succ 0 - x * leafTrace Y := by
    have : ∀ i : Fin d, mv Y (hubVec x y d) i.succ = d * y * Y i.succ 0 - x * Y i.succ i.succ :=
      fun i => by
      rw [mv_apply, dot_comm, hdot]
      have : ∑ j : Fin d, Y i.succ j.succ = Y i.succ i.succ := by
        rw [← fsum_single i fun j => Y i.succ j.succ]
        refine fsum_congr fun j => ?_
        by_cases hj : j = i
        · simp [hj]
        · rw [hY.supp i.succ j.succ (by
            have : i ≠ j := fun h => hj h.symm
            simp [starMask, Fin.succ_ne_zero, Fin.succ_inj, this])]
          simp [hj]
      rw [this]
    rw [fsum_congr this, sum_sub, sum_mul_left, sum_mul_left]; rfl
  have h := hs.two_bilin ((-1 : Rat) * hubVec x y d) (hubVec x y d) ht
  rw [resid_mv, o, nsq_smul, hn, dot_smul_left, dot_sub_right, dot_smul_right, hdot, hY0, hYi] at h
  generalize ∑ j : Fin d, Y 0 j.succ = A at *
  generalize ∑ i : Fin d, Y i.succ 0 = B at *
  generalize leafTrace Y = T at *
  generalize Y 0 0 = α at *
  -- the bilinear value is `N (α N - x²) / y²`
  have key : (d * y * (d * y * α - x * A) - x * (d * y * B - x * T)) * (y * y) =
      starN x y d * (α * starN x y d - x * x) := by
    have e1 : (d * y * (d * y * α - x * A) - x * (d * y * B - x * T)) * (y * y) =
        d * d * (y * y) * (y * y) * α - d * x * (y * y) * (y * A) - d * x * (y * y) * (y * B) +
          x * x * (T * (y * y)) := by grind
    rw [e1, m1, m2, m3]; unfold starN; grind
  have hyy := Rat.mul_pos hy hy
  apply Rat.le_of_mul_le_mul_left _ hN
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hyy) (b := t * (d * starN x y d) +
    s * (d * starN x y d) / t - 2 * -(d * y * (d * y * α - x * A) - x * (d * y * B - x * T)))
    (by grind)
  have e2 : starN x y d * -(2 * (α * starN x y d - x * x)) =
      -(2 * ((d * y * (d * y * α - x * A) - x * (d * y * B - x * T)) * (y * y))) := by
    rw [key]; grind
  rw [e2]
  have e3 : s * (d * starN x y d) / t = d * starN x y d * (s / t) := by grind
  rw [e3] at h2; grind

theorem sq_le_of_param {c s : Rat} (hc : 0 < c) (h : ∀ t, 0 < t → 2 * c ≤ t + s / t) :
    c * c ≤ s := by
  have h1 := h c hc
  have h2 : c ≤ s / c := by grind
  exact (le_div_iff' hc).1 h2

/-! ### The explicit symmetric certificate -/

/-- Hub loop `α`, hub spokes `β` and leaf diagonal `γ`. -/
def starCert (d : Nat) (α β γ : Rat) : Mat (d + 1) (d + 1) :=
  Fin.cases (Fin.cases α fun _ => β) fun i => Fin.cases β fun j => if i = j then γ else 0

theorem starCert_mv (α β γ : Rat) (z : Vec (d + 1)) :
    mv (starCert d α β γ) z 0 = α * z 0 + β * ∑ i : Fin d, z i.succ ∧
      ∀ i : Fin d, mv (starCert d α β γ) z i.succ = β * z 0 + γ * z i.succ := by
  constructor
  · rw [mv_apply, dot_succ, ← sum_mul_left]; rfl
  · intro i
    rw [mv_apply, dot_succ, ← fsum_single' i fun j => γ * z j.succ]
    simp only [starCert, Fin.cases_zero, Fin.cases_succ]
    congr 1
    exact fsum_congr fun j => by split <;> grind

theorem starCert_tr (α β γ : Rat) : tr (starCert d α β γ) = starCert d α β γ := by
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [tr, starCert, Fin.cases_zero, Fin.cases_succ, eq_comm]

theorem starCert_isCert {x y α β γ : Rat} (h1 : α * x + d * (β * y) = x)
    (h2 : β * x + γ * y = y) :
    IsCert (starMask d) (starVec x y d) (starVec x y d) (starCert d α β γ) := by
  have hr : mv (starCert d α β γ) (starVec x y d) = starVec x y d := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [(starCert_mv α β γ _).1]; simp only [starVec_zero, starVec_succ]; rw [fsum_const]; grind
    · rw [(starCert_mv α β γ _).2]; simp only [starVec_zero, starVec_succ]; exact h2
  refine ⟨fun i j => ?_, hr, by rw [starCert_tr]; exact hr⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
  · simp [starMask] at h
  · simp [starMask] at h
  · simp [starMask] at h
  · have : i ≠ j := by
      intro hij; subst hij; simp [starMask] at h
    simp [starCert, this]

theorem leaf_cauchy (z : Fin d → Rat) :
    (∑ i, z i) * (∑ i, z i) ≤ d * ∑ i, z i * z i := by
  have h := cauchy (fun _ : Fin d => (1 : Rat)) z
  have e1 : dot (fun _ : Fin d => (1 : Rat)) z = ∑ i, z i := fsum_congr fun i => by grind
  have e2 : nsq (fun _ : Fin d => (1 : Rat)) = d := by
    unfold nsq dot; rw [fsum_const]; grind
  rw [e1, e2] at h; exact h

/-- The residual of the symmetric certificate acts as `γ` on leaf differences and as `η` on the hub
direction, so its squared norm is the larger of `γ²` and `η²`. -/
theorem starCert_bound {x y α β γ η s : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d)
    (h1 : α * x + d * (β * y) = x) (h2 : β * x + γ * y = y) (hη : η * y = α * y - β * x)
    (hγs : γ * γ ≤ s) (hηs : η * η ≤ s) :
    BoundSq (resid (starVec x y d) (starVec x y d) (starN x y d) (starCert d α β γ)) s := by
  have hp := star_profile (d := d) hx hy
  have hdn : 0 < d := by omega
  have hd' : (0 : Rat) < d := by exact_mod_cast hdn
  refine resid_bound_of_perp hp.posN hp.lenv (starCert_isCert h1 h2)
    (Rat.le_trans (sq_nonneg' γ) hγs) fun z hz => ?_
  rw [dot_starVec] at hz
  have hG := leaf_cauchy fun i => z i.succ
  have e0 := (starCert_mv α β γ z).1
  have ei := (starCert_mv α β γ z).2
  rw [nsq, dot_succ, nsq, dot_succ, e0]
  have e3 : ∑ i : Fin d, mv (starCert d α β γ) z i.succ * mv (starCert d α β γ) z i.succ =
      d * (β * z 0 * (β * z 0)) + 2 * (β * z 0 * γ) * ∑ i : Fin d, z i.succ +
        γ * γ * ∑ i : Fin d, z i.succ * z i.succ := by
    rw [← fsum_const, ← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
    exact fsum_congr fun i => by rw [ei]; grind
  rw [e3]
  generalize ∑ i : Fin d, z i.succ = G at *
  generalize ∑ i : Fin d, z i.succ * z i.succ = Q at *
  generalize z 0 = w at *
  -- the hub value and the leaf average are both multiplied by `η`
  have hyne : y ≠ 0 := Rat.ne_of_gt hy
  have hxne : x ≠ 0 := Rat.ne_of_gt hx
  have hG' : G = -(x * w) / y := by grind
  have hβ : (d : Rat) * β = x * (1 - α) / y := by grind
  have hγ : γ = 1 - β * x / y := by grind
  have hη' : η = α - β * x / y := by grind
  have k1 : α * w + β * G = η * w := by grind
  have k2 : d * (β * w) + γ * G = η * G := by
    have : d * (β * w) = x * (1 - α) / y * w := by grind
    rw [this]; grind
  have k3 : d * (β * w * (β * w)) + 2 * (β * w * γ) * G + γ * γ * (G * G / d) =
      η * η * (G * G / d) := by
    have : d * (β * w * (β * w)) + 2 * (β * w * γ) * G + γ * γ * (G * G / d) =
        (d * (β * w) + γ * G) * (d * (β * w) + γ * G) / d := by grind
    rw [this, k2]; grind
  have hR : 0 ≤ Q - G * G / d := by
    have : G * G / d ≤ Q := by rw [div_le_iff' hd']; grind
    grind
  have p1 := Rat.mul_nonneg (a := s - γ * γ) (by grind) hR
  have p2 := Rat.mul_nonneg (a := s - η * η) (by grind) (sq_nonneg' w)
  have p3 := Rat.mul_nonneg (a := s - η * η) (by grind) (sq_div_nonneg (a := G) hd')
  rw [k1]
  grind

/-! ### Exact optima for every weighted star -/

/-- The signed optimum `d y² / (2 x² + d y²)`. -/
def starSigned (x y : Rat) (d : Nat) : Rat := d * (y * y) / (2 * (x * x) + d * (y * y))

/-- The nonnegative optimum `(d y² - x²) / (d y²)` below the threshold. -/
def starNonneg (x y : Rat) (d : Nat) : Rat := (d * (y * y) - x * x) / (d * (y * y))

/-- The optimal hub loop `(2 x² - d y²) / (2 x² + d y²)`. It is negative below the threshold. -/
def starLoop (x y : Rat) (d : Nat) : Rat :=
  (2 * (x * x) - d * (y * y)) / (2 * (x * x) + d * (y * y))

/-- The optimal hub spoke. -/
def starSpoke (x y : Rat) (d : Nat) : Rat := 2 * (x * y) / (2 * (x * x) + d * (y * y))

theorem star_signed_lower {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d)
    {Y : Mat (d + 1) (d + 1)} (hY : IsCert (starMask d) (starVec x y d) (starVec x y d) Y) {s : Rat}
    (hs : BoundSq (resid (starVec x y d) (starVec x y d) (starN x y d) Y) s) :
    starSigned x y d * starSigned x y d ≤ s := by
  have hN := (star_profile (d := d) hx hy).posN
  have hxx := Rat.mul_pos hx hx
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  refine sq_le_of_param (div_pos' hq (by grind)) fun t ht => ?_
  have h1 := leaf_test hd hY hs ht
  have h2 := hub_test hx hy hd hY hs ht
  have h3 := (star_margins hY).2.2
  generalize t + s / t = r at *
  generalize leafTrace Y = T at *
  generalize Y 0 0 = α at *
  have hS : 0 < 2 * (x * x) + d * (y * y) := by grind
  have e : 2 * starSigned x y d = 2 * (d * (y * y)) / (2 * (x * x) + d * (y * y)) := by
    unfold starSigned; grind
  rw [e, div_le_iff' hS]
  unfold starN at *
  generalize hqd : (d : Rat) * (y * y) = q at *
  -- weighted sum of the two tests: weights `N` and `x²`
  have p1 := Rat.mul_nonneg (Rat.le_of_lt hN) (b := (d * r - 2 * T) * (y * y))
    (Rat.mul_nonneg (by grind) (Rat.le_of_lt hyy))
  have p2 := Rat.mul_nonneg (Rat.le_of_lt hxx) (b := q * r + 2 * (α * (x * x + q) - x * x))
    (by grind)
  have e1 : (d * r - 2 * T) * (y * y) = q * r - 2 * (T * (y * y)) := by grind
  rw [e1, h3] at p1
  apply Rat.le_of_mul_le_mul_left _ hq
  grind

theorem star_optimal_cert {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d) :
    IsCert (starMask d) (starVec x y d) (starVec x y d)
        (starCert d (starLoop x y d) (starSpoke x y d) (starSigned x y d)) ∧
      BoundSq (resid (starVec x y d) (starVec x y d) (starN x y d)
        (starCert d (starLoop x y d) (starSpoke x y d) (starSigned x y d)))
        (starSigned x y d * starSigned x y d) := by
  have hxx := Rat.mul_pos hx hx
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  have hS : 2 * (x * x) + d * (y * y) ≠ 0 := by grind
  have h1 : starLoop x y d * x + d * (starSpoke x y d * y) = x := by
    unfold starLoop starSpoke; grind
  have h2 : starSpoke x y d * x + starSigned x y d * y = y := by
    unfold starSigned starSpoke; grind
  exact ⟨starCert_isCert h1 h2, starCert_bound (η := -starSigned x y d) hx hy hd h1 h2
    (by unfold starSigned starLoop starSpoke; grind) Rat.le_refl (by grind)⟩

/-- **Signed optimum of every weighted star.** -/
theorem star_signed_opt {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d) :
    SignedOpt (starMask d) (starVec x y d) (starVec x y d) (starN x y d)
      (starSigned x y d * starSigned x y d) :=
  ⟨⟨_, star_optimal_cert hx hy hd⟩, fun _ _ hY hs => star_signed_lower hx hy hd hY hs⟩

theorem starCert_nonneg {α β γ : Rat} (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : 0 ≤ γ) :
    ∀ i j, 0 ≤ starCert d α β γ i j := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [starCert, Fin.cases_zero, Fin.cases_succ]
  · exact h1
  · exact h2
  · exact h2
  · split
    · exact h3
    · exact Rat.le_refl

/-- **Nonnegative optimum below the threshold.** For `2 x² ≤ d y²` the best nonnegative certificate
has squared residual norm `((d y² - x²) / (d y²))²`. -/
theorem star_nonneg_opt {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d)
    (hle : 2 * (x * x) ≤ d * (y * y)) :
    NonnegOpt (starMask d) (starVec x y d) (starVec x y d) (starN x y d)
      (starNonneg x y d * starNonneg x y d) := by
  have hxx := Rat.mul_pos hx hx
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  have hpos : 0 < starNonneg x y d := div_pos' (by grind) hq
  constructor
  · have hdy : (d : Rat) * y ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by grind) hy)
    have hq' : (d : Rat) * (y * y) ≠ 0 := Rat.ne_of_gt hq
    have h1 : (0 : Rat) * x + d * (x / (d * y) * y) = x := by
      have : (d : Rat) * (x / (d * y) * y) = x * (d * y) / (d * y) := by grind
      rw [this]; grind
    have h2 : x / (d * y) * x + starNonneg x y d * y = y := by unfold starNonneg; grind
    refine ⟨_, starCert_isCert h1 h2, starCert_nonneg Rat.le_refl
      (div_nonneg' (Rat.le_of_lt hx) (Rat.mul_nonneg (by grind) (Rat.le_of_lt hy)))
      (Rat.le_of_lt hpos), starCert_bound (η := -(x * x) / (d * (y * y))) hx hy hd h1 h2
      (by grind) Rat.le_refl ?_⟩
    have h3 : x * x / (d * (y * y)) ≤ starNonneg x y d := by
      unfold starNonneg; rw [div_le_iff' hq]
      have : (d * (y * y) - x * x) / (d * (y * y)) * (d * (y * y)) = d * (y * y) - x * x := by grind
      rw [this]; grind
    have h4 := sq_le_sq (div_nonneg' (Rat.le_of_lt hxx) (Rat.le_of_lt hq)) h3
    grind
  · intro Y s hY h0 hs
    refine sq_le_of_param hpos fun t ht => ?_
    have h1 := leaf_test hd hY hs ht
    have h3 := (star_margins hY).2.2
    have h4 := h0 0 0
    have h5 := Rat.mul_nonneg (Rat.le_of_lt hxx) h4
    generalize t + s / t = r at *
    generalize leafTrace Y = T at *
    generalize Y 0 0 = α at *
    have e : 2 * starNonneg x y d = 2 * (d * (y * y) - x * x) / (d * (y * y)) := by
      unfold starNonneg; grind
    rw [e, div_le_iff' hq]
    have := Rat.mul_nonneg (Rat.le_of_lt hyy) (b := d * r - 2 * T) (by grind)
    grind

/-- Above the threshold the signed optimum is itself nonnegative. -/
theorem star_nonneg_opt_above {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d)
    (hle : d * (y * y) ≤ 2 * (x * x)) :
    NonnegOpt (starMask d) (starVec x y d) (starVec x y d) (starN x y d)
      (starSigned x y d * starSigned x y d) := by
  have hxx := Rat.mul_pos hx hx
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  obtain ⟨h1, h2⟩ := star_optimal_cert hx hy hd
  exact ⟨⟨_, h1, starCert_nonneg (div_nonneg' (by grind) (by grind))
    (div_nonneg' (by have := Rat.mul_pos hx hy; grind) (by grind))
    (div_nonneg' (Rat.le_of_lt hq) (by grind)), h2⟩,
    fun _ _ hY _ hs => star_signed_lower hx hy hd hY hs⟩

theorem starSigned_lt_nonneg {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d) :
    starSigned x y d < starNonneg x y d ↔ 2 * (x * x) < d * (y * y) := by
  have hxx := Rat.mul_pos hx hx
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  have hS : 0 < 2 * (x * x) + d * (y * y) := by grind
  unfold starSigned starNonneg
  rw [div_lt_iff' hS]
  have e : (d * (y * y) - x * x) / (d * (y * y)) * (2 * (x * x) + d * (y * y)) =
      (d * (y * y) - x * x) * (2 * (x * x) + d * (y * y)) / (d * (y * y)) := by grind
  rw [e, lt_div_iff' hq]
  generalize (d : Rat) * (y * y) = q at *
  generalize x * x = p at *
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_nonneg (Rat.le_of_lt hxx) (b := 2 * p - q) (by grind); grind
  · intro h
    have := Rat.mul_pos hxx (b := q - 2 * p) (by grind); grind

/-- **Threshold.** Signs help exactly when `2 x² < d y²`. -/
theorem star_gap_iff {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hd : 2 ≤ d) :
    (∃ s s', SignedOpt (starMask d) (starVec x y d) (starVec x y d) (starN x y d) s ∧
      NonnegOpt (starMask d) (starVec x y d) (starVec x y d) (starN x y d) s' ∧ s < s') ↔
      2 * (x * x) < d * (y * y) := by
  have hyy := Rat.mul_pos hy hy
  have hd' : (2 : Rat) ≤ d := by exact_mod_cast hd
  have hq : 0 < d * (y * y) := Rat.mul_pos (by grind) hyy
  constructor
  · rintro ⟨s, s', h1, h2, h3⟩
    apply Classical.byContradiction; intro hn
    have e1 := h1.unique (star_signed_opt hx hy hd)
    have e2 := h2.unique (star_nonneg_opt_above hx hy hd (by grind)); grind
  · intro h
    refine ⟨_, _, star_signed_opt hx hy hd, star_nonneg_opt hx hy hd (by grind), ?_⟩
    have h1 := (starSigned_lt_nonneg hx hy hd).2 h
    have h2 : 0 < starSigned x y d := div_pos' hq (by have := Rat.mul_pos hx hx; grind)
    have := Rat.mul_pos (a := starNonneg x y d - starSigned x y d)
      (b := starNonneg x y d + starSigned x y d) (by grind) (by grind)
    grind

/-- For two leaves the threshold is hub mass `1/3`. -/
theorem hub_mass_threshold {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    (∃ s s', SignedOpt (starMask 2) (starVec x y 2) (starVec x y 2) (starN x y 2) s ∧
      NonnegOpt (starMask 2) (starVec x y 2) (starVec x y 2) (starN x y 2) s' ∧ s < s') ↔
      x * x / starN x y 2 < 1 / 3 := by
  have hN := (star_profile (d := 2) hx hy).posN
  rw [star_gap_iff hx hy (Nat.le_refl 2), div_lt_iff' hN]
  unfold starN
  have : ((2 : Nat) : Rat) = 2 := rfl
  rw [this]; constructor <;> intro h <;> grind

/-! ### Largest odds ratio over all cuts -/

/-- `r` is the largest squared odds ratio over nonempty proper sets of rows. -/
def MaxOdds (Ω : Mask m n) (u : Vec m) (v : Vec n) (N r : Rat) : Prop :=
  (∃ S : Sel m, (∃ i, S i = true) ∧ (∃ i, S i = false) ∧
    oddsSq (share N u S) (share N v (nbhd Ω S)) = r) ∧
  ∀ S : Sel m, (∃ i, S i = true) → (∃ i, S i = false) →
    oddsSq (share N u S) (share N v (nbhd Ω S)) ≤ r

/-- **The star with hub mass `1/9`.** The signed optimum is `4/5`, equal to the largest odds ratio,
with hub loop `-3/5`, that is flow `-1/15`. The nonnegative optimum is `7/8`. The difference is
`3/40`. -/
theorem star_one_ninth :
    SignedOpt (starMask 2) (starVec (1 / 3) (2 / 3) 2) (starVec (1 / 3) (2 / 3) 2) 1
      (4 / 5 * (4 / 5)) ∧
    NonnegOpt (starMask 2) (starVec (1 / 3) (2 / 3) 2) (starVec (1 / 3) (2 / 3) 2) 1
      (7 / 8 * (7 / 8)) ∧
    MaxOdds (starMask 2) (starVec (1 / 3) (2 / 3) 2) (starVec (1 / 3) (2 / 3) 2) 1
      (4 / 5 * (4 / 5)) ∧
    starLoop (1 / 3) (2 / 3) 2 = -3 / 5 ∧
    (1 / 3 : Rat) * starLoop (1 / 3) (2 / 3) 2 * (1 / 3) = -1 / 15 ∧
    (7 / 8 : Rat) - 4 / 5 = 3 / 40 := by
  have e1 : starN (1 / 3) (2 / 3) 2 = 1 := by decide +kernel
  have e2 : starSigned (1 / 3) (2 / 3) 2 = 4 / 5 := by decide +kernel
  have e3 : starNonneg (1 / 3) (2 / 3) 2 = 7 / 8 := by decide +kernel
  have h1 := star_signed_opt (x := 1 / 3) (y := 2 / 3) (d := 2) (by decide +kernel)
    (by decide +kernel) (by decide)
  have h2 := star_nonneg_opt (x := 1 / 3) (y := 2 / 3) (d := 2) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [e1, e2] at h1
  rw [e1, e3] at h2
  refine ⟨h1, h2, ⟨⟨fun i => decide (i = 1), ⟨1, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩,
    fun S h h' => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := forall_sel_of_all (p := fun S : Sel 3 => !(decide (∃ i, S i = true) &&
    decide (∃ i, S i = false)) || decide (oddsSq (share 1 (starVec (1 / 3) (2 / 3) 2) S)
      (share 1 (starVec (1 / 3) (2 / 3) 2) (nbhd (starMask 2) S)) ≤ 4 / 5 * (4 / 5)))
    (by decide +kernel) S
  simpa [h, h'] using this

end

end HallGrassmannian
