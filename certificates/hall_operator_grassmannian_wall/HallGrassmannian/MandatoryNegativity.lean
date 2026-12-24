import HallGrassmannian.RankTwoObstructions

/-!
# When a certificate must have negative entries

At rank one every weak Hall mask has a nonnegative certificate. At higher rank the two tangent
equations clash with nonnegativity. The first test is a sign rule: a nonnegative `Y` sends
nonnegative vectors to nonnegative vectors. The second uses a direction `c` in which both frames are
positive. A nonnegative certificate then links only rows and columns with equal ratios
`(U d)ᵢ / (U c)ᵢ = (V d)ⱼ / (V c)ⱼ`, for every other direction `d`. So its nonzero cells cannot be
connected when the rank is at least two, and with more than `r` distinct ratios it can never be a
strict certificate.
-/

namespace HallGrassmannian

section
variable {k m n r : Nat}

/-- Every entry is nonnegative. -/
def NonnegMat (Y : Mat m n) : Prop := ∀ i j, 0 ≤ Y i j

/-- The cells where `Y` is not zero. -/
def supportMask (Y : Mat m n) : Mask m n := fun i j => decide (Y i j ≠ 0)

/-! ### The sign rule -/

/-- A nonnegative certificate keeps the sign pattern of every nonnegative direction. -/
theorem nonneg_cert_signs {Ω : Mask m n} {U : Mat m r} {V : Mat n r} {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (hn : NonnegMat Y) (c : Vec r) :
    ((∀ i, 0 ≤ mv U c i) → ∀ j, 0 ≤ mv V c j) ∧ ((∀ j, 0 ≤ mv V c j) → ∀ i, 0 ≤ mv U c i) := by
  constructor
  · intro h j
    rw [← hY.col_mv c]
    exact fsum_nonneg fun i => Rat.mul_nonneg (hn i j) (h i)
  · intro h i
    rw [← hY.row_mv c]
    exact fsum_nonneg fun j => Rat.mul_nonneg (hn i j) (h j)

/-- The four rank two examples admit no nonnegative certificate at all, contractive or not. -/
theorem examples_need_negative_entries :
    (∀ Y, FrameCert rectMask rectU rectV Y → ¬ NonnegMat Y) ∧
      (∀ Y, FrameCert splitMask splitU rectV Y → ¬ NonnegMat Y) ∧
      (∀ Y, FrameCert (offDiag 4) diagU diagV Y → ¬ NonnegMat Y) ∧
      ∀ Y, FrameCert circMask circU circV Y → ¬ NonnegMat Y := by
  refine ⟨fun Y hY hn => ?_, fun Y hY hn => ?_, fun Y hY hn => ?_, fun Y hY hn => ?_⟩
  · exact absurd ((nonneg_cert_signs hY hn (vec [1, 1])).2 (by decide +kernel) 0)
      (by decide +kernel)
  · exact absurd ((nonneg_cert_signs hY hn (vec [1, 1])).2 (by decide +kernel) 0)
      (by decide +kernel)
  · exact absurd ((nonneg_cert_signs hY hn (vec [0, 1])).1 (by decide +kernel) 2)
      (by decide +kernel)
  · exact absurd ((nonneg_cert_signs hY hn (vec [1, 0])).1 (by decide +kernel) 3)
      (by decide +kernel)

/-! ### Equal ratios on the nonzero cells -/

/-- The weighted square identity behind the ratio rule, for vectors `u, x` on rows and `v, y` on
columns that `Y` exchanges. -/
theorem ratio_identity {Y : Mat m n} {u x : Vec m} {v y : Vec n} (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (h1 : mv Y v = u) (h2 : mv (tr Y) u = v) :
    ∑ i, ∑ j, u i * Y i j * v j * ((x i / u i - y j / v j) * (x i / u i - y j / v j)) =
      nsq x + nsq y - 2 * dot x (mv Y y) := by
  have e : ∀ i j, u i * Y i j * v j * ((x i / u i - y j / v j) * (x i / u i - y j / v j)) =
      x i * x i / u i * (Y i j * v j) + y j * y j / v j * (Y i j * u i) -
        2 * (x i * (Y i j * y j)) := fun i j => by
    have := hu i; have := hv j; grind
  have a1 : ∑ i, ∑ j, x i * x i / u i * (Y i j * v j) = nsq x := fsum_congr fun i => by
    rw [sum_mul_left]
    have : ∑ j, Y i j * v j = u i := congrFun h1 i
    rw [this]; have := hu i; grind
  have a2 : ∑ i, ∑ j, y j * y j / v j * (Y i j * u i) = nsq y := by
    rw [sum_comm]
    refine fsum_congr fun j => ?_
    rw [sum_mul_left]
    have : ∑ i, Y i j * u i = v j := congrFun h2 j
    rw [this]; have := hv j; grind
  have a3 : ∑ i, ∑ j, x i * (Y i j * y j) = dot x (mv Y y) := fsum_congr fun i => sum_mul_left _ _ _
  rw [fsum_congr fun i => fsum_congr (e i)]
  simp only [sum_sub, sum_add, sum_mul_left] at a1 a2 a3 ⊢
  rw [a1, a2, a3]

/-- **Equal ratios on every nonzero cell.** If `U c` and `V c` are positive, a nonnegative
certificate is nonzero only where the ratios of every second direction `d` agree. -/
theorem ratio_rigid {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V)
    {Y : Mat m n} (hY : FrameCert Ω U V Y) (hn : NonnegMat Y) {c : Vec r}
    (hu : ∀ i, 0 < mv U c i) (hv : ∀ j, 0 < mv V c j) (d : Vec r) {i : Fin m} {j : Fin n}
    (hij : Y i j ≠ 0) : mv U d i / mv U c i = mv V d j / mv V c j := by
  have h := ratio_identity (x := mv U d) (y := mv V d) hu hv (hY.row_mv c) (hY.col_mv c)
  have h0 : nsq (mv U d) + nsq (mv V d) - 2 * dot (mv U d) (mv Y (mv V d)) = 0 := by
    rw [hY.row_mv, nsq, nsq, hU.dot, hV.dot]; grind
  rw [h0] at h
  have p : ∀ i j, 0 ≤ mv U c i * Y i j * mv V c j *
      ((mv U d i / mv U c i - mv V d j / mv V c j) *
        (mv U d i / mv U c i - mv V d j / mv V c j)) := fun i j =>
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (hu i)) (hn i j))
      (Rat.le_of_lt (hv j))) (sq_nonneg' _)
  have h1 := fsum_eq_zero (p i) (fsum_eq_zero (fun i => fsum_nonneg (p i)) h i) j
  have hp : 0 < mv U c i * Y i j * mv V c j :=
    Rat.mul_pos (Rat.mul_pos (hu i) (by have := hn i j; grind)) (hv j)
  have h2 := (Rat.mul_eq_zero.1 h1).resolve_left (by grind)
  have h3 := (Rat.mul_eq_zero.1 h2).elim id id
  grind

/-- **Connected nonnegative certificates exist only at rank one.** If both frames are positive in a
common direction and the nonzero cells of a nonnegative certificate connect all rows and columns,
then `r ≤ 1`. -/
theorem nonneg_connected_rank_one {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (hn : NonnegMat Y) {c : Vec r}
    (hu : ∀ i, 0 < mv U c i) (hv : ∀ j, 0 < mv V c j) (hc : Connected (supportMask Y)) :
    r ≤ 1 := by
  apply Classical.byContradiction
  intro hr
  -- every direction is a multiple of `c`
  have key : ∀ d : Vec r, ∃ t : Rat, d = t * c := by
    intro d
    let ρ : Fin m ⊕ Fin n → Rat := Sum.elim (fun i => mv U d i / mv U c i)
      fun j => mv V d j / mv V c j
    have hρ : ∀ p q, Linked (supportMask Y) p q → ρ p = ρ q := by
      intro p q h
      induction h with
      | refl => rfl
      | edge h => exact ratio_rigid hU hV hY hn hu hv d (by simpa [supportMask] using h)
      | symm _ ih => exact ih.symm
      | trans _ _ h1 h2 => exact h1.trans h2
    have hm : 0 < m := by
      apply Classical.byContradiction
      intro h0
      have h1 := hU.dot (unit ⟨0, by omega⟩) (unit ⟨0, by omega⟩)
      have h2 : nsq (unit (⟨0, by omega⟩ : Fin r)) = 1 := nsq_unit _
      rw [nsq] at h2
      rw [h2] at h1
      have : m = 0 := by omega
      subst this
      exact absurd h1 (by simp [dot, List.finRange_zero])
    refine ⟨ρ (.inl ⟨0, hm⟩), ?_⟩
    have h1 : mv U d = ρ (.inl ⟨0, hm⟩) * mv U c := by
      funext i
      have h2 : ρ (.inl i) = ρ (.inl ⟨0, hm⟩) := hρ _ _ (hc _ _)
      have h3 : ρ (.inl i) = mv U d i / mv U c i := rfl
      rw [smul_apply, ← h2, h3]
      have := hu i; grind
    have h4 := congrArg (mv (tr U)) h1
    rw [mv_smul, hU.mv, hU.mv] at h4
    exact h4
  obtain ⟨a, ha⟩ := key (unit ⟨0, by omega⟩)
  obtain ⟨b, hb⟩ := key (unit ⟨1, by omega⟩)
  have a0 := congrFun ha ⟨0, by omega⟩
  have a1 := congrFun ha ⟨1, by omega⟩
  have b0 := congrFun hb ⟨0, by omega⟩
  have b1 := congrFun hb ⟨1, by omega⟩
  simp [unit] at a0 a1 b0 b1
  grind

/-! ### More than `r` distinct ratios -/

/-- More unknowns than equations: a nonzero solution supported on a given list of positions. -/
theorem null_on : ∀ (r : Nat) (J : List (Fin k)), J.Nodup → r < J.length → ∀ A : Mat r k,
    ∃ a : Vec k, (∃ j, a j ≠ 0) ∧ (∀ j, j ∉ J → a j = 0) ∧ mv A a = vzero := by
  intro r
  induction r with
  | zero =>
    intro J _ hl A
    match J, hl with
    | j :: J, _ =>
      refine ⟨unit j, ⟨j, by simp [unit]⟩, fun l hl => ?_, funext fun i => i.elim0⟩
      have : l ≠ j := fun h => hl (by simp [h])
      simp [unit, this]
  | succ r ih =>
    intro J hJ hl A
    by_cases h : ∃ p, p ∈ J ∧ A 0 p ≠ 0
    · obtain ⟨p, hp, hA⟩ := h
      have hlen := List.length_erase_of_mem hp
      obtain ⟨a, ⟨q, hq⟩, h2, h3⟩ := ih (J.erase p) (hJ.erase p) (by omega)
        fun i j => A i.succ j - A i.succ p / A 0 p * A 0 j
      have hap : a p = 0 := h2 p fun h => (hJ.mem_erase_iff.1 h).1 rfl
      refine ⟨a + (-(mv A a 0) / A 0 p) * unit p, ⟨q, ?_⟩, fun j hj => ?_, ?_⟩
      · have : q ≠ p := fun h => hq (by rw [h, hap])
        simp only [add_apply, smul_apply, unit, this, ite_false]; grind
      · have h4 : j ≠ p := fun h => hj (h ▸ hp)
        have h5 := h2 j fun h => hj (hJ.mem_erase_iff.1 h).2
        simp only [add_apply, smul_apply, unit, h4, ite_false, h5]; grind
      · funext i
        rw [mv_add, mv_smul]
        simp only [add_apply, smul_apply, mv_unit, vzero_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · grind
        · have h4 := congrFun h3 i
          have h5 : mv (fun i j => A i.succ j - A i.succ p / A 0 p * A 0 j : Mat r k) a i =
              mv A a i.succ - A i.succ p / A 0 p * mv A a 0 := by
            simp only [mv, dot]
            rw [← sum_mul_left, ← sum_sub]
            exact fsum_congr fun j => by grind
          rw [h5, vzero_apply] at h4; grind
    · obtain ⟨a, h1, h2, h3⟩ := ih J hJ (by omega) fun i j => A i.succ j
      refine ⟨a, h1, h2, funext fun i => ?_⟩
      refine Fin.cases ?_ (fun i => congrFun h3 i) i
      refine (fsum_congr fun j => ?_).trans (sum_zero (List.finRange k))
      by_cases hj : j ∈ J
      · have : A 0 j = 0 := Classical.byContradiction fun h0 => h ⟨j, hj, h0⟩
        rw [this]; grind
      · rw [h2 j hj]; grind

/-- **Too many ratios rule out strict nonnegative certificates.** Suppose `U c` and `V c` are
positive and the column ratios `(V d)ⱼ / (V c)ⱼ` take more than `r` distinct values. Then every
nonnegative certificate has residual norm at least one. -/
theorem nonneg_many_ratios {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U)
    (hV : Frame V) {Y : Mat m n} (hY : FrameCert Ω U V Y) (hn : NonnegMat Y) {c d : Vec r}
    (hu : ∀ i, 0 < mv U c i) (hv : ∀ j, 0 < mv V c j) (p : Fin k → Fin n) (hk : r < k)
    (hp : ∀ a b, mv V d (p a) / mv V c (p a) = mv V d (p b) / mv V c (p b) → a = b) {s : Rat}
    (hs : BoundSq (frameResid U V Y) s) : 1 ≤ s := by
  let ρ : Fin k → Rat := fun a => mv V d (p a) / mv V c (p a)
  let N : Mat m k := fun i a => if mv U d i / mv U c i = ρ a then mv U c i else 0
  let M : Mat n k := fun j a => if mv V d j / mv V c j = ρ a then mv V c j else 0
  have hr : ∀ i j, Y i j ≠ 0 → mv U d i / mv U c i = mv V d j / mv V c j := fun i j h =>
    ratio_rigid hU hV hY hn hu hv d h
  have hM : mm Y M = N := mat_eq fun i a => by
    have h1 : mv U c i = ∑ j, Y i j * mv V c j := (congrFun (hY.row_mv c) i).symm
    by_cases h : mv U d i / mv U c i = ρ a
    · simp only [N, h, ite_true]
      rw [h1]
      refine fsum_congr fun j => ?_
      by_cases h0 : Y i j = 0
      · rw [h0]; grind
      · simp only [M, ← hr i j h0, h, ite_true]
    · simp only [N, h, ite_false]
      refine (fsum_congr fun j => ?_).trans (sum_zero (List.finRange n))
      by_cases h0 : Y i j = 0
      · rw [h0]; grind
      · simp only [M, ← hr i j h0, h, ite_false]; grind
  have hN : mm (tr Y) N = M := mat_eq fun j a => by
    have h1 : mv V c j = ∑ i, Y i j * mv U c i := (congrFun (hY.col_mv c) j).symm
    by_cases h : mv V d j / mv V c j = ρ a
    · simp only [M, h, ite_true]
      rw [h1]
      refine fsum_congr fun i => ?_
      by_cases h0 : Y i j = 0
      · simp only [tr, h0]; grind
      · simp only [N, hr i j h0, h, ite_true, tr]
    · simp only [M, h, ite_false]
      refine (fsum_congr fun i => ?_).trans (sum_zero (List.finRange m))
      by_cases h0 : Y i j = 0
      · simp only [tr, h0]; grind
      · simp only [N, hr i j h0, h, ite_false]; grind
  obtain ⟨a, ⟨q, hq⟩, -, h0⟩ := null_on r (List.finRange k) (List.nodup_finRange k)
    (by simpa using hk) (mm (tr V) M)
  -- `y` is orthogonal to `V` and `Y` preserves its length
  have h1 : normalPart V (mv M a) = mv M a := by
    rw [normalPart, ← mm_mv (tr V), h0, mv_vzero]; funext i; simp only [sub_apply, vzero_apply]; grind
  have h2 : mv (frameResid U V Y) (mv M a) = mv N a := by
    rw [frameResid_mv hY, h1, ← mm_mv, hM]
  have h3 : nsq (mv N a) = nsq (mv M a) := by
    have e1 : mv N a = mv Y (mv M a) := by rw [← mm_mv, hM]
    have e2 : mv (tr Y) (mv N a) = mv M a := by rw [← mm_mv, hN]
    calc nsq (mv N a) = dot (mv N a) (mv Y (mv M a)) := by rw [← e1]; rfl
      _ = nsq (mv M a) := by rw [adjoint, e2]; rfl
  have h4 : mv M a (p q) = mv V c (p q) * a q := by
    refine Eq.trans (fsum_congr fun b => ?_) (fsum_single q fun b => mv V c (p q) * a b)
    by_cases hb : b = q
    · subst hb; simp only [M, ρ, ite_true]
    · have : ¬ mv V d (p q) / mv V c (p q) = ρ b := fun h => hb (hp q b h).symm
      simp only [M, this, hb, ite_false]; grind
  have h5 : 0 < nsq (mv M a) := by
    have h6 := nsq_nonneg (mv M a)
    apply Classical.byContradiction
    intro h7
    have h8 := congrFun (nsq_eq_zero (x := mv M a) (by grind)) (p q)
    rw [h4, vzero_apply] at h8
    exact (Rat.mul_eq_zero.1 h8).elim (fun h => by have := hv (p q); grind) hq
  have h9 := hs.2 (mv M a)
  rw [h2, h3] at h9
  exact Rat.le_of_mul_le_mul_right (by grind) h5

/-- With equal frames `U = V` from the six-row example, the identity matrix is a certificate. The
six rows have distinct ratios, so no nonnegative certificate is strict, even on the complete mask. -/
theorem equal_frames_not_strict :
    FrameCert (fun _ _ => true) circU circU one ∧
      ∀ Y s, FrameCert (fun _ _ => true) circU circU Y → NonnegMat Y →
        BoundSq (frameResid circU circU Y) s → 1 ≤ s :=
  ⟨⟨fun _ _ h => Bool.noConfusion h, one_mm _, mm_one _⟩, fun _ _ hY hn hs =>
    nonneg_many_ratios circU_frame circU_frame hY hn (c := vec [1, 0]) (d := vec [0, 1])
      (by decide +kernel) (by decide +kernel) (k := 6) id (by decide) (by decide +kernel) hs⟩

end

end HallGrassmannian
