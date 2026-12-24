import RevPolytope.HeightWitness

/-!
# Mixtures equal to a balanced cycle

`Realizable k m a` says that `cyc k a = a C_k + (1 - a) C_kᵀ` is an average of `m` reversible
stochastic matrices. Each matrix used with positive weight is supported on the cycle. Its backward
probabilities `u i` satisfy `∏ u i = ∏ (1 - u i)`, and `u i = 0` forces `u (i - 1) = 1`.
Conversely every positive list of odds with product one comes from a reversible matrix.
-/

namespace RevPolytope

/-- `a C_k + (1 - a) C_kᵀ` is a weighted average of `m` reversible matrices. Zero weights are
allowed, so this means "at most `m` terms" for `m ≥ 1`. -/
def Realizable (k m : Nat) (a : Rat) : Prop :=
  ∃ (w : Fin m → Rat) (P : Fin m → Mat k), (∀ h, 0 ≤ w h) ∧ ∑ h, w h = 1 ∧
    (∀ h, Reversible (P h)) ∧ ∀ i j, cyc k a i j = ∑ h, w h * P h i j

/-- `θ` is the least upper bound of the forward weights reachable with `m` terms, and it is not
reached. -/
def IsUnattainedSup (k m : Nat) (θ : Rat) : Prop :=
  (∀ a, Realizable k m a → a < θ) ∧ ∀ b, b < θ → ∃ a, Realizable k m a ∧ b < a

/-- The backward probabilities of a reversible matrix supported on a cycle. -/
structure Row {k : Nat} (u : Fin k → Rat) : Prop where
  lo : ∀ i, 0 ≤ u i
  hi : ∀ i, u i ≤ 1
  bal : ∏ i, u i = ∏ i, (1 - u i)
  zero : ∀ i, u i = 0 → u (prv i) = 1

section
variable {k : Nat}

theorem cyc_prv (hk : 3 ≤ k) (a : Rat) (i : Fin k) : cyc k a i (prv i) = 1 - a := by
  have h := nxt_ne_prv hk i
  simp [cyc, h.symm, nxt_prv]; grind

theorem cyc_nxt (hk : 3 ≤ k) (a : Rat) (i : Fin k) : cyc k a i (nxt i) = a := by
  have h := nxt_nxt_ne hk i
  simp [cyc, h.symm]; grind

theorem cyc_off (a : Rat) {i j : Fin k} (h1 : j ≠ nxt i) (h2 : j ≠ prv i) : cyc k a i j = 0 := by
  have h3 : i ≠ nxt j := fun h => h2 (eq_nxt_iff.1 h)
  simp [cyc, h1, h3]; grind

/-- A row supported on the two neighbours. -/
theorem sum_two (hk : 3 ≤ k) (f : Fin k → Rat) (i : Fin k)
    (h : ∀ j, j ≠ nxt i → j ≠ prv i → f j = 0) : ∑ j, f j = f (nxt i) + f (prv i) := by
  have e : ∑ j, f j = ∑ j, ((if j = nxt i then f j else 0) + if j = prv i then f j else 0) := by
    refine fsum_congr fun j => ?_
    have hn := nxt_ne_prv hk i
    by_cases h1 : j = nxt i
    · subst h1; simp [hn]; grind
    · by_cases h2 : j = prv i
      · subst h2; simp [hn.symm]; grind
      · simp [h1, h2, h j h1 h2]; grind
  rw [e, sum_add, fsum_single, fsum_single]

/-- A reversible matrix supported on the cycle gives a balanced row. -/
theorem row_of_support (hk : 3 ≤ k) {P : Mat k} (hP : Reversible P)
    (hs : ∀ i j, j ≠ nxt i → j ≠ prv i → P i j = 0) :
    Row (fun i => P i (prv i)) ∧ ∀ i, P i (nxt i) = 1 - P i (prv i) := by
  obtain ⟨S, hS⟩ := hP
  have hst := hS.stoch
  have hfwd : ∀ i, P i (nxt i) = 1 - P i (prv i) := fun i => by
    have := sum_two hk (P i) i (hs i); rw [hst.row i] at this; grind
  refine ⟨⟨fun i => hst.nonneg i _, fun i => ?_, ?_, fun i h0 => ?_⟩, hfwd⟩
  · show P i (prv i) ≤ 1
    have h1 := hfwd i; have h2 := hst.nonneg i (nxt i); grind
  · have e1 : ∏ i, P i (prv i) = (∏ i, S i (prv i)) / ∏ i : Fin k, ∑ j, S i j := by
      rw [← prod_div]; exact prod_congr fun i _ => hS.eq i _
    have e2 : ∏ i, (1 - P i (prv i)) = (∏ i, S i (nxt i)) / ∏ i : Fin k, ∑ j, S i j := by
      rw [← prod_div]; exact prod_congr fun i _ => by rw [← hfwd]; exact hS.eq i _
    have e3 : ∏ i, S i (nxt i) = ∏ i, S i (prv i) := by
      rw [← fprod_nxt fun i => S i (prv i)]
      exact prod_congr fun i _ => by rw [prv_nxt]; exact hS.symm _ _
    rw [e1, e2, e3]
  · have h1 : S i (prv i) = 0 := by
      have h2 := hS.eq i (prv i)
      have h3 := hS.deg i
      have h4 : P i (prv i) = 0 := h0
      rw [h4] at h2
      grind
    have h2 : P (prv i) (nxt (prv i)) = 0 := by
      rw [hS.eq, nxt_prv, hS.symm, h1]; grind
    have h3 := hfwd (prv i)
    show P (prv i) (prv (prv i)) = 1
    grind

/-- The scalar data of a realization: weights, backward probabilities, and equal column sums. -/
theorem Realizable.rows (hk : 3 ≤ k) {m : Nat} {a : Rat} (h : Realizable k m a) :
    ∃ (w : Fin m → Rat) (u : Fin m → Fin k → Rat), (∀ h, 0 ≤ w h) ∧ ∑ h, w h = 1 ∧
      (∀ h, 0 < w h → Row (u h)) ∧ ∀ i, ∑ h, w h * u h i = 1 - a := by
  obtain ⟨w, P, hw, h1, hP, hM⟩ := h
  refine ⟨w, fun h i => P h i (prv i), hw, h1, fun h hpos => ?_, fun i => ?_⟩
  · refine (row_of_support hk (hP h) fun i j h1 h2 => ?_).1
    have h3 := hM i j
    rw [cyc_off a h1 h2] at h3
    have h4 := fsum_eq_zero (fun h => Rat.mul_nonneg (hw h) ((hP h).stoch.nonneg i j)) h3.symm h
    rcases Rat.mul_eq_zero.1 h4 with h | h
    · grind
    · exact h
  · rw [← hM, cyc_prv hk]

/-! ## Rebuilding a matrix from odds -/

theorem fprod_single (a : Fin k) (f : Fin k → Rat) : ∏ i, (if i = a then f i else 1) = f a := by
  have key : ∀ l : List (Fin k), l.Nodup → prod l (fun i => if i = a then f i else 1) =
      if a ∈ l then f a else 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b l ih =>
      intro hn
      have hn' := List.nodup_cons.1 hn
      rw [prod_cons, ih hn'.2]
      by_cases h : b = a
      · subst h; simp [hn'.1]
      · simp [h, Ne.symm h]
  rw [key _ (List.nodup_finRange k)]; simp

/-- Affinities along the cycle with prescribed successive ratios. -/
def edgeOf (z : Fin k → Rat) (j : Nat) : Rat := ∏ i, if i.val ≤ j then (z i)⁻¹ else 1

theorem edgeOf_pos {z : Fin k → Rat} (hz : ∀ i, 0 < z i) (j : Nat) : 0 < edgeOf z j :=
  prod_pos fun i _ => by
    split
    · exact Rat.inv_pos.2 (hz i)
    · decide

theorem edgeOf_step {z : Fin k → Rat} (hz : ∀ i, 0 < z i) (h1 : ∏ i, z i = 1) (i : Fin k) :
    edgeOf z (prv i).val = z i * edgeOf z i.val := by
  have hzi := hz i
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have e1 : edgeOf z (prv i).val = 1 := by
      have : edgeOf z (prv i).val = ∏ j, 1 / z j := by
        refine prod_congr fun j _ => ?_
        have hj := j.isLt
        have : j.val ≤ (prv i).val := by rw [prv_val]; simp only [h0, ite_true]; omega
        simp only [this, ite_true]; grind
      rw [this, prod_div, h1, fprod_const, one_pow']; grind
    have e2 : edgeOf z i.val = (z i)⁻¹ := by
      rw [← fprod_single i fun j => (z j)⁻¹]
      refine prod_congr fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · have : ¬ j.val ≤ i.val := fun h => hj (Fin.ext (by omega))
        simp [hj, this]
    rw [e1, e2]; grind
  · have e : edgeOf z i.val = edgeOf z (prv i).val * (z i)⁻¹ := by
      rw [← fprod_single i fun j => (z j)⁻¹]
      unfold edgeOf
      rw [← prod_mul]
      refine prod_congr fun j _ => ?_
      have hp : (prv i).val = i.val - 1 := by rw [prv_val]; simp [h0]
      by_cases hj : j = i
      · subst hj
        have : ¬ j.val ≤ (prv j).val := by omega
        simp [this]
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases h2 : j.val ≤ i.val
        · have : j.val ≤ (prv i).val := by omega
          simp only [h2, this, hj, ite_true, ite_false]; grind
        · have : ¬ j.val ≤ (prv i).val := by omega
          simp only [h2, this, hj, ite_false]; grind
    rw [e]; grind

/-- **Realization.** Positive odds `z` with product one are the backward-to-forward ratios of a
reversible matrix supported on the cycle. -/
theorem realize_odds (hk : 3 ≤ k) {z : Fin k → Rat} (hz : ∀ i, 0 < z i) (h1 : ∏ i, z i = 1) :
    ∃ P : Mat k, Reversible P ∧ ∀ i, P i (prv i) = z i / (1 + z i) ∧
      P i (nxt i) = 1 - z i / (1 + z i) ∧ ∀ j, j ≠ nxt i → j ≠ prv i → P i j = 0 := by
  let e := fun i : Fin k => edgeOf z i.val
  have he : ∀ i, 0 < e i := fun i => edgeOf_pos hz _
  have hstep : ∀ i, e (prv i) = z i * e i := edgeOf_step hz h1
  let S : Mat k := fun i j => (if j = nxt i then e i else 0) + if i = nxt j then e j else 0
  have hSn : ∀ i, S i (nxt i) = e i := fun i => by
    have := (nxt_nxt_ne hk i).symm
    simp only [S, this, ite_true, ite_false]; grind
  have hSp : ∀ i, S i (prv i) = e (prv i) := fun i => by
    have := (nxt_ne_prv hk i).symm
    simp only [S, this, nxt_prv, ite_true, ite_false]; grind
  have hS0 : ∀ i j, j ≠ nxt i → j ≠ prv i → S i j = 0 := fun i j h1 h2 => by
    have h3 : i ≠ nxt j := fun h => h2 (eq_nxt_iff.1 h)
    simp only [S, h1, h3, ite_false]; grind
  have hdeg : ∀ i, ∑ j, S i j = (1 + z i) * e i := fun i => by
    rw [sum_two hk (S i) i (hS0 i), hSn, hSp, hstep]; grind
  have hzp : ∀ i, 0 < 1 + z i := fun i => by have := hz i; grind
  have hd : ∀ i, 0 < (1 + z i) * e i := fun i => Rat.mul_pos (hzp i) (he i)
  refine ⟨normalize S, ⟨S, ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun _ _ => rfl⟩⟩,
    fun i => ⟨?_, ?_, fun j h2 h3 => ?_⟩⟩
  · show (if j = nxt i then e i else 0) + (if i = nxt j then e j else 0) =
      (if i = nxt j then e j else 0) + if j = nxt i then e i else 0
    exact Rat.add_comm _ _
  · have a1 := he i
    have a2 := he j
    show 0 ≤ (if j = nxt i then e i else 0) + if i = nxt j then e j else 0
    split <;> split <;> grind
  · rw [hdeg]; exact hd i
  · have a1 := he i; have a2 := hzp i; have a3 := hd i
    simp only [normalize, hdeg, hSp, hstep]; grind
  · have a1 := he i; have a2 := hzp i; have a3 := hd i
    simp only [normalize, hdeg, hSn]; grind
  · simp only [normalize, hS0 i j h2 h3]; grind

/-- Weights and odds with equal column sums give a realization of the balanced cycle. -/
theorem realizable_of_odds (hk : 3 ≤ k) {m : Nat} {w : Fin m → Rat} {z : Fin m → Fin k → Rat}
    {d : Rat} (hw : ∀ h, 0 ≤ w h) (h1 : ∑ h, w h = 1) (hz : ∀ h i, 0 < z h i)
    (hz1 : ∀ h, ∏ i, z h i = 1) (hd : ∀ i, ∑ h, w h * (z h i / (1 + z h i)) = d) :
    Realizable k m (1 - d) := by
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun h => realize_odds hk (hz h) (hz1 h)
  refine ⟨w, P, hw, h1, fun h => (hP h).1, fun i j => ?_⟩
  by_cases hj : j = nxt i
  · subst hj
    rw [cyc_nxt hk, ← h1, ← hd i, ← sum_sub]
    exact fsum_congr fun h => by rw [((hP h).2 i).2.1]; grind
  · by_cases hj' : j = prv i
    · subst hj'
      rw [cyc_prv hk]
      have : ∑ h, w h * P h i (prv i) = d := by
        rw [← hd i]; exact fsum_congr fun h => by rw [((hP h).2 i).1]
      rw [this]; grind
    · rw [cyc_off _ hj hj']
      exact ((fsum_congr fun h => by rw [((hP h).2 i).2.2 j hj hj']; grind).trans
        (sum_zero _)).symm

/-- More terms reach at least as much. -/
theorem Realizable.succ {m : Nat} {a : Rat} (h : Realizable k m a) : Realizable k (m + 1) a := by
  obtain ⟨w, P, hw, h1, hP, hM⟩ := h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at h1
    · exact h
  refine ⟨fun h => if hh : h.val < m then w ⟨h, hh⟩ else 0,
    fun h => if hh : h.val < m then P ⟨h, hh⟩ else P ⟨0, hm⟩, fun h => ?_, ?_, fun h => ?_,
    fun i j => ?_⟩
  · by_cases hh : h.val < m
    · simp [hh, hw]
    · simp [hh]
  · rw [fsum_succ_last, ← h1]; simp; grind
  · by_cases hh : h.val < m
    · simp [hh, hP]
    · simp [hh, hP]
  · rw [hM, fsum_succ_last]; simp; grind

theorem Realizable.mono {m m' : Nat} (hm : m ≤ m') {a : Rat} (h : Realizable k m a) :
    Realizable k m' a := by
  induction m' with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ n ih =>
    by_cases he : m = n + 1
    · subst he; exact h
    · exact (ih (by omega)).succ

/-- **Strict cycle cap.** For any number of terms, the forward weight is below `1 - 1/k`. -/
theorem realizable_lt (hk : 3 ≤ k) {m : Nat} {a : Rat} (h : Realizable k m a) :
    a < 1 - 1 / (k : Rat) := by
  obtain ⟨w, P, hw, h1, hP, hM⟩ := h
  have hc : Conv Reversible (cyc k a) := by
    refine ⟨(List.finRange m).map fun h => (w h, P h), fun x hx => ?_, ?_, fun i j => ?_⟩
    · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx; exact ⟨hw h, hP h⟩
    · rw [sum_map]; exact h1
    · rw [sum_map]; exact hM i j
  have h2 := conv_cycle_lt hc hk (c := id) fun _ _ h => h
  have h3 : ∑ i : Fin k, cyc k a (id i) (id (nxt i)) = (k : Rat) * a := by
    rw [← fsum_const]; exact fsum_congr fun i => cyc_nxt hk a i
  rw [h3] at h2
  have hk0 : (0 : Rat) < k := by exact_mod_cast (show 0 < k by omega)
  have : a < ((k : Rat) - 1) / k := by rw [lt_div_iff' hk0]; grind
  have e : 1 - 1 / (k : Rat) = ((k : Rat) - 1) / k := by grind
  rw [e]; exact this

end

end RevPolytope
