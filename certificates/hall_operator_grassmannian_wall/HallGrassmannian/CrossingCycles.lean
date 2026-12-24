import HallGrassmannian.ResidualGraph

/-!
# Which crossings can carry signed entries

A contractive certificate can be nonzero in a block between two different classes exactly when the
observed cells of that block contain a cycle. The file proves both directions, transfers the
criterion to a given tight cut, characterizes strict certificates by strict Hall, and records two
explicit witnesses, of order three with weights and of order four with equal weights.
-/

namespace HallGrassmannian

section
variable {k m n : Nat}

/-- A cycle in a bipartite graph: distinct rows `r t` and columns `c t` with the cells
`(r t, c t)` and `(r (t + 1), c t)`, where the index wraps around. -/
structure AltCycle (E : Fin m → Fin n → Prop) (k : Nat) (r : Fin (k + 2) → Fin m)
    (c : Fin (k + 2) → Fin n) : Prop where
  rinj : ∀ s t, r s = r t → s = t
  cinj : ∀ s t, c s = c t → s = t
  on : ∀ t, E (r t) (c t)
  off : ∀ t, E (r (t + 1)) (c t)

/-- The bipartite graph `E` contains a cycle. -/
def HasCycle (E : Fin m → Fin n → Prop) : Prop := ∃ k r c, AltCycle (m := m) (n := n) E k r c

theorem exists_least {P : Nat → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ l, l < k → ¬ P l := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ l, l < k ∧ P l
    · obtain ⟨l, hl, hP⟩ := h; exact ih l hl hP
    · exact ⟨k, hk, fun l hl hP => h ⟨l, hl, hP⟩⟩

/-- An array in which no nonzero entry is alone in its row or column contains a cycle. -/
theorem hasCycle_of_no_leaf {E : Fin m → Fin n → Prop} {H : Mat m n}
    (hE : ∀ i j, H i j ≠ 0 → E i j) (hr : ∀ i j, H i j ≠ 0 → ∃ j', j' ≠ j ∧ H i j' ≠ 0)
    (hc : ∀ i j, H i j ≠ 0 → ∃ i', i' ≠ i ∧ H i' j ≠ 0) (h0 : ∃ i j, H i j ≠ 0) :
    HasCycle E := by
  let V := { p : Fin m × Fin n // H p.1 p.2 ≠ 0 }
  have hs : ∀ p : V, ∃ q : V, H q.1.1 p.1.2 ≠ 0 ∧ q.1.1 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2 := by
    rintro ⟨⟨i, j⟩, hp⟩
    obtain ⟨i', hi, h1⟩ := hc i j hp
    obtain ⟨j', hj, h2⟩ := hr i' j h1
    exact ⟨⟨(i', j'), h2⟩, h1, hi, hj⟩
  obtain ⟨i₀, j₀, h0⟩ := h0
  let w : Nat → V := fun t => Nat.rec ⟨(i₀, j₀), h0⟩ (fun _ p => Classical.choose (hs p)) t
  have hw : ∀ t, H (w (t + 1)).1.1 (w t).1.2 ≠ 0 ∧ (w (t + 1)).1.1 ≠ (w t).1.1 ∧
      (w (t + 1)).1.2 ≠ (w t).1.2 := fun t => Classical.choose_spec (hs (w t))
  have hon : ∀ t, H (w t).1.1 (w t).1.2 ≠ 0 := fun t => (w t).2
  generalize hi : (fun t => (w t).1.1) = i
  generalize hj : (fun t => (w t).1.2) = j
  have hw' : ∀ t, H (i (t + 1)) (j t) ≠ 0 ∧ i (t + 1) ≠ i t ∧ j (t + 1) ≠ j t := by
    subst hi; subst hj; exact hw
  have hon' : ∀ t, H (i t) (j t) ≠ 0 := by subst hi; subst hj; exact hon
  have hrep : ∃ k, 0 < k ∧ ∃ s, i s = i (s + k) ∨ j s = j (s + k) := by
    apply Classical.byContradiction
    intro hn
    have hne : ∀ a b, a < b → i a ≠ i b := fun a b hab he =>
      hn ⟨b - a, by omega, a, .inl (by rw [show a + (b - a) = b by omega]; exact he)⟩
    have hnd : ((List.range (m + 1)).map i).Nodup :=
      List.Pairwise.map i (fun a b hab => hne a b hab) List.pairwise_lt_range
    have := nodup_length_le hnd
    simp at this; omega
  obtain ⟨K, ⟨hK, s, hsK⟩, hmin⟩ := exists_least hrep
  have hK2 : 2 ≤ K := by
    apply Classical.byContradiction
    intro hn
    have : K = 1 := by omega
    subst this
    rcases hsK with h | h
    · exact (hw' s).2.1 h.symm
    · exact (hw' s).2.2 h.symm
  obtain ⟨K, rfl⟩ : ∃ l, K = l + 2 := ⟨K - 2, by omega⟩
  have inj : ∀ (f : Nat → Fin m ⊕ Fin n), (∀ a l, f a = f (a + l) → i a = i (a + l) ∨
      j a = j (a + l)) → ∀ (o : Nat) (a b : Fin (K + 2)), f (o + a.val) = f (o + b.val) → a = b := by
    intro f hf o a b hab
    apply Classical.byContradiction
    intro hne
    have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · refine hmin (b.val - a.val) (by omega) ⟨by omega, o + a.val, hf _ _ ?_⟩
      rw [show o + a.val + (b.val - a.val) = o + b.val by omega]; exact hab
    · refine hmin (a.val - b.val) (by omega) ⟨by omega, o + b.val, hf _ _ ?_⟩
      rw [show o + b.val + (a.val - b.val) = o + a.val by omega]; exact hab.symm
  have injr := inj (fun t => .inl (i t)) (fun a l h => .inl (Sum.inl.inj h))
  have injc := inj (fun t => .inr (j t)) (fun a l h => .inr (Sum.inr.inj h))
  have hval : ∀ t : Fin (K + 2), (t + 1).val = if t.val + 1 = K + 2 then 0 else t.val + 1 := by
    intro t
    rw [Fin.val_add, Fin.val_one]
    split
    · next h => rw [h]; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rcases hsK with h | h
  · refine ⟨K, fun t => i (s + t.val), fun t => j (s + t.val), fun a b hab => injr s a b
      (congrArg _ hab), fun a b hab => injc s a b (congrArg _ hab), fun t => hE _ _ (hon' _),
      fun t => hE _ _ ?_⟩
    rw [hval]
    split
    · next h1 =>
      have := (hw' (s + t.val)).1
      rw [show s + t.val + 1 = s + (K + 2) by omega, ← h] at this
      exact this
    · exact (hw' (s + t.val)).1
  · refine ⟨K, fun t => i (s + 1 + t.val), fun t => j (s + 1 + t.val), fun a b hab =>
      injr (s + 1) a b (congrArg _ hab), fun a b hab => injc (s + 1) a b (congrArg _ hab),
      fun t => hE _ _ (hon' _), fun t => hE _ _ ?_⟩
    rw [hval]
    split
    · next h1 =>
      have := (hw' s).1
      rw [h] at this
      rw [show s + 1 + t.val = s + (K + 2) by omega]; exact this
    · exact (hw' (s + 1 + t.val)).1

/-- Vanishing weighted row and column sums leave no nonzero entry alone in its row or column, so a
nonzero array of this kind contains a cycle. -/
theorem hasCycle_of_zero_sums {E : Fin m → Fin n → Prop} {H : Mat m n} {u : Vec m} {v : Vec n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hE : ∀ i j, H i j ≠ 0 → E i j)
    (hr : ∀ i, dot (H i) v = 0) (hc : ∀ j, dot (tr H j) u = 0) (h0 : ∃ i j, H i j ≠ 0) :
    HasCycle E := by
  have key : ∀ {l : Nat} (x w : Vec l), (∀ a, 0 < w a) → dot x w = 0 → ∀ a, x a ≠ 0 →
      ∃ b, b ≠ a ∧ x b ≠ 0 := by
    intro l x w hw h a ha
    apply Classical.byContradiction
    intro hn
    have : dot x w = x a * w a := by
      rw [← fsum_single a fun b => x b * w b]
      refine fsum_congr fun b => ?_
      by_cases hb : b = a
      · simp [hb]
      · have : x b = 0 := Classical.byContradiction fun h => hn ⟨b, hb, h⟩
        simp [hb, this]
    rw [h] at this
    rcases Rat.mul_eq_zero.1 this.symm with h | h
    · exact ha h
    · have := hw a; grind
  exact hasCycle_of_no_leaf hE (fun i j h => key (H i) v hv (hr i) j h)
    (fun i j h => key (tr H j) u hu (hc j) i h) h0

theorem sum_shift (f : Fin (k + 2) → Rat) : ∑ t, f (t + 1) = ∑ t, f t := by
  have hv : ∀ t : Fin (k + 2), (t + 1).val = if t.val + 1 = k + 2 then 0 else t.val + 1 := by
    intro t
    rw [Fin.val_add, Fin.val_one]
    split
    · next h => rw [h]; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rw [← sum_map (List.finRange (k + 2)) (fun t => t + 1) f]
  refine sum_perm (finRange_map_perm (fun a b hab => ?_) fun b => ?_) f
  · have h1 := congrArg Fin.val hab
    simp only [hv] at h1
    apply Fin.ext
    split at h1 <;> split at h1 <;> omega
  · by_cases hb : b.val = 0
    · exact ⟨⟨k + 1, by omega⟩, Fin.ext (by rw [hv]; simp [hb])⟩
    · refine ⟨⟨b.val - 1, by omega⟩, Fin.ext ?_⟩
      rw [hv]; simp only; split <;> omega

/-- The alternating `±1` array of a cycle. -/
def altArray (r : Fin (k + 2) → Fin m) (c : Fin (k + 2) → Fin n) : Mat m n := fun i j =>
  ∑ t, ((if i = r t then 1 else 0) - (if i = r (t + 1) then 1 else 0)) * (if j = c t then 1 else 0)

theorem altArray_row (r : Fin (k + 2) → Fin m) (c : Fin (k + 2) → Fin n) (i : Fin m) :
    ∑ j, altArray r c i j = 0 := by
  simp only [altArray]
  rw [sum_comm]
  have e : ∀ t : Fin (k + 2), ∑ j, (((if i = r t then 1 else 0) - (if i = r (t + 1) then 1 else 0)) *
      (if j = c t then 1 else 0) : Rat) =
      (if i = r t then 1 else 0) - (if i = r (t + 1) then 1 else 0) := fun t => by
    rw [sum_mul_left, fsum_single (c t) fun _ => 1]; grind
  rw [fsum_congr e, sum_sub, sum_shift fun t => if i = r t then 1 else 0]; grind

theorem altArray_col (r : Fin (k + 2) → Fin m) (c : Fin (k + 2) → Fin n) (j : Fin n) :
    ∑ i, altArray r c i j = 0 := by
  simp only [altArray]
  rw [sum_comm]
  refine Eq.trans (fsum_congr fun t => ?_) (sum_zero (List.finRange (k + 2)))
  rw [sum_mul_right, sum_sub, fsum_single (r t) fun _ => 1, fsum_single (r (t + 1)) fun _ => 1]
  grind

theorem altArray_support {E : Fin m → Fin n → Prop} {r : Fin (k + 2) → Fin m}
    {c : Fin (k + 2) → Fin n} (h : AltCycle E k r c) {i : Fin m} {j : Fin n}
    (hij : altArray r c i j ≠ 0) : E i j := by
  apply Classical.byContradiction
  intro hn
  apply hij
  refine Eq.trans (fsum_congr fun t => ?_) (sum_zero (List.finRange (k + 2)))
  by_cases hj : j = c t
  · subst hj
    have h1 : i ≠ r t := fun h1 => hn (h1 ▸ h.on t)
    have h2 : i ≠ r (t + 1) := fun h2 => hn (h2 ▸ h.off t)
    simp [h1, h2]; grind
  · simp [hj]

theorem altArray_corner {E : Fin m → Fin n → Prop} {r : Fin (k + 2) → Fin m}
    {c : Fin (k + 2) → Fin n} (h : AltCycle E k r c) : altArray r c (r 0) (c 0) = 1 := by
  have h1 : r 0 ≠ r (0 + 1) := fun h1 => by
    have := congrArg Fin.val (h.rinj _ _ h1)
    rw [Fin.val_add, Fin.val_one] at this
    simp only [Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have e : altArray r c (r 0) (c 0) = ∑ t : Fin (k + 2), if t = 0 then 1 else 0 :=
    fsum_congr fun t => by
      by_cases ht : t = 0
      · subst ht; simp only [h1, ite_true, ite_false]; grind
      · have : c 0 ≠ c t := fun h2 => ht (h.cinj _ _ h2).symm
        simp [ht, this]
  rw [e, fsum_single 0 fun _ => 1]

/-! ### Room for signed entries -/

theorem bound_family {l : Nat} {α : Type _} (g : Fin l → α → Rat) (e : α → Rat)
    (h : ∀ i, ∃ C : Rat, 0 ≤ C ∧ ∀ x, g i x * g i x ≤ C * e x) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ x, ∑ i, g i x * g i x ≤ C * e x := by
  refine ⟨∑ i, Classical.choose (h i), fsum_nonneg fun i => (Classical.choose_spec (h i)).1,
    fun x => ?_⟩
  rw [← sum_mul_right]
  exact fsum_le fun i => (Classical.choose_spec (h i)).2 x

/-- Loss of length under the certificate of a routing. -/
def loss (u : Vec m) (v : Vec n) (Z : Mat m n) (x : Vec n) : Rat :=
  nsq x - nsq (mv (routeCert u v Z) x)

theorem loss_nonneg {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : Routing Ω (sqv u) (sqv v) Z) (x : Vec n) :
    0 ≤ loss u v Z x := by
  have := (routeCert_bound hu hv hZ).2 x; unfold loss; grind

/-- Weighted deviations of the scaled values from a reference vertex, on the columns of its class. -/
noncomputable def devCol (Ω : Mask m n) (u : Vec m) (v : Vec n) (Z : Mat m n) (q : Fin m ⊕ Fin n)
    (x : Vec n) : Vec n :=
  res (colSel (Same Ω Z q)) fun j => v j * (scaled u v (routeCert u v Z) x (.inr j) -
    scaled u v (routeCert u v Z) x q)

/-- The same on the rows of its class. -/
noncomputable def devRow (Ω : Mask m n) (u : Vec m) (v : Vec n) (Z : Mat m n) (q : Fin m ⊕ Fin n)
    (x : Vec n) : Vec m :=
  res (rowSel (Same Ω Z q)) fun i => u i * (scaled u v (routeCert u v Z) x (.inl i) -
    scaled u v (routeCert u v Z) x q)

theorem scaled_dev_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : FullRouting Ω (sqv u) (sqv v) Z)
    {p q : Fin m ⊕ Fin n} (h : Same Ω Z q p) (w : Rat) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ x : Vec n,
      (w * (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q)) *
        (w * (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q)) ≤
      C * loss u v Z x := by
  obtain ⟨C, h1, h2⟩ := linked_bound hu hv hZ.toRouting (hZ.linked h.2 h.1)
  refine ⟨w * w * C, Rat.mul_nonneg (sq_nonneg' w) h1, fun x => ?_⟩
  have h3 := Rat.mul_nonneg (sq_nonneg' w) (b := C * loss u v Z x -
    (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q) *
      (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q))
    (by have := h2 x; unfold loss; grind)
  grind

theorem devCol_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : FullRouting Ω (sqv u) (sqv v) Z)
    (q : Fin m ⊕ Fin n) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ x, nsq (devCol Ω u v Z q x) ≤ C * loss u v Z x := by
  refine bound_family (fun j x => devCol Ω u v Z q x j) _
    fun j => ?_
  by_cases h : Same Ω Z q (.inr j)
  · obtain ⟨C, h1, h2⟩ := scaled_dev_bound hu hv hZ h (v j)
    refine ⟨C, h1, fun x => ?_⟩
    simp only [devCol, res_apply, colSel_iff.2 h, ite_true]; exact h2 x
  · refine ⟨0, Rat.le_refl, fun x => ?_⟩
    simp only [devCol, res_apply, colSel_iff, h, ite_false]; grind

theorem devRow_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : FullRouting Ω (sqv u) (sqv v) Z)
    (q : Fin m ⊕ Fin n) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ x, nsq (devRow Ω u v Z q x) ≤ C * loss u v Z x := by
  refine bound_family (fun j x => devRow Ω u v Z q x j) _
    fun j => ?_
  by_cases h : Same Ω Z q (.inl j)
  · obtain ⟨C, h1, h2⟩ := scaled_dev_bound hu hv hZ h (u j)
    refine ⟨C, h1, fun x => ?_⟩
    simp only [devRow, res_apply, rowSel_iff.2 h, ite_true]; exact h2 x
  · refine ⟨0, Rat.le_refl, fun x => ?_⟩
    simp only [devRow, res_apply, rowSel_iff, h, ite_false]; grind

theorem mv_bound (H : Mat m n) (x : Vec n) : nsq (mv H x) ≤ fsq H * nsq x := by
  unfold fsq ip; rw [← sum_mul_right]
  exact fsum_le fun i => cauchy (H i) x

/-- A small multiple of a zero-sum array between two classes can be added to the certificate of a
full routing, and the sum is still a contraction. -/
theorem add_crossing {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : FullRouting Ω (sqv u) (sqv v) Z)
    {p q : Fin m ⊕ Fin n} {H : Mat m n}
    (hH : ∀ i j, H i j ≠ 0 → Ω i j = true ∧ Same Ω Z p (.inl i) ∧ Same Ω Z q (.inr j))
    (hr : mv H v = vzero) (hc : mv (tr H) u = vzero) :
    ∃ e : Rat, 0 < e ∧ IsCert Ω u v (routeCert u v Z + e * H) ∧
      BoundSq (routeCert u v Z + e * H) 1 := by
  obtain ⟨C, hC, h1⟩ := devCol_bound hu hv hZ q
  obtain ⟨D, hD, h2⟩ := devRow_bound hu hv hZ p
  have hY := routeCert_isCert hu hv hZ.toRouting
  -- the added part only sees deviations inside the column class
  have e1 : ∀ x, mv H x = mv H (devCol Ω u v Z q x) := fun x => by
    funext i
    have h3 := congrFun hr i
    simp only [mv, vzero_apply] at h3 ⊢
    have : dot (H i) (devCol Ω u v Z q x) =
        dot (H i) x - scaled u v (routeCert u v Z) x q * dot (H i) v := by
      simp only [dot, ← sum_mul_left]
      rw [← sum_sub]
      refine fsum_congr fun j => ?_
      by_cases hj : H i j = 0
      · rw [hj]; grind
      · simp only [devCol, res_apply, colSel_iff.2 (hH i j hj).2.2, ite_true, scaled]
        have := hv j; grind
    rw [this, h3]; grind
  have e2 : ∀ x, dot (mv (routeCert u v Z) x) (mv H x) = dot (devRow Ω u v Z p x) (mv H x) :=
    fun x => by
    have h3 : dot u (mv H x) = 0 := by rw [adjoint, hc, dot_vzero_left]
    have : dot (devRow Ω u v Z p x) (mv H x) = dot (mv (routeCert u v Z) x) (mv H x) -
        scaled u v (routeCert u v Z) x p * dot u (mv H x) := by
      generalize hw : mv (routeCert u v Z) x = w
      simp only [dot, ← sum_mul_left]
      rw [← sum_sub]
      refine fsum_congr fun i => ?_
      by_cases hi : Same Ω Z p (.inl i)
      · simp only [devRow, res_apply, rowSel_iff.2 hi, ite_true]
        rw [show scaled u v (routeCert u v Z) x (.inl i) = w i / u i by rw [← hw]; rfl]
        have := hu i; grind
      · have : mv H x i = 0 := by
          refine Eq.trans (fsum_congr fun j => ?_) (sum_zero (List.finRange n))
          have : H i j = 0 := Classical.byContradiction fun h => hi (hH i j h).2.1
          rw [this]; grind
        rw [this]; grind
    rw [this, h3]; grind
  have h3 : ∀ x, nsq (mv H x) ≤ fsq H * C * loss u v Z x := fun x => by
    have h4 := mv_bound H (devCol Ω u v Z q x)
    rw [← e1] at h4
    have h5 := Rat.mul_nonneg (fsq_nonneg H) (b := C * loss u v Z x - nsq (devCol Ω u v Z q x))
      (by have := h1 x; grind)
    grind
  have hK := Rat.mul_nonneg (fsq_nonneg H) hC
  generalize fsq H * C = K at h3 hK
  have hS : 0 < 1 + D + 2 * K := by grind
  refine ⟨1 / (1 + D + 2 * K), div_pos' (by decide) hS, ⟨fun i j hij => ?_, ?_, ?_⟩,
    by decide, fun x => ?_⟩
  · have h4 : H i j = 0 := Classical.byContradiction fun h => by
      have := (hH i j h).1; rw [hij] at this; exact Bool.noConfusion this
    simp only [madd_apply, add_apply, msmul_apply, smul_apply, hY.supp i j hij, h4]; grind
  · rw [add_mv, smul_mv, hY.row, hr]; funext i; simp only [add_apply, smul_apply, vzero_apply]; grind
  · rw [tr_add, tr_smul, add_mv, smul_mv, hY.col, hc]
    funext i; simp only [add_apply, smul_apply, vzero_apply]; grind
  · generalize he : 1 / (1 + D + 2 * K) = e
    have he0 : 0 < e := by subst he; exact div_pos' (by decide) hS
    have he1 : e * (1 + D + 2 * K) = 1 := by subst he; grind
    have he2 : e ≤ 1 := by
      have := Rat.mul_nonneg (Rat.le_of_lt he0) (b := D + 2 * K) (by grind); grind
    rw [add_mv, smul_mv, nsq_add, nsq_smul, dot_smul_right, e2]
    have h4 := two_dot_le (devRow Ω u v Z p x) (mv H x) (t := 1) (by decide)
    have h5 := h2 x
    have h6 := h3 x
    have hl := loss_nonneg hu hv hZ.toRouting x
    have h7 : nsq x = loss u v Z x + nsq (mv (routeCert u v Z) x) := by unfold loss; grind
    rw [h7]
    generalize loss u v Z x = l at *
    generalize nsq (mv H x) = t at *
    generalize nsq (devRow Ω u v Z p x) = s at *
    generalize dot (devRow Ω u v Z p x) (mv H x) = d at *
    have h8 : 2 * d ≤ D * l + K * l := by grind
    have h9 := Rat.mul_nonneg (Rat.le_of_lt he0) (b := D * l + K * l - 2 * d) (by grind)
    have h10 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt he0) (Rat.le_of_lt he0))
      (b := K * l - t) (by grind)
    have h11 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt he0) (b := 1 - e) (by grind))
      (Rat.mul_nonneg hK hl)
    have h12 : e * (1 + D + 2 * K) * l = l := by rw [he1]; grind
    have h13 := Rat.mul_nonneg (Rat.le_of_lt he0) hl
    grind

/-! ### The criterion -/

/-- Observed cells with row in the class of `p` and column in the class of `q`. -/
def blockCells (Ω : Mask m n) (Z : Mat m n) (p q : Fin m ⊕ Fin n) (i : Fin m) (j : Fin n) : Prop :=
  Ω i j = true ∧ Same Ω Z p (.inl i) ∧ Same Ω Z q (.inr j)

open Classical in
/-- The block of `Y` with rows in the class of `p` and columns in the class of `q`. -/
noncomputable def classBlock (Ω : Mask m n) (Z Y : Mat m n) (p q : Fin m ⊕ Fin n) : Mat m n :=
  fun i j => if Same Ω Z p (.inl i) ∧ Same Ω Z q (.inr j) then Y i j else 0

/-- Between different classes both weighted sums of a contractive certificate vanish. -/
theorem classBlock_zero_sums {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z Y : Mat m n}
    (hZ : Routing Ω (sqv u) (sqv v) Z) (hY : IsCert Ω u v Y) (hb : BoundSq Y 1)
    {p q : Fin m ⊕ Fin n} (hpq : ¬ Same Ω Z p q) :
    mv (classBlock Ω Z Y p q) v = vzero ∧ mv (tr (classBlock Ω Z Y p q)) u = vzero := by
  constructor
  · funext i
    by_cases hi : Same Ω Z p (.inl i)
    · have h1 := congrFun (class_pinned hZ hY hb q).1 i
      have h2 : ¬ Same Ω Z q (.inl i) := fun h => hpq (hi.trans h.symm)
      have h3 : res (rowSel (Same Ω Z q)) u i = 0 := by
        simp only [res_apply, rowSel_iff, h2, ite_false]
      rw [h3] at h1
      refine Eq.trans (fsum_congr fun j => ?_) h1
      by_cases h : Same Ω Z q (.inr j)
      · simp only [classBlock, res_apply, hi, colSel_iff.2 h, h, and_self, ite_true]
      · simp only [classBlock, res_apply, colSel_iff, h, and_false, ite_false]; grind
    · refine Eq.trans (fsum_congr fun j => ?_) (sum_zero (List.finRange n))
      simp only [classBlock, hi, false_and, ite_false]; grind
  · funext j
    by_cases hj : Same Ω Z q (.inr j)
    · have h1 := congrFun (class_pinned hZ hY hb p).2 j
      have h2 : ¬ Same Ω Z p (.inr j) := fun h => hpq (h.trans hj.symm)
      have h3 : res (colSel (Same Ω Z p)) v j = 0 := by
        simp only [res_apply, colSel_iff, h2, ite_false]
      rw [h3] at h1
      refine Eq.trans (fsum_congr fun i => ?_) h1
      by_cases h : Same Ω Z p (.inl i)
      · simp only [classBlock, tr, res_apply, hj, rowSel_iff.2 h, h, and_self, ite_true]
      · simp only [classBlock, tr, res_apply, rowSel_iff, h, false_and, ite_false]; grind
    · refine Eq.trans (fsum_congr fun i => ?_) (sum_zero (List.finRange m))
      simp only [classBlock, tr, hj, and_false, ite_false]; grind

/-- **Cycle criterion.** Between two different classes, some contractive certificate has a nonzero
entry exactly when the observed cells of the block contain a cycle. -/
theorem crossing_iff_cycle {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Z : Mat m n} (hZ : FullRouting Ω (sqv u) (sqv v) Z) {p q : Fin m ⊕ Fin n}
    (hpq : ¬ Same Ω Z p q) :
    (∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1 ∧
      ∃ i j, Same Ω Z p (.inl i) ∧ Same Ω Z q (.inr j) ∧ Y i j ≠ 0) ↔
      HasCycle (blockCells Ω Z p q) := by
  constructor
  · rintro ⟨Y, hY, hW, i, j, hi, hj, h0⟩
    have hb := (cert_bound_iff hp.posN hp.lenu hp.lenv hY).1 hW
    obtain ⟨h1, h2⟩ := classBlock_zero_sums hZ.toRouting hY hb hpq
    refine hasCycle_of_zero_sums (H := classBlock Ω Z Y p q) hp.posu hp.posv (fun x y hxy => ?_)
      (fun i => congrFun h1 i) (fun j => congrFun h2 j) ⟨i, j, by
        simp only [classBlock, hi, hj, and_self, ite_true]; exact h0⟩
    simp only [classBlock] at hxy
    split at hxy
    · next h =>
      refine ⟨Classical.byContradiction fun ho => hxy (hY.supp x y (by simpa using ho)), h⟩
    · exact absurd rfl hxy
  · rintro ⟨k, r, c, hcyc⟩
    let H : Mat m n := fun i j => altArray r c i j / (u i * v j)
    have hH0 : ∀ i j, H i j ≠ 0 → altArray r c i j ≠ 0 := fun i j h h' => h (by
      simp only [H, h']; grind)
    have hr : mv H v = vzero := funext fun i => by
      have e : mv H v i = ∑ j, altArray r c i j * (u i)⁻¹ := fsum_congr fun j => by
        have := hp.posu i; have := hp.posv j; simp only [H]; grind
      rw [e, sum_mul_right, altArray_row]; simp
    have hc : mv (tr H) u = vzero := funext fun j => by
      have e : mv (tr H) u j = ∑ i, altArray r c i j * (v j)⁻¹ := fsum_congr fun i => by
        have := hp.posu i; have := hp.posv j; simp only [H, tr]; grind
      rw [e, sum_mul_right, altArray_col]; simp
    obtain ⟨e, he, hY, hb⟩ := add_crossing hp.posu hp.posv hZ (H := H) (p := p) (q := q)
      (fun i j h => altArray_support hcyc (hH0 i j h)) hr hc
    refine ⟨_, hY, (cert_bound_iff hp.posN hp.lenu hp.lenv hY).2 hb, r 0, c 0,
      (hcyc.on 0).2.1, (hcyc.on 0).2.2, ?_⟩
    have hz : Z (r 0) (c 0) = 0 := by
      apply Classical.byContradiction
      intro h
      have hzp : 0 < Z (r 0) (c 0) := by have := hZ.nonneg (r 0) (c 0); grind
      have ho := routing_obs hZ.toRouting hzp
      exact hpq ((hcyc.on 0).2.1.trans (Same.trans ⟨Reach.refl.fwd ho, Reach.refl.back hzp⟩
        (hcyc.on 0).2.2.symm))
    have h1 : 0 < u (r 0) * v (c 0) := Rat.mul_pos (hp.posu _) (hp.posv _)
    have h2 : H (r 0) (c 0) = 1 / (u (r 0) * v (c 0)) := by
      simp only [H]; rw [altArray_corner hcyc]
    have h3 := Rat.mul_pos he (div_pos' (a := 1) (by decide) h1)
    simp only [madd_apply, add_apply, msmul_apply, smul_apply, routeCert, hz, h2]
    grind

/-- **Cycle criterion for a tight cut.** A contractive certificate with a nonzero crossing entry
exists exactly when some pair of classes across the cut has a cycle of observed cells. -/
theorem tight_crossing_iff_cycle {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) {Z : Mat m n} (hZ : FullRouting Ω (sqv u) (sqv v) Z) {S : Sel m}
    (hS : Tight Ω (sqv u) (sqv v) S) :
    (∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1 ∧
      ∃ i j, S i = false ∧ nbhd Ω S j = true ∧ Y i j ≠ 0) ↔
      ∃ i j, S i = false ∧ nbhd Ω S j = true ∧
        HasCycle (blockCells Ω Z (.inl i) (.inr j)) := by
  -- the vertex set of the cut is closed under walking steps
  let P : Fin m ⊕ Fin n → Prop
    | .inl i => S i = true
    | .inr j => nbhd Ω S j = true
  have back : ∀ i j, nbhd Ω S j = true → 0 < Z i j → S i = true := by
    intro i j hj hz
    apply Classical.byContradiction
    intro hi
    have e1 : massOn (sqv u) S = ∑ j, ∑ i, (if S i = true then Z i j else 0) := by
      rw [sum_comm]
      refine fsum_congr fun i => ?_
      simp only [res_apply]; split
      · rw [hZ.row]
      · rw [sum_zero]
    have e2 : massOn (sqv v) (nbhd Ω S) = ∑ j, ∑ i, (if nbhd Ω S j = true then Z i j else 0) :=
      fsum_congr fun j => by
        simp only [res_apply]; split
        · rw [hZ.col]
        · rw [sum_zero]
    have le : ∀ y x, (if S x = true then Z x y else 0) ≤
        if nbhd Ω S y = true then Z x y else 0 := by
      intro y x
      have := hZ.nonneg x y
      by_cases hx : S x = true
      · by_cases ho : Ω x y = true
        · simp [hx, closed_nbhd Ω S x y hx ho]
        · rw [hZ.supp x y (by simpa using ho)]; simp
      · simp only [hx]; split <;> grind
    have : massOn (sqv u) S < massOn (sqv v) (nbhd Ω S) := by
      rw [e1, e2]
      exact fsum_lt (fun y => fsum_le (le y)) ⟨j, fsum_lt (le j) ⟨i, by simp [hi, hj, hz]⟩⟩
    have := hS; unfold Tight at this; grind
  have stay : ∀ {a b}, Reach Ω Z a b → P a → P b := by
    intro a b h ha
    induction h with
    | refl => exact ha
    | fwd _ ho ih => exact closed_nbhd Ω S _ _ ih ho
    | back _ hz ih => exact back _ _ ih hz
  have ne : ∀ i j, S i = false → nbhd Ω S j = true → ¬ Same Ω Z (.inl i) (.inr j) := by
    intro i j hi hj h
    have h1 : S i = true := stay h.2 hj
    rw [hi] at h1; exact Bool.noConfusion h1
  constructor
  · rintro ⟨Y, hY, hW, i, j, hi, hj, h0⟩
    exact ⟨i, j, hi, hj, (crossing_iff_cycle hp hZ (ne i j hi hj)).1
      ⟨Y, hY, hW, i, j, ⟨.refl, .refl⟩, ⟨.refl, .refl⟩, h0⟩⟩
  · rintro ⟨i, j, hi, hj, hcyc⟩
    obtain ⟨Y, hY, hW, x, y, hx, hy, h0⟩ := (crossing_iff_cycle hp hZ (ne i j hi hj)).2 hcyc
    refine ⟨Y, hY, hW, x, y, ?_, stay hy.1 hj, h0⟩
    apply Classical.byContradiction
    intro hSx
    have h1 : S i = true := stay hx.2 (by simpa using hSx)
    rw [hi] at h1; exact Bool.noConfusion h1

/-! ### Strict certificates -/

/-- Weak Hall with a strict inequality on every nonempty proper set of rows. -/
def StrictHall (Ω : Mask m n) (a : Vec m) (b : Vec n) : Prop :=
  WeakHall Ω a b ∧ ∀ S : Sel m, (∃ i, S i = true) → (∃ i, S i = false) →
    massOn a S < massOn b (nbhd Ω S)

/-- If all vertices are in one class, the residual norm is strictly below one. -/
theorem strict_of_one_class {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Z : Mat m n} (hZ : FullRouting Ω (sqv u) (sqv v) Z) (hall : ∀ p q, Reach Ω Z p q) :
    ∃ s : Rat, s < 1 ∧ BoundSq (resid u v N (routeCert u v Z)) s := by
  have hY := routeCert_isCert hp.posu hp.posv hZ.toRouting
  obtain ⟨j₀, -⟩ : ∃ j, 0 < v j * v j :=
    exists_ne_of_fsum_pos (by have := hp.lenv; have := hp.posN; unfold nsq dot at *; grind)
  obtain ⟨C, hC, h1⟩ := devCol_bound hp.posu hp.posv hZ (.inr j₀)
  refine ⟨C / (C + 1), by rw [div_lt_iff' (by grind)]; grind,
    resid_bound_of_perp hp.posN hp.lenv hY (div_nonneg' hC (by grind)) fun x hx => ?_⟩
  have h2 := h1 x
  have e : devCol Ω u v Z (.inr j₀) x =
      x - scaled u v (routeCert u v Z) x (.inr j₀) * v := by
    funext j
    have hj : Same Ω Z (.inr j₀) (.inr j) := ⟨hall _ _, hall _ _⟩
    simp only [devCol, res_apply, colSel_iff.2 hj, ite_true, sub_apply,
      smul_apply]
    rw [show scaled u v (routeCert u v Z) x (.inr j) = x j / v j from rfl]
    have := hp.posv j; grind
  rw [e, nsq_sub, nsq_smul, dot_smul_right, dot_comm x v, hx, hp.lenv] at h2
  have h3 := Rat.mul_nonneg (sq_nonneg' (scaled u v (routeCert u v Z) x (.inr j₀)))
    (Rat.le_of_lt hp.posN)
  have h4 : nsq x ≤ C * (nsq x - nsq (mv (routeCert u v Z) x)) := by unfold loss at h2; grind
  have h5 : C / (C + 1) * nsq x = C * nsq x / (C + 1) := by grind
  have h6 := nsq_nonneg (mv (routeCert u v Z) x)
  have h7 := (routeCert_bound hp.posu hp.posv hZ.toRouting).2 x
  rw [h5, le_div_iff' (by grind)]; grind

/-- **Strict Hall is equivalent to a strict certificate.** -/
theorem strictHall_iff_strict_cert {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) :
    StrictHall Ω (sqv u) (sqv v) ↔
      ∃ Y s, IsCert Ω u v Y ∧ s < 1 ∧ BoundSq (resid u v N Y) s := by
  constructor
  · rintro ⟨hH, hs⟩
    obtain ⟨Z₀, hZ₀⟩ := (hall_operator_equivalence hp).1.1 hH
    obtain ⟨Z, hZ⟩ := hZ₀.toFull
    obtain ⟨-, cc⟩ := routing_covers hp hZ.toRouting
    have hall : ∀ p q, Reach Ω Z p q := by
      intro p
      have A := stepClosed_balanced hZ.toRouting (P := Reach Ω Z p) (fun _ _ h ho => h.fwd ho)
        (fun _ _ h hz => h.back hz)
      have hle : massOn (sqv v) (nbhd Ω (rowSel (Reach Ω Z p))) ≤
          massOn (sqv v) (colSel (Reach Ω Z p)) :=
        massOn_mono (fun j => sq_nonneg' _) fun j hj => by
          obtain ⟨i, hi, ho⟩ := nbhd_iff.1 hj; exact A.1 i j hi ho
      have hsome : ∃ i, Reach Ω Z p (.inl i) := by
        match p with
        | .inl i => exact ⟨i, .refl⟩
        | .inr j => obtain ⟨i, _, hz⟩ := cc j; exact ⟨i, .back .refl hz⟩
      have hrow : ∀ i, Reach Ω Z p (.inl i) := by
        intro i
        apply Classical.byContradiction
        intro hi
        obtain ⟨i', hi'⟩ := hsome
        have := hs (rowSel (Reach Ω Z p)) ⟨i', rowSel_iff.2 hi'⟩
          ⟨i, by simpa using fun h => hi (rowSel_iff.1 h)⟩
        have := A.2; grind
      intro q
      match q with
      | .inl i => exact hrow i
      | .inr j => obtain ⟨i, ho, _⟩ := cc j; exact (hrow i).fwd ho
    obtain ⟨s, h1, h2⟩ := strict_of_one_class hp hZ hall
    exact ⟨_, s, routeCert_isCert hp.posu hp.posv hZ.toRouting, h1, h2⟩
  · rintro ⟨Y, s, hY, hs, hb⟩
    have hH := (hall_operator_equivalence hp).2.1.2 ⟨Y, hY, hb.mono (Rat.le_of_lt hs)⟩
    refine ⟨hH, fun S ⟨i, hi⟩ ⟨i', hi'⟩ => ?_⟩
    apply Classical.byContradiction
    intro hn
    have heq : massOn (sqv u) S = massOn (sqv v) (nbhd Ω S) := by have := hH S; grind
    have hw := odds_wall_poly hp.posN hp.lenu hp.lenv hY hb S
    have he : share N v (nbhd Ω S) = share N u S := by
      unfold share; rw [← massOn_sqv, ← massOn_sqv, heq]
    have hm : N * share N u S = massOn (sqv u) S := by
      rw [massOn_sqv, nsq_res_share hp.posN]
    have h0 : 0 < massOn (sqv u) S := by
      have := le_fsum (f := res S (sqv u)) (fun x => by
        simp only [res_apply, sqv]; split
        · exact sq_nonneg' _
        · exact Rat.le_refl) i
      simp only [res_apply, hi, ite_true] at this
      have h2 := sq_pos (Rat.ne_of_gt (hp.posu i))
      change u i * u i ≤ massOn (sqv u) S at this; grind
    have h1 : massOn (sqv u) S < N := by
      have hl := hp.lenu
      rw [← hl]
      refine fsum_lt (fun x => ?_) ⟨i', ?_⟩
      · simp only [res_apply, sqv]; split
        · exact Rat.le_refl
        · exact sq_nonneg' _
      · simp only [res_apply, hi']; exact sq_pos (Rat.ne_of_gt (hp.posu i'))
    rw [he] at hw
    generalize share N u S = a at *
    have hN := hp.posN
    have ha0 : 0 < a := by
      apply Classical.byContradiction; intro h
      have := Rat.mul_nonneg (Rat.le_of_lt hN) (b := -a) (by grind); grind
    have ha1 : 0 < 1 - a := by
      apply Classical.byContradiction; intro h
      have := Rat.mul_nonneg (Rat.le_of_lt hN) (b := a - 1) (by grind); grind
    have h3 := Rat.mul_pos ha0 ha1
    have h4 := Rat.mul_pos (a := 1 - s) (by grind) (Rat.mul_pos h3 h3)
    grind

/-! ### Size of the smallest signed crossing -/

/-- A nonzero crossing entry at a tight cut needs at least three rows and three columns. -/
theorem crossing_needs_three {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Y : Mat m n} (hY : IsCert Ω u v Y) (hW : BoundSq (resid u v N Y) 1) {S : Sel m}
    (hS : Tight Ω (sqv u) (sqv v) S) {i : Fin m} {j : Fin n} (hi : S i = false)
    (hj : nbhd Ω S j = true) (h0 : Y i j ≠ 0) : 3 ≤ m ∧ 3 ≤ n := by
  obtain ⟨h1, h2⟩ := crossing_zero_sums hp hY hW hS
  have key : ∀ {l : Nat} (x w : Vec l) (T : Sel l), (∀ a, 0 < w a) → dot x (res T w) = 0 →
      ∀ a, T a = true → x a ≠ 0 → ∃ b, b ≠ a ∧ T b = true := by
    intro l x w T hw h a hT ha
    apply Classical.byContradiction
    intro hn
    have : dot x (res T w) = x a * w a := by
      rw [← fsum_single a fun b => x b * w b]
      refine fsum_congr fun b => ?_
      by_cases hb : b = a
      · subst hb; simp [res_apply, hT]
      · have : ¬ T b = true := fun h => hn ⟨b, hb, h⟩
        simp [hb, this, res_apply]
    rw [h] at this
    rcases Rat.mul_eq_zero.1 this.symm with h | h
    · exact ha h
    · have := hw a; grind
  obtain ⟨j', hj1, hj2⟩ := key (Y i) v _ hp.posv (h1 i hi) j hj h0
  obtain ⟨i', hi1, hi2⟩ := key (tr Y j) u (compl S) hp.posu (h2 j hj) i (by simp [compl, hi]) h0
  obtain ⟨s, hs, -⟩ := nbhd_iff.1 hj
  -- some column lies outside the neighbourhood
  obtain ⟨t, ht⟩ : ∃ t, nbhd Ω S t = false := by
    apply Classical.byContradiction
    intro hn
    have hT : ∀ t, nbhd Ω S t = true := fun t => by
      apply Classical.byContradiction; intro h; exact hn ⟨t, by simpa using h⟩
    have e1 : massOn (sqv v) (nbhd Ω S) = N := by
      rw [← hp.lenv]; exact fsum_congr fun t => by simp [res_apply, hT t, sqv]
    have e2 : massOn (sqv u) S < N := by
      have hl := hp.lenu
      rw [← hl]
      refine fsum_lt (fun x => ?_) ⟨i, ?_⟩
      · simp only [res_apply, sqv]; split
        · exact Rat.le_refl
        · exact sq_nonneg' _
      · simp only [res_apply, hi]; exact sq_pos (Rat.ne_of_gt (hp.posu i))
    unfold Tight at hS; grind
  have three : ∀ {l : Nat} (a b c : Fin l), a ≠ b → a ≠ c → b ≠ c → 3 ≤ l := by
    intro l a b c h1 h2 h3
    have h1 := fun h => h1 (Fin.ext h)
    have h2 := fun h => h2 (Fin.ext h)
    have h3 := fun h => h3 (Fin.ext h)
    omega
  have hi2 : S i' = false := by simpa [compl] using hi2
  exact ⟨three i i' s (Ne.symm hi1) (fun h => by rw [h, hs] at hi; exact Bool.noConfusion hi)
      (fun h => by rw [h, hs] at hi2; exact Bool.noConfusion hi2),
    three j j' t (Ne.symm hj1) (fun h => by rw [h, ht] at hj; exact Bool.noConfusion hj)
      (fun h => by rw [h, ht] at hj2; exact Bool.noConfusion hj2)⟩

end

/-! ### Two explicit witnesses -/

theorem boundSq_of_gram {m n : Nat} {Y : Mat m n} (h : ∀ i j, mm (tr Y) Y i j = one i j) :
    BoundSq Y 1 := ⟨by decide, fun x => by
  have e : mm (tr Y) Y = one := funext fun i => funext (h i)
  have : nsq (mv Y x) = nsq x := by
    rw [nsq, adjoint, ← mm_mv, e, one_mv]; rfl
  rw [this]; grind⟩

/-- Row weights of the order three witness. -/
def wU : Vec 3 := vec [15 / 25, 12 / 25, 16 / 25]
/-- Column weights of the order three witness. -/
def wV : Vec 3 := vec [9 / 25, 12 / 25, 20 / 25]
/-- All cells except the corner `(0, 2)`. -/
def wMask : Mask 3 3 := fun i j => !(decide (i = 0) && decide (j = 2))
/-- An orthogonal certificate with four nonzero crossing entries. -/
def wY : Mat 3 3 := mat [[15 / 25, 20 / 25, 0], [16 / 25, -12 / 25, 15 / 25],
  [-12 / 25, 9 / 25, 20 / 25]]
/-- The cut that consists of the first row. -/
def wS : Sel 3 := fun i => decide (i = 0)

/-- **Weighted witness of order three.** The cut `{0}` is tight, the certificate is contractive, and
all four crossing entries are nonzero. -/
theorem weighted_crossing_three :
    Profile wU wV 1 ∧ IsCert wMask wU wV wY ∧ BoundSq (resid wU wV 1 wY) 1 ∧
      Tight wMask (sqv wU) (sqv wV) wS ∧
      ∀ i j, wS i = false → nbhd wMask wS j = true → wY i j ≠ 0 := by
  have hp : Profile wU wV 1 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel⟩
  have hY : IsCert wMask wU wV wY := ⟨by unfold Supported; decide +kernel,
    funext (by decide +kernel), funext (by decide +kernel)⟩
  exact ⟨hp, hY, (cert_bound_iff hp.posN hp.lenu hp.lenv hY).2
    (boundSq_of_gram (by decide +kernel)), by unfold Tight; decide +kernel, by decide +kernel⟩

/-- Equal weights on four vertices. -/
def hU : Vec 4 := fun _ => 1 / 2
/-- All cells except the upper right two by two block. -/
def hMask : Mask 4 4 := fun i j => !(decide (i.val < 2) && decide (2 ≤ j.val))
/-- Two averaging blocks and a signed crossing of size `e`. -/
def hY (e : Rat) : Mat 4 4 := mat [[1 / 2, 1 / 2, 0, 0], [1 / 2, 1 / 2, 0, 0], [e, -e, 1 / 2, 1 / 2],
  [-e, e, 1 / 2, 1 / 2]]
/-- The cut that consists of the first two rows. -/
def hS : Sel 4 := fun i => decide (i.val < 2)

theorem hY_entries (e : Rat) :
    hY e 0 0 = 1 / 2 ∧ hY e 0 1 = 1 / 2 ∧ hY e 0 2 = 0 ∧ hY e 0 3 = 0 ∧
    hY e 1 0 = 1 / 2 ∧ hY e 1 1 = 1 / 2 ∧ hY e 1 2 = 0 ∧ hY e 1 3 = 0 ∧
    hY e 2 0 = e ∧ hY e 2 1 = -e ∧ hY e 2 2 = 1 / 2 ∧ hY e 2 3 = 1 / 2 ∧
    hY e 3 0 = -e ∧ hY e 3 1 = e ∧ hY e 3 2 = 1 / 2 ∧ hY e 3 3 = 1 / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Equal weights, order four.** The signed crossing of size `e` gives a contractive certificate
exactly for `4 e² ≤ 1`. -/
theorem uniform_crossing_four (e : Rat) :
    Profile hU hU 1 ∧ Tight hMask (sqv hU) (sqv hU) hS ∧ IsCert hMask hU hU (hY e) ∧
      (BoundSq (resid hU hU 1 (hY e)) 1 ↔ 4 * (e * e) ≤ 1) := by
  have hp : Profile hU hU 1 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel⟩
  have hC : IsCert hMask hU hU (hY e) := by
    refine ⟨fun i j hij => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have key : ∀ i j : Fin 4, hMask i j = false →
          (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by decide
      rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · simp only [mv, dot, fsum_four, hU]
      match i with
      | 0 | 1 | 2 | 3 => simp only [hY_entries]; grind
    · simp only [mv, dot, fsum_four, hU, tr]
      match i with
      | 0 | 1 | 2 | 3 => simp only [hY_entries]; grind
  refine ⟨hp, by unfold Tight; decide +kernel, hC, ?_⟩
  rw [cert_bound_iff hp.posN hp.lenu hp.lenv hC]
  have key : ∀ x : Vec 4, nsq x - nsq (mv (hY e) x) =
      (1 - 4 * (e * e)) * ((x 0 - x 1) * (x 0 - x 1)) / 2 + (x 2 - x 3) * (x 2 - x 3) / 2 := by
    intro x; simp only [nsq, dot, mv, fsum_four, hY_entries]; grind
  constructor
  · intro h
    have h1 := h.2 (vec [1, -1, 0, 0])
    have h2 := key (vec [1, -1, 0, 0])
    have e0 : (vec [1, -1, 0, 0] : Vec 4) 0 = 1 := rfl
    have e1 : (vec [1, -1, 0, 0] : Vec 4) 1 = -1 := rfl
    have e2 : (vec [1, -1, 0, 0] : Vec 4) 2 = 0 := rfl
    have e3 : (vec [1, -1, 0, 0] : Vec 4) 3 = 0 := rfl
    rw [e0, e1, e2, e3] at h2; grind
  · intro h
    refine ⟨by decide, fun x => ?_⟩
    have h1 := key x
    have h2 := Rat.mul_nonneg (a := 1 - 4 * (e * e)) (by grind) (sq_nonneg' (x 0 - x 1))
    have h3 := sq_nonneg' (x 2 - x 3)
    grind

/-- The largest crossing `e = 1/2` is allowed and has four nonzero entries. -/
theorem uniform_crossing_half : BoundSq (resid hU hU 1 (hY (1 / 2))) 1 ∧
    ∀ i j, hS i = false → nbhd hMask hS j = true → hY (1 / 2) i j ≠ 0 :=
  ⟨(uniform_crossing_four (1 / 2)).2.2.2.2 (by decide +kernel), by decide +kernel⟩

/-- Size alone does not decide: with the same weights, the same cut and only one observed crossing
cell, every contractive certificate vanishes on the crossing. -/
theorem single_cell_no_crossing {Ω : Mask 4 4} (hΩ : ∀ i j : Fin 4, Ω i j =
      ((decide (i.val < 2) == decide (j.val < 2)) || (decide (i = 2) && decide (j = 0))))
    {Y : Mat 4 4} (hC : IsCert Ω hU hU Y) (hW : BoundSq (resid hU hU 1 Y) 1) : Y 2 0 = 0 := by
  have hp := (uniform_crossing_four 0).1
  have hΩ' : Ω = fun i j : Fin 4 =>
      ((decide (i.val < 2) == decide (j.val < 2)) || (decide (i = 2) && decide (j = 0))) :=
    funext fun i => funext (hΩ i)
  subst hΩ'
  have h1 := (crossing_zero_sums hp hC hW (S := hS) (by unfold Tight; decide +kernel)).1 2
    (by decide)
  have h2 := hC.supp 2 1 (by decide)
  simp only [dot, fsum_four, res_apply] at h1
  rw [show nbhd (fun i j : Fin 4 => ((decide (i.val < 2) == decide (j.val < 2)) ||
      (decide (i = 2) && decide (j = 0)))) hS = fun j => decide (j.val < 2) from
    funext (by decide)] at h1
  simp [h2, hU] at h1; grind

end HallGrassmannian
