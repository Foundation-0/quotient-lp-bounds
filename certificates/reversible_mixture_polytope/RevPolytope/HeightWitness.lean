import RevPolytope.OrientedBarrier

/-!
# Height-graded reversible witnesses

Every map without directed cycles of length three or more is a limit of strictly positive
reversible matrices. The affinity on the chosen arrow of `u` is `K ^ (H - h u)`, where `h u` is the
number of steps from `u` to its loop or mutual pair. All other affinities are one. The entrywise
error is at most `N / K`.
-/

namespace RevPolytope

variable {N : Nat}

/-- `h` decreases along every arrow, except on loops and mutual pairs, where it is constant. -/
def Height (f : Fin N → Fin N) (h : Fin N → Nat) : Prop :=
  ∀ v, f v = v ∨ (f (f v) = v ∧ h (f v) = h v) ∨ h (f v) < h v

theorem iter_succ {α : Type _} (f : α → α) (k : Nat) (v : α) : iter f (k + 1) v = f (iter f k v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (f v)

theorem iter_add {α : Type _} (f : α → α) (j k : Nat) (v : α) :
    iter f (j + k) v = iter f j (iter f k v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (f v)

/-- A weak certificate already excludes long cycles. -/
theorem forestal_of_cert {f : Fin N → Fin N} {h : Fin N → Nat}
    (hh : ∀ v, f (f v) = v ∨ h (f v) < h v) : Forestal f := by
  have key : ∀ j v, f (f (iter f j v)) = iter f j v ∨ h (iter f j v) + j ≤ h v := by
    intro j
    induction j with
    | zero => intro v; exact Or.inr (Nat.le_refl _)
    | succ j ih =>
      intro v
      rw [iter_succ]
      rcases ih v with h1 | h1
      · exact Or.inl (by rw [h1])
      · rcases hh (iter f j v) with h2 | h2
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by omega)
  intro v k hk hv
  rcases key k v with h1 | h1
  · rwa [hv] at h1
  · rw [hv] at h1; omega

theorem exists_least {p : Nat → Prop} (h : ∃ k, p k) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨k, hk⟩ := h
  have : ∀ m, ∀ j, j < m → ¬ p j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj hp
      refine hn ⟨j, hp, fun i hi => ?_⟩
      apply Classical.byContradiction
      intro hlt
      exact ih i (by omega) hi
  exact this (k + 1) k (by omega) hk

/-- Every orbit reaches a loop or a mutual pair. -/
theorem exists_periodic {f : Fin N → Fin N} (hf : Forestal f) (v : Fin N) :
    ∃ k, f (f (iter f k v)) = iter f k v := by
  apply Classical.byContradiction
  intro hn
  have hnd : ((List.range (N + 1)).map fun k => iter f k v).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a < b) (fun a b hab he => ?_)
      List.pairwise_lt_range
    refine hn ⟨a, hf _ (b - a) (by omega) ?_⟩
    rw [← iter_add, show b - a + a = b by omega]; exact he.symm
  have := nodup_length_le hnd
  simp only [List.length_map, List.length_range] at this
  omega

/-- Forestal maps have heights. -/
theorem exists_height {f : Fin N → Fin N} (hf : Forestal f) : ∃ h, Height f h := by
  have hl : ∀ v, ∃ k, f (f (iter f k v)) = iter f k v ∧
      ∀ j, f (f (iter f j v)) = iter f j v → k ≤ j := fun v => exists_least (exists_periodic hf v)
  obtain ⟨h, hh⟩ := Classical.axiomOfChoice hl
  refine ⟨h, fun v => ?_⟩
  have h1 := hh v
  have h2 := hh (f v)
  generalize h v = a at *
  generalize h (f v) = b at *
  cases a with
  | zero =>
    have e : f (f v) = v := h1.1
    have : b ≤ 0 := h2.2 0 (show f (f (f v)) = f v by rw [e])
    exact Or.inr (Or.inl ⟨e, by omega⟩)
  | succ a =>
    have : b ≤ a := h2.2 a h1.1
    exact Or.inr (Or.inr (by omega))

theorem forestal_iff_height {f : Fin N → Fin N} : Forestal f ↔ ∃ h, Height f h :=
  ⟨exists_height, fun ⟨h, hh⟩ => forestal_of_cert (h := h) fun v => by
    rcases hh v with h1 | h1 | h1
    · exact Or.inl (by rw [h1, h1])
    · exact Or.inl h1.1
    · exact Or.inr h1⟩

theorem nat_bound : ∀ {n : Nat} (h : Fin n → Nat), ∃ H, ∀ v, h v ≤ H
  | 0, _ => ⟨0, fun v => v.elim0⟩
  | n + 1, h => by
    obtain ⟨H, hH⟩ := nat_bound fun i : Fin n => h i.succ
    refine ⟨max H (h 0), fun v => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) v
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (hH i) (Nat.le_max_left _ _)

theorem pow_pos' {K : Rat} (hK : 0 < K) (n : Nat) : 0 < K ^ n := by
  induction n with
  | zero => simp; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hK

theorem one_pow' (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, ih]; exact Rat.mul_one 1

theorem mul_pow' (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem pow_mul' (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  have add : ∀ i j : Nat, a ^ (i + j) = a ^ i * a ^ j := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]; grind
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, add, ih, Rat.pow_succ]

theorem inv_pow' {a : Rat} (ha : a ≠ 0) (n : Nat) : a⁻¹ ^ n = (a ^ n)⁻¹ := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem pow_mono {K : Rat} (hK : 1 ≤ K) {m n : Nat} (h : m ≤ n) : K ^ m ≤ K ^ n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Rat.le_refl
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact Rat.le_refl
    · have h1 := ih (by omega)
      have h2 := pow_pos' (K := K) (by grind) n
      have h3 := Rat.mul_nonneg (a := K ^ n) (b := K - 1) (by grind) (by grind)
      rw [Rat.pow_succ]; grind

/-- The height-graded affinities. -/
def heightS (f : Fin N → Fin N) (h : Fin N → Nat) (H : Nat) (K : Rat) : Mat N := fun i j =>
  if f i = j ∨ f j = i then K ^ (H - max (h i) (h j)) else 1

/-- A symmetric table divided by its row sums. -/
def normalize (S : Mat N) : Mat N := fun i j => S i j / ∑ k, S i k

theorem presents_normalize {S : Mat N} (hs : ∀ i j, S i j = S j i) (hS : ∀ i j, 0 < S i j) :
    Presents S (normalize S) where
  symm := hs
  nonneg i j := Rat.le_of_lt (hS i j)
  deg i := Std.lt_of_lt_of_le (hS i i) (le_fsum (fun j => Rat.le_of_lt (hS i j)) i)
  eq _ _ := rfl

/-- **Height-graded reversible witnesses.** For every forestal map `f`, every `K ≥ 1` admits a
strictly positive symmetric table whose row-normalization is within `N / K` of `f`, entry by
entry. -/
theorem height_witness {f : Fin N → Fin N} (hf : Forestal f) {K : Rat} (hK : 1 ≤ K) :
    ∃ S P : Mat N, Presents S P ∧ (∀ i j, 0 < S i j) ∧
      ∀ i j, det f i j - P i j ≤ N / K ∧ P i j - det f i j ≤ N / K := by
  obtain ⟨h, hh⟩ := exists_height hf
  obtain ⟨H, hH⟩ := nat_bound h
  have hK0 : 0 < K := by grind
  have hpos : ∀ i j, 0 < heightS f h (H + 1) K i j := fun i j => by
    unfold heightS; split
    · exact pow_pos' hK0 _
    · decide
  have hsym : ∀ i j, heightS f h (H + 1) K i j = heightS f h (H + 1) K j i := fun i j => by
    simp only [heightS, Nat.max_comm (h i) (h j), Or.comm (a := f i = j)]
  have hP := presents_normalize hsym hpos
  refine ⟨_, _, hP, hpos, fun i j => ?_⟩
  -- the chosen arrow beats every rival by a factor `K`
  have hdom : ∀ j, j ≠ f i → K * heightS f h (H + 1) K i j ≤ heightS f h (H + 1) K i (f i) := by
    intro j hj
    have hle : h (f i) ≤ h i := by
      rcases hh i with h1 | h1 | h1
      · rw [h1]; exact Nat.le_refl _
      · omega
      · omega
    have hi := hH i
    have e1 : heightS f h (H + 1) K i (f i) = K ^ (H + 1 - h i) := by
      unfold heightS; rw [ite_eq_left (Or.inl rfl), Nat.max_eq_left hle]
    have e2 : heightS f h (H + 1) K i j ≤ K ^ (H - h i) := by
      unfold heightS
      split
      · next hc =>
        rcases hc with hc | hc
        · exact absurd hc.symm hj
        · refine pow_mono hK ?_
          have := hH j
          rcases hh j with h1 | h1 | h1
          · exact absurd (by rw [← hc, h1, h1]) hj
          · rw [hc] at h1; exact absurd h1.1.symm hj
          · rw [hc] at h1; omega
      · simpa using pow_mono hK (Nat.zero_le (H - h i))
    rw [e1, show H + 1 - h i = H - h i + 1 by omega, Rat.pow_succ]
    have := Rat.mul_nonneg (a := K) (b := K ^ (H - h i) - heightS f h (H + 1) K i j)
      (by grind) (by grind)
    grind
  have hd := hP.deg i
  have hst := hP.stoch
  have hrival : ∀ j, j ≠ f i → normalize (heightS f h (H + 1) K) i j ≤ 1 / K := by
    intro j hj
    have h1 := hdom j hj
    have h2 := le_fsum (fun k => Rat.le_of_lt (hpos i k)) (f i)
    unfold normalize
    rw [div_le_iff' hd]
    have e : 1 / K * (∑ k, heightS f h (H + 1) K i k) = (∑ k, heightS f h (H + 1) K i k) / K := by
      grind
    rw [e, le_div_iff' hK0]
    grind
  have hK' : 0 < 1 / K := div_pos' (by decide) hK0
  have hN : (1 : Rat) ≤ N := by
    have := i.pos
    exact_mod_cast this
  have hNK : 1 / K ≤ N / K := by
    have := Rat.mul_nonneg (a := (N : Rat) - 1) (b := 1 / K) (by grind) (by grind)
    grind
  by_cases hj : j = f i
  · subst hj
    have h1 : normalize (heightS f h (H + 1) K) i (f i) ≤ 1 := by
      rw [← hst.row i]; exact le_fsum (hst.nonneg i) (f i)
    have h2 : 1 - normalize (heightS f h (H + 1) K) i (f i) ≤ N / K := by
      have : ∑ j, normalize (heightS f h (H + 1) K) i j ≤ ∑ j,
          ((if j = f i then normalize (heightS f h (H + 1) K) i j else 0) + 1 / K) := by
        refine fsum_le fun j => ?_
        by_cases hj : j = f i
        · simp only [hj, ite_true]; grind
        · have := hrival j hj; simp only [hj, ite_false]; grind
      rw [hst.row i, sum_add, fsum_single, fsum_const] at this
      grind
    simp only [det, ite_true]
    exact ⟨h2, by grind⟩
  · have h1 := hrival j hj
    have h2 := hst.nonneg i j
    simp only [det, Ne.symm hj, ite_false]
    exact ⟨by grind, by grind⟩

/-- Strictly positive reversible matrices. -/
def PosReversible (P : Mat N) : Prop := ∃ S, Presents S P ∧ ∀ i j, 0 < S i j

theorem PosReversible.reversible {P : Mat N} (h : PosReversible P) : Reversible P :=
  let ⟨S, hS, _⟩ := h; ⟨S, hS⟩

theorem det_mem_closure {f : Fin N → Fin N} (hf : Forestal f) : Cl PosReversible (det f) := by
  intro ε hε
  have hN : (0 : Rat) ≤ N := by exact_mod_cast Nat.zero_le N
  have hK : (1 : Rat) ≤ N / ε + 1 := by have := div_nonneg' hN (Rat.le_of_lt hε); grind
  obtain ⟨S, P, hP, hpos, hd⟩ := height_witness hf hK
  have hb : (N : Rat) / (N / ε + 1) ≤ ε := by
    rw [div_le_iff' (by grind)]
    have : ε * (N / ε + 1) = N + ε := by grind
    grind
  exact ⟨P, ⟨S, hP, hpos⟩, fun i j =>
    ⟨Rat.le_trans (hd i j).1 hb, Rat.le_trans (hd i j).2 hb⟩⟩

/-- Averages of limits are limits of averages. -/
theorem conv_closure {A : Mat N → Prop} {P : Mat N} (h : Conv (Cl A) P) : Cl (Conv A) P := by
  obtain ⟨l, hl, h1, hP⟩ := h
  intro ε hε
  have hc : ∀ x, ∃ Q : Mat N, x ∈ l → A Q ∧ ∀ i j, x.2 i j - Q i j ≤ ε ∧ Q i j - x.2 i j ≤ ε := by
    intro x
    by_cases hx : x ∈ l
    · obtain ⟨Q, hQ⟩ := (hl x hx).2 ε hε; exact ⟨Q, fun _ => hQ⟩
    · exact ⟨x.2, fun h => absurd h hx⟩
  let q := fun x => Classical.choose (hc x)
  have hq : ∀ x, x ∈ l → A (q x) ∧ ∀ i j, x.2 i j - q x i j ≤ ε ∧ q x i j - x.2 i j ≤ ε :=
    fun x => Classical.choose_spec (hc x)
  refine ⟨fun i j => sum l fun x => x.1 * q x i j, ⟨l.map fun x => (x.1, q x), ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨(hl x hx).1, (hq x hx).1⟩
  · rw [sum_map]; exact h1
  · intro i j; rw [sum_map]
  · intro i j
    have e : ε = sum l fun x => x.1 * ε := by rw [sum_mul_right, h1]; grind
    rw [hP]
    constructor
    · rw [← sum_sub]
      refine Rat.le_trans (sum_le fun x hx => ?_) (Std.le_of_eq e.symm)
      have := Rat.mul_nonneg (hl x hx).1 (b := ε - (x.2 i j - q x i j))
        (by have := ((hq x hx).2 i j).1; grind)
      grind
    · rw [← sum_sub]
      refine Rat.le_trans (sum_le fun x hx => ?_) (Std.le_of_eq e.symm)
      have := Rat.mul_nonneg (hl x hx).1 (b := ε - (q x i j - x.2 i j))
        (by have := ((hq x hx).2 i j).2; grind)
      grind

/-- **Lower containment**: `F_N ⊆ cl(conv(R_N^{>0}))`. -/
theorem FN_subset_closure {P : Mat N} (h : FN P) : Cl (Conv PosReversible) P :=
  conv_closure (h.mono fun Q ⟨f, hf, hQ⟩ => by rw [hQ]; exact det_mem_closure hf)

theorem Cl.mono {A B : Mat N → Prop} (hAB : ∀ Q, A Q → B Q) {P : Mat N} (h : Cl A P) : Cl B P :=
  fun ε hε => let ⟨Q, hQ, hd⟩ := h ε hε; ⟨Q, hAB Q hQ, hd⟩

theorem FN_subset_TN {P : Mat N} (h : FN P) : TN P :=
  closure_subset_TN ((FN_subset_closure h).mono fun _ hQ => hQ.mono fun _ h => h.reversible)

theorem det_TN {f : Fin N → Fin N} (hf : Forestal f) : TN (det f) :=
  FN_subset_TN (Conv.of_mem ⟨f, hf, rfl⟩)

end RevPolytope
