import RevPolytope.Separation

/-!
# Exact small cases

The forestal maps on `2, 3, 4, 5` vertices number `4, 25, 218, 2451`. By `extreme_iff` these are
the vertices of the polytope. On three vertices the nine entries and the two directed triangles
form a list of eleven inequalities from which none can be dropped. The last section treats the
half-weight triangle.
-/

namespace RevPolytope

variable {N : Nat}

/-! ## Deciding whether a map is forestal -/

theorem iter_periodic {f : Fin N → Fin N} {x : Fin N} (h : f (f x) = x) (k : Nat) :
    f (f (iter f k x)) = iter f k x := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iter_succ]; exact congrArg f ih

/-- Forestal maps are the maps for which every vertex reaches a loop or a mutual pair within `N`
steps. -/
theorem forestal_iff_iter {f : Fin N → Fin N} :
    Forestal f ↔ ∀ v, f (f (iter f N v)) = iter f N v := by
  constructor
  · intro hf v
    obtain ⟨k, hk, hmin⟩ := exists_least (exists_periodic hf v)
    have hnd : ((List.range k).map fun j => iter f j v).Nodup := by
      refine List.Pairwise.map _ (R := fun a b => a < b ∧ b < k) (fun a b hab he => ?_) ?_
      · have hp : iter f (b - a) (iter f a v) = iter f a v := by
          rw [← iter_add, show b - a + a = b by omega]; exact he.symm
        have := hmin a (hf _ (b - a) (by omega) hp)
        omega
      · refine List.Pairwise.imp_of_mem (fun {a b} _ hb hab => ⟨hab, List.mem_range.1 hb⟩)
          List.pairwise_lt_range
    have hkN := nodup_length_le hnd
    simp only [List.length_map, List.length_range] at hkN
    have := iter_periodic hk (N - k)
    rwa [← iter_add, show N - k + k = N by omega] at this
  · intro h v k hk hv
    have hall : ∀ j, iter f (k * j) v = v := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ, iter_add, hv, ih]
    have h1 := iter_periodic (h v) (k * N - N)
    have h2 : N ≤ k * N := Nat.le_mul_of_pos_left N hk
    rwa [← iter_add, show k * N - N + N = k * N by omega, hall] at h1

instance (f : Fin N → Fin N) : Decidable (Forestal f) :=
  decidable_of_iff _ forestal_iff_iter.symm

/-! ## Counting vertices -/

theorem funs_nodup {α : Type} {l : List α} (hl : l.Nodup) : ∀ n, (funs n l).Nodup
  | 0 => by simp [funs]
  | n + 1 => by
    have ih := funs_nodup hl n
    unfold funs
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · refine List.Pairwise.map _ (fun f g hfg h => hfg ?_) ih
      funext i; exact congrFun h i.succ
    · refine hl.imp fun {a b} hab x hx y hy h => ?_
      obtain ⟨f, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hy
      exact hab (congrFun h 0)

/-- All forestal maps on `N` vertices, without repetition. -/
def forestalMaps (N : Nat) : List (Fin N → Fin N) :=
  (funs N (List.finRange N)).filter fun f => decide (Forestal f)

theorem mem_forestalMaps {f : Fin N → Fin N} : f ∈ forestalMaps N ↔ Forestal f := by
  simp only [forestalMaps, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun _ => mem_funs f fun _ => mem_fin _

theorem forestalMaps_nodup (N : Nat) : (forestalMaps N).Nodup :=
  (funs_nodup (List.nodup_finRange N) N).filter _

theorem det_inj {f g : Fin N → Fin N} (h : det f = det g) : f = g := by
  funext i
  have h1 := congrFun (congrFun h i) (f i)
  simp only [det, ite_true] at h1
  split at h1
  · next h => exact h.symm
  · exact absurd h1 (by decide +kernel)

/-- `V` is an extreme point of `T_N`. -/
def IsVertex (V : Mat N) : Prop :=
  TN V ∧ ∀ P Q : Mat N, TN P → TN Q → ∀ t : Rat, 0 < t → t < 1 →
    (∀ i j, V i j = t * P i j + (1 - t) * Q i j) → P = V ∧ Q = V

/-- The complete list of vertices of `T_N`. -/
def vertices (N : Nat) : List (Mat N) := (forestalMaps N).map det

/-- The list is complete and has no repetitions. -/
theorem vertices_spec (N : Nat) : (vertices N).Nodup ∧ ∀ V, V ∈ vertices N ↔ IsVertex V := by
  refine ⟨List.Pairwise.map _ (fun _ _ hab h => hab (det_inj h)) (forestalMaps_nodup N),
    fun V => ?_⟩
  rw [IsVertex, extreme_iff]
  simp only [vertices, List.mem_map, mem_forestalMaps]
  exact ⟨fun ⟨f, a, b⟩ => ⟨f, a, b.symm⟩, fun ⟨f, a, b⟩ => ⟨f, a, b.symm⟩⟩

theorem vertices_two : (vertices 2).length = 4 := by
  rw [vertices, List.length_map]; decide +kernel

theorem vertices_three : (vertices 3).length = 25 := by
  rw [vertices, List.length_map]; decide +kernel

theorem vertices_four : (vertices 4).length = 218 := by
  rw [vertices, List.length_map]; decide +kernel

theorem vertices_five : (vertices 5).length = 2451 := by
  rw [vertices, List.length_map]; decide +kernel

/-! ## Eleven inequalities on three vertices -/

/-- The eleven slacks on three vertices: nine entries, then the two directed triangles. -/
def slack3 (M : Mat 3) (c : Fin 11) : Rat :=
  if h : c.val < 9 then M ⟨c.val / 3, by omega⟩ ⟨c.val % 3, by omega⟩
  else if c.val = 9 then 2 - (M 0 1 + M 1 2 + M 2 0) else 2 - (M 0 2 + M 2 1 + M 1 0)

/-- The eleven inequalities describe the polytope. -/
theorem slack3_iff {P : Mat 3} : TN P ↔ (∀ i, ∑ j, P i j = 1) ∧ ∀ c, 0 ≤ slack3 P c := by
  have ex : ∀ f : Fin 3 → Rat, ∑ i, f i = f 0 + (f 1 + (f 2 + 0)) := fun f => by
    rw [fsum_succ, fsum_succ, fsum_succ]; rfl
  constructor
  · intro h
    have hc := TN_subset_CN h
    have c1 := hc.le 3 id (by omega) fun _ _ h => h
    have c2 := hc.le 3 flip3 (by omega) flip3_inj
    rw [ex] at c1 c2
    have c1' : P 0 1 + (P 1 2 + (P 2 0 + 0)) ≤ (3 : Rat) - 1 := c1
    have c2' : P 0 2 + (P 2 1 + (P 1 0 + 0)) ≤ (3 : Rat) - 1 := c2
    refine ⟨h.stoch.row, fun c => ?_⟩
    unfold slack3
    split
    · exact h.stoch.nonneg _ _
    · split <;> grind
  · intro ⟨hr, hs⟩
    have h9 : 0 ≤ 2 - (P 0 1 + P 1 2 + P 2 0) := hs 9
    have h10 : 0 ≤ 2 - (P 0 2 + P 2 1 + P 1 0) := hs 10
    have hn : ∀ i j, 0 ≤ P i j := fun i j => by
      have := hs ⟨3 * i.val + j.val, by omega⟩
      have h1 : (3 * i.val + j.val) / 3 = i.val := by omega
      have h2 : (3 * i.val + j.val) % 3 = j.val := by omega
      simpa only [slack3, show 3 * i.val + j.val < 9 by omega, dite_true, h1, h2] using this
    refine CN_three ⟨⟨hn, hr⟩, fun k c hk hc => ?_⟩
    have hk3 : k = 3 := by
      have hnd : ((List.finRange k).map c).Nodup :=
        List.Pairwise.map _ (fun a b hab h => hab (hc _ _ h)) (List.nodup_finRange k)
      have := nodup_length_le hnd; simp at this; omega
    subst hk3
    rw [ex]
    show P (c 0) (c 1) + (P (c 1) (c 2) + (P (c 2) (c 0) + 0)) ≤ (3 : Rat) - 1
    have d01 : c 0 ≠ c 1 := fun h => absurd (hc _ _ h) (by decide)
    have d12 : c 1 ≠ c 2 := fun h => absurd (hc _ _ h) (by decide)
    have d02 : c 0 ≠ c 2 := fun h => absurd (hc _ _ h) (by decide)
    generalize c 0 = x at *
    generalize c 1 = y at *
    generalize c 2 = z at *
    have key : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z →
        (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (1, 2, 0) ∨ (x, y, z) = (2, 0, 1) ∨
        (x, y, z) = (0, 2, 1) ∨ (x, y, z) = (2, 1, 0) ∨ (x, y, z) = (1, 0, 2) := by decide
    rcases key x y z d01 d12 d02 with h | h | h | h | h | h <;>
      (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; grind)

/-- For each of the eleven inequalities, a matrix with unit row sums that violates only this one. -/
def drop3 (c : Fin 11) : Mat 3 := fun i j =>
  if c.val < 9 then
    if i.val = c.val / 3 then
      if j.val = c.val % 3 then -1 else if c.val / 3 = c.val % 3 then 1
      else if i = j then 2 else 0
    else if i = j then 1 else 0
  else if c.val = 9 then (if j = nxt i then 1 else 0) else if j = prv i then 1 else 0

/-- **Eleven facets.** None of the eleven inequalities follows from the other ten together with the
row equations. -/
theorem eleven_facets (c : Fin 11) : (∀ i, ∑ j, drop3 c i j = 1) ∧ slack3 (drop3 c) c < 0 ∧
    ∀ c', c' ≠ c → 0 ≤ slack3 (drop3 c) c' := by
  have h : ∀ c : Fin 11, (∀ i, ∑ j, drop3 c i j = 1) ∧ slack3 (drop3 c) c < 0 ∧
    ∀ c', c' ≠ c → 0 ≤ slack3 (drop3 c) c' := by decide +kernel
  exact h c

/-! ## Why pair probabilities cannot always be preserved -/

/-- The matrix with zero diagonal and all other entries one half. -/
def halfTri : Mat 3 := fun i j => if i = j then 0 else 1 / 2

theorem halfTri_TN : TN halfTri := by
  refine slack3_iff.2 ⟨by decide +kernel, by decide +kernel⟩

/-- Whether a map uses the pair `i, j` in either direction. -/
def uses (f : Fin N → Fin N) (i j : Fin N) : Rat := if f i = j ∨ f j = i then 1 else 0

/-- **Slack is unavoidable.** The half-weight triangle lies in the polytope, but in every
decomposition into forestal maps the three pairs are used with total probability two. The larger
entries of the pairs add up to only `3/2`. -/
theorem halfTri_pairs (l : List (Rat × (Fin 3 → Fin 3)))
    (hl : ∀ x, x ∈ l → 0 ≤ x.1 ∧ Forestal x.2) (h1 : sum l (fun x => x.1) = 1)
    (hP : ∀ i j, halfTri i j = sum l fun x => x.1 * det x.2 i j) :
    (sum l fun x => x.1 * (uses x.2 0 1 + uses x.2 1 2 + uses x.2 0 2)) = 2 := by
  have key : ∀ f, f ∈ forestalMaps 3 → (∀ i, f i ≠ i) →
      uses f 0 1 + uses f 1 2 + uses f 0 2 = 2 := by decide +kernel
  have hloop : ∀ x, x ∈ l → x.1 = 0 ∨ ∀ i, x.2 i ≠ i := by
    intro x hx
    by_cases h0 : x.1 = 0
    · exact Or.inl h0
    · right
      intro i hi
      have hz : sum l (fun x => x.1 * det x.2 i i) = 0 := by
        rw [← hP]; simp [halfTri]
      have hn : ∀ y, y ∈ l → 0 ≤ y.1 * det y.2 i i := fun y hy =>
        Rat.mul_nonneg (hl y hy).1 ((det_stoch y.2).nonneg i i)
      have h2 : x.1 * det x.2 i i ≤ 0 := hz ▸ le_sum hn hx
      have hd : det x.2 i i = 1 := by simp [det, hi]
      have h3 := (hl x hx).1
      rw [hd] at h2; grind
  have e : (sum l fun x => x.1 * (uses x.2 0 1 + uses x.2 1 2 + uses x.2 0 2)) =
      sum l fun x => x.1 * 2 := sum_congr fun x hx => by
    rcases hloop x hx with h0 | h0
    · rw [h0]; grind
    · rw [key x.2 (mem_forestalMaps.2 (hl x hx).2) h0]
  rw [e, sum_mul_right, h1]; grind

end RevPolytope
