import RevPolytope.Finite

/-!
# Reversible stochastic matrices and three polytopes

The definitions used throughout: stochastic and reversible matrices, oriented subgraphs and their
scores, the forest polytope `FN`, the oriented-subgraph polytope `TN`, the directed-cycle polytope
`CN`, convex hulls, closures, and the balanced cycles `cyc k a = a C_k + (1 - a) C_kᵀ`.
All entries are rational.
-/

namespace RevPolytope

/-- Square rational matrices. -/
abbrev Mat (N : Nat) := Fin N → Fin N → Rat

/-- Vertex sets, given by a membership test. -/
abbrev VSet (N : Nat) := Fin N → Bool

/-- Directed graphs, given by an adjacency test. -/
abbrev Rel (N : Nat) := Fin N → Fin N → Bool

/-- Nonnegative entries and unit row sums. -/
structure Stoch {N : Nat} (P : Mat N) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1

/-- `S` is a symmetric nonnegative table with positive row sums, and `P` is `S` with each row
divided by its sum. -/
structure Presents {N : Nat} (S P : Mat N) : Prop where
  symm : ∀ i j, S i j = S j i
  nonneg : ∀ i j, 0 ≤ S i j
  deg : ∀ i, 0 < ∑ j, S i j
  eq : ∀ i j, P i j = S i j / ∑ k, S i k

/-- Reversible stochastic matrices: `P = D⁻¹ S`. -/
def Reversible {N : Nat} (P : Mat N) : Prop := ∃ S, Presents S P

/-- Convex hull of a set of matrices: finite weighted averages. -/
def Conv {N : Nat} (A : Mat N → Prop) (P : Mat N) : Prop :=
  ∃ l : List (Rat × Mat N), (∀ x, x ∈ l → 0 ≤ x.1 ∧ A x.2) ∧ sum l (fun x => x.1) = 1 ∧
    ∀ i j, P i j = sum l fun x => x.1 * x.2 i j

/-- Closure: approximation of every entry within every positive tolerance. -/
def Cl {N : Nat} (A : Mat N → Prop) (P : Mat N) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ Q, A Q ∧ ∀ i j, P i j - Q i j ≤ ε ∧ Q i j - P i j ≤ ε

/-- Number of vertices of a set. -/
def card {N : Nat} (U : VSet N) : Nat := ((List.finRange N).filter U).length

/-- No loops and no two opposite arrows. -/
def Oriented {N : Nat} (E : Rel N) : Prop := ∀ i j, E i j = true → E j i = false

/-- Total weight of the arrows of `E` inside `U`. -/
def score {N : Nat} (E : Rel N) (U : VSet N) (P : Mat N) : Rat :=
  ∑ i, ∑ j, if U i && U j && E i j then P i j else 0

/-- The oriented-subgraph polytope: every oriented graph on every nonempty vertex set `U` has
score at most `|U| - 1`. (For a single vertex both sides are zero.) -/
structure TN {N : Nat} (P : Mat N) : Prop where
  stoch : Stoch P
  le : ∀ (E : Rel N) (U : VSet N), Oriented E → (∃ i, U i = true) →
    score E U P ≤ (card U : Rat) - 1

/-- Iterates of a map. -/
def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, v => v
  | k + 1, v => iter f k (f v)

/-- A choice of one outgoing arrow per vertex with no directed cycle of length three or more:
every periodic vertex returns after at most two steps. -/
def Forestal {N : Nat} (f : Fin N → Fin N) : Prop :=
  ∀ v k, 0 < k → iter f k v = v → f (f v) = v

/-- The 0-1 matrix of a map. -/
def det {N : Nat} (f : Fin N → Fin N) : Mat N := fun i j => if f i = j then 1 else 0

/-- The forest polytope: the convex hull of the 0-1 matrices of forestal maps. -/
def FN {N : Nat} : Mat N → Prop := Conv fun M => ∃ f, Forestal f ∧ M = det f

/-- Cyclic successor. -/
def nxt {k : Nat} (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩

/-- Cyclic predecessor. -/
def prv {k : Nat} (i : Fin k) : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ i.pos⟩

/-- The directed-cycle polytope: every simple directed cycle of length `k ≥ 3` has score at most
`k - 1`. -/
structure CN {N : Nat} (P : Mat N) : Prop where
  stoch : Stoch P
  le : ∀ (k : Nat) (c : Fin k → Fin N), 3 ≤ k → (∀ a b, c a = c b → a = b) →
    ∑ a, P (c a) (c (nxt a)) ≤ (k : Rat) - 1

/-- The balanced directed cycle `a C_k + (1 - a) C_kᵀ`. -/
def cyc (k : Nat) (a : Rat) : Mat k := fun i j =>
  (if j = nxt i then a else 0) + (if i = nxt j then 1 - a else 0)

/-! ## Cyclic successor and predecessor -/

section
variable {k : Nat}

theorem nxt_prv (i : Fin k) : nxt (prv i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [nxt, prv, Nat.mod_add_mod]
  rw [show i.val + (k - 1) + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

theorem prv_nxt (i : Fin k) : prv (nxt i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [nxt, prv, Nat.mod_add_mod]
  rw [show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

theorem nxt_inj {i j : Fin k} (h : nxt i = nxt j) : i = j := by
  rw [← prv_nxt i, h, prv_nxt]

theorem prv_inj {i j : Fin k} (h : prv i = prv j) : i = j := by
  rw [← nxt_prv i, h, nxt_prv]

theorem eq_nxt_iff {i j : Fin k} : i = nxt j ↔ j = prv i :=
  ⟨fun h => by rw [h, prv_nxt], fun h => by rw [h, nxt_prv]⟩

theorem nxt_val (i : Fin k) : (nxt i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  have := i.isLt
  simp only [nxt]
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem prv_val (i : Fin k) : (prv i).val = if i.val = 0 then k - 1 else i.val - 1 := by
  have := i.isLt
  simp only [prv]
  split
  · next h => rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + (k - 1) = i.val - 1 + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem nxt_ne (hk : 2 ≤ k) (i : Fin k) : nxt i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [nxt_val] at this
  split at this <;> omega

theorem prv_ne (hk : 2 ≤ k) (i : Fin k) : prv i ≠ i := by
  intro h
  exact nxt_ne hk i (by rw [← h, nxt_prv]; exact h.symm)

theorem nxt_nxt_ne (hk : 3 ≤ k) (i : Fin k) : nxt (nxt i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [nxt_val, nxt_val] at this
  split at this <;> split at this <;> omega

theorem nxt_ne_prv (hk : 3 ≤ k) (i : Fin k) : nxt i ≠ prv i := by
  intro h
  exact nxt_nxt_ne hk i (by rw [h, nxt_prv])

theorem fprod_nxt (f : Fin k → Rat) : ∏ i, f (nxt i) = ∏ i, f i := by
  rw [← prod_map]
  exact prod_perm (finRange_map_perm (fun _ _ h => nxt_inj h) fun j => ⟨prv j, nxt_prv j⟩) f

theorem fprod_prv (f : Fin k → Rat) : ∏ i, f (prv i) = ∏ i, f i := by
  rw [← prod_map]
  exact prod_perm (finRange_map_perm (fun _ _ h => prv_inj h) fun j => ⟨nxt j, prv_nxt j⟩) f

theorem fsum_nxt (f : Fin k → Rat) : ∑ i, f (nxt i) = ∑ i, f i := by
  rw [← sum_map]
  exact sum_perm (finRange_map_perm (fun _ _ h => nxt_inj h) fun j => ⟨prv j, nxt_prv j⟩) f

end

/-! ## Elementary facts -/

section
variable {N : Nat}

theorem card_eq (U : VSet N) : (card U : Rat) = ∑ i, if U i then 1 else 0 := by
  rw [← sum_filter, sum_const, card, Rat.mul_one]

theorem Presents.stoch {S P : Mat N} (h : Presents S P) : Stoch P where
  nonneg i j := by
    rw [h.eq, Rat.div_def]
    exact Rat.mul_nonneg (h.nonneg i j) (Rat.le_of_lt (Rat.inv_pos.2 (h.deg i)))
  row i := by
    rw [fsum_congr (h.eq i), sum_div]
    have := h.deg i
    exact Rat.mul_inv_cancel _ (by grind)

theorem Reversible.stoch {P : Mat N} (h : Reversible P) : Stoch P := let ⟨_, h⟩ := h; h.stoch

theorem score_linear (E : Rel N) (U : VSet N) (l : List (Rat × Mat N)) {P : Mat N}
    (h : ∀ i j, P i j = sum l fun x => x.1 * x.2 i j) :
    score E U P = sum l fun x => x.1 * score E U x.2 := by
  have e : ∀ i j, (if U i && U j && E i j then P i j else 0) =
      sum l fun x => x.1 * if U i && U j && E i j then x.2 i j else 0 := by
    intro i j
    split
    · exact h i j
    · exact ((sum_congr fun x _ => Rat.mul_zero x.1).trans (sum_zero l)).symm
  unfold score
  rw [fsum_congr fun i => (fsum_congr (e i)).trans (sum_comm _ _ _), sum_comm]
  exact sum_congr fun x _ => by
    rw [← sum_mul_left]; exact fsum_congr fun i => sum_mul_left _ x.1 _

theorem Conv.stoch {A : Mat N → Prop} (hA : ∀ Q, A Q → Stoch Q) {P : Mat N} (h : Conv A P) :
    Stoch P := by
  obtain ⟨l, hl, h1, hP⟩ := h
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [hP]
    exact sum_nonneg fun x hx => Rat.mul_nonneg (hl x hx).1 ((hA _ (hl x hx).2).nonneg i j)
  · rw [fsum_congr (hP i), sum_comm, ← h1]
    exact sum_congr fun x hx => by rw [sum_mul_left, (hA _ (hl x hx).2).row i]; grind

theorem Conv.of_mem {A : Mat N → Prop} {P : Mat N} (h : A P) : Conv A P :=
  ⟨[(1, P)], by simpa using ⟨by decide, h⟩, by simp only [sum_cons, sum_nil]; grind,
    fun i j => by simp only [sum_cons, sum_nil]; grind⟩

theorem Conv.mono {A B : Mat N → Prop} (hAB : ∀ Q, A Q → B Q) {P : Mat N} (h : Conv A P) :
    Conv B P := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, fun x hx => ⟨(hl x hx).1, hAB _ (hl x hx).2⟩, h⟩

/-- Two-point averages stay in a convex hull. -/
theorem Conv.mix {A : Mat N → Prop} {P Q R : Mat N} (hP : Conv A P) (hQ : Conv A Q) {t : Rat}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hR : ∀ i j, R i j = t * P i j + (1 - t) * Q i j) : Conv A R := by
  obtain ⟨l, hl, sl, hl'⟩ := hP
  obtain ⟨m, hm, sm, hm'⟩ := hQ
  refine ⟨l.map (fun x => (t * x.1, x.2)) ++ m.map (fun x => ((1 - t) * x.1, x.2)), ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨Rat.mul_nonneg h0 (hl y hy).1, (hl y hy).2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨Rat.mul_nonneg (by grind) (hm y hy).1, (hm y hy).2⟩
  · rw [sum_append, sum_map, sum_map]
    simp only [sum_mul_left, sl, sm]; grind
  · intro i j
    rw [sum_append, sum_map, sum_map, hR, hl', hm', ← sum_mul_left, ← sum_mul_left]
    congr 1 <;> exact sum_congr fun x _ => by grind

theorem det_stoch (f : Fin N → Fin N) : Stoch (det f) where
  nonneg i j := by unfold det; split <;> decide
  row i := by unfold det; exact fsum_single' (f i) fun _ => 1

end

end RevPolytope
