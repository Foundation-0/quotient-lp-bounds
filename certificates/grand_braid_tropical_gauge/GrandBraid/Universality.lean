import GrandBraid.TropicalMix

/-!
# Two gauged symmetric tables give every max-plus matrix

Every rational matrix with entries at most zero and zero diagonal is the entrywise maximum of two
symmetric tables, each reduced by its own row maximum. The same data give a graph with two copies
of every vertex, balanced upstairs, whose fibre maximum is the given matrix.
-/

namespace GrandBraid

/-! ## Finite maxima and bounds -/

/-- The largest entry of row `i`. -/
def rowMax {n : Nat} (S : Mat n) (i : Fin n) : Rat := (List.ofFn (S i)).foldr max (S i i)

theorem foldr_max_spec (a : Rat) (l : List Rat) :
    a ≤ l.foldr max a ∧ (∀ b ∈ l, b ≤ l.foldr max a) ∧
      (l.foldr max a = a ∨ l.foldr max a ∈ l) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨by grind, fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with e | e
      · grind
      · have := h2 c e; grind
    · by_cases k : b ≤ l.foldr max a
      · have e : max b (l.foldr max a) = l.foldr max a := by grind
        rw [e]; rcases h3 with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · have e : max b (l.foldr max a) = b := by grind
        rw [e]; exact Or.inr (by simp)

/-- `rowMax` is an upper bound that is attained. -/
theorem rowMax_spec {n : Nat} (S : Mat n) (i : Fin n) :
    (∀ j, S i j ≤ rowMax S i) ∧ ∃ j, rowMax S i = S i j := by
  obtain ⟨-, h2, h3⟩ := foldr_max_spec (S i i) (List.ofFn (S i))
  refine ⟨fun j => h2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩), ?_⟩
  rcases h3 with h | h
  · exact ⟨i, h⟩
  · obtain ⟨j, hj⟩ := List.mem_ofFn.mp h; exact ⟨j, hj.symm⟩

theorem rowMax_eq {n : Nat} (S : Mat n) (i j : Fin n) (h : ∀ k, S i k ≤ S i j) :
    rowMax S i = S i j := by
  obtain ⟨h1, k, h2⟩ := rowMax_spec S i
  have := h1 j; have := h k; grind

/-- A finite table of rationals has a nonnegative upper bound. -/
theorem exists_bound {n : Nat} (f : Mat n) : ∃ H : Rat, 0 ≤ H ∧ ∀ i j, f i j ≤ H := by
  have h0 : ∀ i j, 0 ≤ hinge (f i j) := fun i j => hinge_nonneg _
  refine ⟨fsum fun i => fsum fun j => hinge (f i j), fsum_nonneg fun i => fsum_nonneg (h0 i),
    fun i j => ?_⟩
  have h1 := le_fsum (h0 i) j
  have h2 := le_fsum (f := fun i => fsum fun j => hinge (f i j)) (fun i => fsum_nonneg (h0 i)) i
  have h3 : f i j ≤ hinge (f i j) := by unfold hinge; grind
  grind

/-! ## Reconstruction -/

/-- The gauge `i H`. -/
def ramp {n : Nat} (H : Rat) (i : Fin n) : Rat := (i.val : Rat) * H

/-- The symmetric table that carries the entries with `i ≤ j`. -/
def upper {n : Nat} (M : Mat n) (H : Rat) : Mat n := fun i j =>
  if i.val ≤ j.val then M i j + ramp H i else M j i + ramp H j

/-- The symmetric table that carries the entries with `j ≤ i`. -/
def lower {n : Nat} (M : Mat n) (H : Rat) : Mat n := fun i j =>
  if j.val ≤ i.val then M i j - ramp H i else M j i - ramp H j

theorem upper_symm {n : Nat} (M : Mat n) (H : Rat) : Symm (upper M H) := fun i j => by
  unfold upper
  by_cases a : i.val ≤ j.val <;> by_cases b : j.val ≤ i.val <;> simp only [a, b, ite_true, ite_false]
  · have : i = j := Fin.ext (by omega)
    rw [this]
  · omega

theorem lower_symm {n : Nat} (M : Mat n) (H : Rat) : Symm (lower M H) := fun i j => by
  unfold lower
  by_cases a : i.val ≤ j.val <;> by_cases b : j.val ≤ i.val <;> simp only [a, b, ite_true, ite_false]
  · have : i = j := Fin.ext (by omega)
    rw [this]
  · omega

/-- The step condition: `H` times the index distance dominates the skew part. -/
def StepOk {n : Nat} (M : Mat n) (H : Rat) : Prop :=
  ∀ i j : Fin n, i.val < j.val → M i j - M j i ≤ ramp H j - ramp H i ∧
    M j i - M i j ≤ ramp H j - ramp H i

/-- **Reconstruction with a sharp step.** For these gauges the maximum of the two tables is `M`
exactly under the step condition. -/
theorem max_pair_iff_step {n : Nat} (M : Mat n) (H : Rat) :
    (∀ i j, M i j = max (upper M H i j - ramp H i) (lower M H i j + ramp H i)) ↔ StepOk M H := by
  constructor
  · intro h i j hij
    have a := h i j; have b := h j i
    have k1 : i.val ≤ j.val := by omega
    have k2 : ¬ j.val ≤ i.val := by omega
    simp only [upper, lower, k1, k2, ite_true, ite_false] at a b
    constructor <;> grind
  · intro h i j
    rcases Nat.lt_trichotomy i.val j.val with k | k | k
    · have a := h i j k
      have k1 : i.val ≤ j.val := by omega
      have k2 : ¬ j.val ≤ i.val := by omega
      simp only [upper, lower, k1, k2, ite_true, ite_false]; grind
    · have : i = j := Fin.ext k
      subst this
      simp only [upper, lower, Nat.le_refl, ite_true]; grind
    · have a := h j i k
      have k1 : j.val ≤ i.val := by omega
      have k2 : ¬ i.val ≤ j.val := by omega
      simp only [upper, lower, k1, k2, ite_true, ite_false]; grind

theorem exists_step {n : Nat} (M : Mat n) : ∃ H : Rat, 0 ≤ H ∧ StepOk M H := by
  obtain ⟨H, h0, h⟩ := exists_bound fun i j => M i j - M j i
  refine ⟨H, h0, fun i j hij => ?_⟩
  have a := h i j; have b := h j i
  have c : (1 : Rat) ≤ (j.val : Rat) - (i.val : Rat) := by
    have : ((i.val + 1 : Nat) : Rat) ≤ (j.val : Rat) := Rat.natCast_le_natCast.mpr hij
    have e : ((i.val + 1 : Nat) : Rat) = (i.val : Rat) + 1 := by simp
    grind
  have := Rat.mul_le_mul_of_nonneg_right c h0
  simp only [ramp]; constructor <;> grind

/-- **Universal two-table representation.** Every rational matrix with entries at most zero and
zero diagonal is, entry for entry, the maximum of two symmetric tables, each reduced by its own
row maximum. The size is arbitrary. -/
theorem tropical_two_kernel {n : Nat} (M : Mat n) (h0 : ∀ i j, M i j ≤ 0) (hd : ∀ i, M i i = 0) :
    ∃ S T : Mat n, Symm S ∧ Symm T ∧
      ∀ i j, M i j = max (S i j - rowMax S i) (T i j - rowMax T i) := by
  obtain ⟨H, hH, h⟩ := exists_step M
  have mono : ∀ i j : Fin n, i.val ≤ j.val → ramp H i ≤ ramp H j := fun i j hij =>
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hij) hH
  have u : ∀ i, rowMax (upper M H) i = ramp H i := fun i => by
    have e : upper M H i i = ramp H i := by simp only [upper, Nat.le_refl, ite_true, hd]; grind
    rw [← e]; refine rowMax_eq _ i i fun k => ?_
    rw [e]; simp only [upper]
    have a := h0 i k; have b := h0 k i
    split
    · grind
    · have := mono k i (by omega); grind
  have l : ∀ i, rowMax (lower M H) i = -ramp H i := fun i => by
    have e : lower M H i i = -ramp H i := by simp only [lower, Nat.le_refl, ite_true, hd]; grind
    rw [← e]; refine rowMax_eq _ i i fun k => ?_
    rw [e]; simp only [lower]
    have a := h0 i k; have b := h0 k i
    split
    · grind
    · have := mono i k (by omega); grind
  refine ⟨upper M H, lower M H, upper_symm M H, lower_symm M H, fun i j => ?_⟩
  rw [u, l, (max_pair_iff_step M H).mpr h i j]; grind

/-- With free gauges the sign and diagonal conditions are not needed. -/
theorem tropical_two_free {n : Nat} (M : Mat n) : ∃ (S T : Mat n) (p r : Fin n → Rat),
    Symm S ∧ Symm T ∧ ∀ i j, M i j = max (gauged S p i j) (gauged T r i j) := by
  obtain ⟨H, -, h⟩ := exists_step M
  refine ⟨upper M H, lower M H, ramp H, fun i => -ramp H i, upper_symm M H, lower_symm M H,
    fun i j => ?_⟩
  rw [(max_pair_iff_step M H).mpr h i j]; simp only [gauged]; grind

/-- One table reduced by a row gauge has zero curl, so a matrix with a nonzero curl needs two. -/
theorem one_table_zeroCurl {n : Nat} (S : Mat n) (hS : Symm S) (p : Fin n → Rat) (i j k : Fin n) :
    curl (gauged S p) i j k = 0 := by
  unfold curl gauged; rw [hS i j, hS j k, hS k i]; grind

/-- A zero maximum in every row does not replace the zero diagonal. Here every row maximum is zero,
and it is attained only at the successor. -/
theorem zero_diagonal_needed :
    let M : Mat 3 := fun i j => if j = i + 1 then 0 else -1
    ¬ ∃ S T : Mat 3, Symm S ∧ Symm T ∧
      ∀ i j, M i j = max (S i j - rowMax S i) (T i j - rowMax T i) := by
  rintro M ⟨S, T, hS, hT, h⟩
  have far : ∀ i : Fin 3, i ≠ i + 1 + 1 := by decide
  have key : ∀ (S : Mat 3), Symm S → (∀ i j, S i j - rowMax S i ≤ M i j) → False := by
    intro S hS hle
    have at' : ∀ i : Fin 3, S i (i + 1) = rowMax S i := fun i => by
      obtain ⟨-, j, hj⟩ := rowMax_spec S i
      by_cases e : j = i + 1
      · rw [hj, e]
      · have := hle i j
        simp only [M, e, ite_false] at this; grind
    have lt : ∀ i : Fin 3, S (i + 1) i < S (i + 1) (i + 1 + 1) := fun i => by
      have a := at' (i + 1)
      have b := hle (i + 1) i
      have c := far i
      simp only [M, c, ite_false] at b; grind
    have a := lt 0; have b := lt 1; have c := lt 2
    have e1 := hS 1 0; have e2 := hS 2 1; have e3 := hS 0 2
    have a' : S 1 0 < S 1 2 := a
    have b' : S 2 1 < S 2 0 := b
    have c' : S 0 2 < S 0 1 := c
    grind
  exact key S hS fun i j => by rw [h i j]; grind

/-! ## Two copies of every vertex -/

/-- Vertices upstairs: a vertex below together with one of two layers. -/
abbrev Up (n : Nat) := Fin n × Bool

/-- The gauge upstairs: `i H` on the first layer and `-i H` on the second. -/
def upGauge {n : Nat} (H : Rat) (u : Up n) : Rat := if u.2 then ramp H u.1 else -ramp H u.1

/-- The symmetric score upstairs. Links between layers sit one below both competitors. -/
def upScore {n : Nat} (M : Mat n) (H : Rat) (u v : Up n) : Rat :=
  match u.2, v.2 with
  | true, true => upper M H u.1 v.1
  | false, false => lower M H u.1 v.1
  | _, _ => min (M u.1 v.1 + upGauge H u) (M v.1 u.1 + upGauge H v) - 1

/-- The table upstairs, a symmetric score minus a source gauge. -/
def upTable {n : Nat} (M : Mat n) (H : Rat) (u v : Up n) : Rat := upScore M H u v - upGauge H u

/-- The largest value over the links joining the fibre of `i` to the fibre of `j`. -/
def fiberMax {n : Nat} (A : Up n → Up n → Rat) : Mat n := fun i j =>
  max (max (A (i, true) (j, true)) (A (i, false) (j, false)))
    (max (A (i, true) (j, false)) (A (i, false) (j, true)))

theorem upScore_symm {n : Nat} (M : Mat n) (H : Rat) (u v : Up n) :
    upScore M H u v = upScore M H v u := by
  obtain ⟨i, r⟩ := u; obtain ⟨j, s⟩ := v
  cases r <;> cases s <;> simp only [upScore]
  · exact lower_symm M H i j
  · grind
  · grind
  · exact upper_symm M H i j

/-- Upstairs the skew part is a gradient, so every closed walk there is balanced. -/
theorem upTable_gradient {n : Nat} (M : Mat n) (H : Rat) (u v : Up n) :
    upTable M H u v - upTable M H v u = upGauge H v - upGauge H u := by
  unfold upTable; rw [upScore_symm]; grind

/-- **The fibre maximum is `M`.** -/
theorem fiberMax_eq {n : Nat} (M : Mat n) (H : Rat) (h : StepOk M H) :
    fiberMax (upTable M H) = M := by
  funext i j
  have a := (max_pair_iff_step M H).mpr h i j
  simp only [fiberMax, upTable, upScore, upGauge, ite_true, Bool.false_eq_true, ite_false]
  grind

/-- **Repair.** If the source gauge is added before the maximum, the result is symmetric. -/
theorem fiberMax_adjusted_symm {n : Nat} (M : Mat n) (H : Rat) :
    Symm (fiberMax fun u v => upTable M H u v + upGauge H u) := fun i j => by
  have e : (fun u v => upTable M H u v + upGauge H u) = upScore M H := by
    funext u v; unfold upTable; grind
  rw [e]; simp only [fiberMax]
  rw [upScore_symm M H (i, true) (j, true), upScore_symm M H (i, false) (j, false),
    upScore_symm M H (i, true) (j, false), upScore_symm M H (i, false) (j, true)]
  grind

/-- A positive curl makes the difference constraints `p j ≤ p i - (M i j - M j i)` infeasible. -/
theorem infeasible_of_curl {n : Nat} (M : Mat n) (i j k : Fin n) (h : 0 < curl M i j k) :
    ¬ ∃ p : Fin n → Rat, ∀ a b, p b ≤ p a - (M a b - M b a) := by
  rintro ⟨p, hp⟩
  have a := hp i j; have b := hp j k; have c := hp k i
  unfold curl at h; grind

/-- **Quotient obstruction.** Every matrix is the fibre maximum of a table on two copies of each
vertex for which the difference constraints are feasible. When `M` has a positive curl they become
infeasible after the maximum is taken. -/
theorem quotient_loses_potential {n : Nat} (M : Mat n) : ∃ A : Up n → Up n → Rat,
    fiberMax A = M ∧ (∃ p : Up n → Rat, ∀ u v, p v ≤ p u - (A u v - A v u)) ∧
    ∀ i j k, 0 < curl M i j k → ¬ ∃ p : Fin n → Rat, ∀ a b, p b ≤ p a - (M a b - M b a) := by
  obtain ⟨H, -, h⟩ := exists_step M
  refine ⟨upTable M H, fiberMax_eq M H h, ⟨fun u => -upGauge H u, fun u v => ?_⟩,
    fun i j k hc => infeasible_of_curl M i j k hc⟩
  rw [upTable_gradient]; grind

/-- The matrix `-((j - i) mod 4)`. -/
def cyclicFour : Mat 4 := fun i j => -((((j.val + 4 - i.val) % 4 : Nat) : Rat))

/-- Four vertices, eight upstairs: step `2` reproduces the matrix, all four increasing triangles
have curl `4`, and step `1` fails. -/
theorem cyclicFour_facts :
    fiberMax (upTable cyclicFour 2) = cyclicFour ∧
    curl cyclicFour 0 1 2 = 4 ∧ curl cyclicFour 0 1 3 = 4 ∧ curl cyclicFour 0 2 3 = 4 ∧
    curl cyclicFour 1 2 3 = 4 ∧ ¬ StepOk cyclicFour 1 := by
  have s : StepOk cyclicFour 2 := by unfold StepOk; decide +kernel
  refine ⟨fiberMax_eq _ _ s, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  intro h
  have := h 0 1 (by decide)
  revert this; decide +kernel

end GrandBraid
