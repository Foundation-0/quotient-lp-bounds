import GrandBraid.Realize
import GrandBraid.Universality

/-!
# Off-diagonal preferences of one and of two normalized kernels

One matrix in detailed balance never has a cycle of strict preferences. The equal mixture of two
positive stochastic matrices in detailed balance realizes every prescribed family of off-diagonal
row orders. The diagonal is not controlled, so nothing is claimed about orders that include it.
-/

namespace GrandBraid

/-- **One kernel.** Detailed balance excludes preference cycles of every length. -/
theorem single_kernel_no_prefCycle {n m : Nat} (A : Mat n) (h : DB A) (c : Fin (m + 1) → Fin n) :
    ¬ PrefCycle A c := fun hc => (no_weighted_potential_of_prefCycle A c hc).2 h

/-- The symmetric part `C` of the interpolation `M i j = B i j + (i + 1) C i j` off the diagonal. -/
def slope {n : Nat} (M : Mat n) : Mat n := fun i j =>
  (M j i - M i j) / ((j.val : Rat) - (i.val : Rat))

/-- The symmetric part `B`. -/
def offset {n : Nat} (M : Mat n) : Mat n := fun i j =>
  M i j - ((i.val : Rat) + 1) * slope M i j

theorem slope_symm {n : Nat} (M : Mat n) : Symm (slope M) := fun i j => by
  unfold slope
  by_cases h : i = j
  · rw [h]
  · have ne : (i.val : Rat) - (j.val : Rat) ≠ 0 := fun e =>
      h (Fin.ext (Rat.natCast_inj.mp (by grind)))
    grind

theorem offset_symm {n : Nat} (M : Mat n) : Symm (offset M) := fun i j => by
  unfold offset
  rw [slope_symm M j i]
  by_cases h : i = j
  · rw [h]
  · have ne : (j.val : Rat) - (i.val : Rat) ≠ 0 := fun e =>
      h (Fin.ext (Rat.natCast_inj.mp (by grind)))
    have : slope M i j * ((j.val : Rat) - (i.val : Rat)) = M j i - M i j := by
      unfold slope; exact Rat.div_mul_cancel ne
    grind

/-- **Two kernels realize every off-diagonal table up to a row scale and a row shift.** For every
rational matrix `M` there are positive constants `K` and `R` and two positive stochastic matrices
in detailed balance whose equal mixture `(P + Q) / 2` satisfies
`2 (i + 1) R (P + Q) / 2 = M i j + K (i + 2)` off the diagonal. -/
theorem offdiag_interpolate {n : Nat} (M : Mat n) :
    ∃ (K R : Rat) (P Q : Mat n), 0 < K ∧ 0 < R ∧ (∀ i j, 0 < P i j) ∧ (∀ i j, 0 < Q i j) ∧
      Stoch P ∧ Stoch Q ∧ DB P ∧ DB Q ∧
      ∀ i j, i ≠ j →
        2 * ((i.val : Rat) + 1) * R * ((P i j + Q i j) / 2) = M i j + K * ((i.val : Rat) + 2) := by
  obtain ⟨K1, k1, h1⟩ := exists_bound fun i j => -offset M i j
  obtain ⟨K2, k2, h2⟩ := exists_bound fun i j => -slope M i j
  let K := K1 + K2 + 1
  have pK : 0 < K := by simp only [K]; grind
  let OB : Mat n := fun i j => if i = j then 0 else offset M i j + K
  let OC : Mat n := fun i j => if i = j then 0 else slope M i j + K
  have sB : Symm OB := fun i j => by
    by_cases h : i = j
    · rw [h]
    · simp only [OB, h, Ne.symm h, ite_false, offset_symm M i j]
  have sC : Symm OC := fun i j => by
    by_cases h : i = j
    · rw [h]
    · simp only [OC, h, Ne.symm h, ite_false, slope_symm M i j]
  have ip : ∀ i : Fin n, 0 < (i.val : Rat) + 1 := fun i => by
    have : (0 : Rat) ≤ (i.val : Rat) := Rat.natCast_nonneg
    grind
  obtain ⟨R1, r1, H1⟩ := complete_diagonal OB sB (fun i => by simp [OB]) (fun i j h => by
    simp only [OB, h, ite_false, K]; have := h1 i j; grind) (fun i => (i.val : Rat) + 1) ip
  obtain ⟨R2, r2, H2⟩ := complete_diagonal OC sC (fun i => by simp [OC]) (fun i j h => by
    simp only [OC, h, ite_false, K]; have := h2 i j; grind) (fun _ => 1) (fun _ => by decide)
  let R := R1 + R2
  have pR : 0 < R := by simp only [R]; grind
  obtain ⟨P, p1, p2, p3, p4⟩ := H1 R (by simp only [R]; grind)
  obtain ⟨Q, q1, q2, q3, q4⟩ := H2 R (by simp only [R]; grind)
  refine ⟨K, R, P, Q, pK, pR, p1, q1, p2, q2, p3, q3, fun i j h => ?_⟩
  have a : P i j * (((i.val : Rat) + 1) * R) = offset M i j + K := by
    rw [p4 i j h, Rat.div_mul_cancel (by have := Rat.mul_pos (ip i) pR; grind)]
    simp only [OB, h, ite_false]
  have b : Q i j * R = slope M i j + K := by
    have e : Q i j = OC i j / R := by rw [q4 i j h, Rat.one_mul]
    rw [e, Rat.div_mul_cancel (by grind)]
    simp only [OC, h, ite_false]
  have c : offset M i j = M i j - ((i.val : Rat) + 1) * slope M i j := rfl
  have e : 2 * ((i.val : Rat) + 1) * R * ((P i j + Q i j) / 2) =
      P i j * (((i.val : Rat) + 1) * R) + ((i.val : Rat) + 1) * (Q i j * R) := by grind
  rw [e, a, b, c]; grind

/-- **Two kernels realize every family of off-diagonal row orders**, ties included. -/
theorem two_kernels_realize_orders {n : Nat} (M : Mat n) :
    ∃ P Q : Mat n, (∀ i j, 0 < P i j) ∧ (∀ i j, 0 < Q i j) ∧ Stoch P ∧ Stoch Q ∧ DB P ∧ DB Q ∧
      ∀ i j k, i ≠ j → i ≠ k →
        ((P i j + Q i j) / 2 < (P i k + Q i k) / 2 ↔ M i j < M i k) := by
  obtain ⟨K, R, P, Q, -, pR, p1, q1, p2, q2, p3, q3, h⟩ := offdiag_interpolate M
  refine ⟨P, Q, p1, q1, p2, q2, p3, q3, fun i j k hj hk => ?_⟩
  have a := h i j hj; have b := h i k hk
  have pos : 0 < 2 * ((i.val : Rat) + 1) * R := by
    have : (0 : Rat) ≤ (i.val : Rat) := Rat.natCast_nonneg
    exact Rat.mul_pos (by grind) pR
  rw [← Rat.mul_lt_mul_left pos, a, b]
  constructor <;> intro h <;> grind

/-- After row `i` is rescaled by `2 (i + 1) R`, triangle curls of the mixture agree with `M`. -/
theorem rescaled_curl {n : Nat} (M A : Mat n) (s K : Rat)
    (h : ∀ i j, i ≠ j → 2 * ((i.val : Rat) + 1) * s * A i j = M i j + K * ((i.val : Rat) + 2))
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    curl (fun i j => 2 * ((i.val : Rat) + 1) * s * A i j) i j k = curl M i j k := by
  unfold curl
  simp only [h i j hij, h j i hij.symm, h j k hjk, h k j hjk.symm, h k i hki, h i k hki.symm]
  grind

/-! ## Explicit integer witnesses -/

/-- Row normalization. -/
def normalize {n : Nat} (B : Mat n) : Mat n := fun i j => B i j / fsum (B i)

/-- A closed walk on four vertices through three listed ones. -/
def walk (l : List (Fin 4)) (i : Fin 3) : Fin 4 := l.getD i 0

/-- Two symmetric positive integer tables on four vertices. -/
def fourB : Mat 4 := rows 1 [[18, 15, 6, 1], [15, 38, 21, 6], [6, 21, 66, 27], [1, 6, 27, 126]] 4
def fourC : Mat 4 := rows 1 [[8, 6, 12, 14], [6, 16, 6, 12], [12, 6, 16, 6], [14, 12, 6, 8]] 4

/-- Two symmetric positive integer tables on five vertices. -/
def fiveB : Mat 5 := rows 1 [[71, 84, 42, 20, 3], [84, 172, 120, 48, 16], [42, 120, 288, 156, 54],
  [20, 48, 156, 464, 192], [3, 16, 54, 192, 835]] 5
def fiveC : Mat 5 := rows 1 [[9, 24, 54, 64, 69], [24, 54, 24, 54, 64], [54, 24, 64, 24, 54],
  [64, 54, 24, 54, 24], [69, 64, 54, 24, 9]] 5

/-- Equal mixture of the two normalizations. -/
def blend {n : Nat} (B C : Mat n) : Mat n := fun i j => (normalize B i j + normalize C i j) / 2

/-- Row normalization of a positive symmetric table is stochastic and in detailed balance. -/
theorem normalize_valid {n : Nat} (B : Mat (n + 1)) (hs : Symm B) (hp : ∀ i j, 0 < B i j) :
    (∀ i j, 0 < normalize B i j) ∧ Stoch (normalize B) ∧ DB (normalize B) := by
  have ps : ∀ i, 0 < fsum (B i) := fun i => fsum_pos (hp i)
  have pos : ∀ i j, 0 < normalize B i j := fun i j => by
    unfold normalize; rw [Rat.div_def]
    exact Rat.mul_pos (hp i j) (Rat.inv_pos.mpr (ps i))
  refine ⟨pos, ⟨fun i j => Rat.le_of_lt (pos i j), fun i => ?_⟩, fun i => fsum (B i), ps,
    fun i j => ?_⟩
  · have e : normalize B i = fun j => (fsum (B i))⁻¹ * B i j := funext fun j => by
      unfold normalize; rw [Rat.div_def, Rat.mul_comm]
    rw [e, fsum_mul_left]; exact Rat.inv_mul_cancel _ (by have := ps i; grind)
  · have e : ∀ i j, fsum (B i) * normalize B i j = B i j := fun i j => by
      unfold normalize; rw [Rat.mul_comm]
      exact Rat.div_mul_cancel (by have := ps i; grind)
    rw [e, e]; exact hs i j

theorem tables_valid :
    (Symm fourB ∧ ∀ i j, 0 < fourB i j) ∧ (Symm fourC ∧ ∀ i j, 0 < fourC i j) ∧
    (Symm fiveB ∧ ∀ i j, 0 < fiveB i j) ∧ (Symm fiveC ∧ ∀ i j, 0 < fiveC i j) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | (unfold Symm; decide +kernel) | decide +kernel

/-- **Four vertices.** The mixture has preference cycles on all four triangles at once. -/
theorem four_simultaneous_triangles :
    PrefCycle (blend fourB fourC) (m := 2) (walk [0, 1, 2]) ∧
    PrefCycle (blend fourB fourC) (m := 2) (walk [0, 1, 3]) ∧
    PrefCycle (blend fourB fourC) (m := 2) (walk [0, 2, 3]) ∧
    PrefCycle (blend fourB fourC) (m := 2) (walk [1, 2, 3]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold PrefCycle <;> decide +kernel

/-- **Five vertices.** The mixture has a preference cycle through all five vertices. -/
theorem five_cycle : PrefCycle (blend fiveB fiveC) (m := 4) id := by
  unfold PrefCycle; decide +kernel

/-- **Sharp step from one kernel to two.** One matrix in detailed balance admits no preference
cycle. Two positive ones admit simultaneous cycles, and then no positive row weighting of the
mixture has a potential. -/
theorem one_to_two :
    (∀ (n m : Nat) (A : Mat n) (c : Fin (m + 1) → Fin n), DB A → ¬ PrefCycle A c) ∧
    ∃ P Q : Mat 4, (∀ i j, 0 < P i j) ∧ (∀ i j, 0 < Q i j) ∧ Stoch P ∧ Stoch Q ∧ DB P ∧ DB Q ∧
      PrefCycle (fun i j => (P i j + Q i j) / 2) (m := 2) (walk [0, 1, 2]) ∧
      ¬ ∃ w p : Fin 4 → Rat, (∀ i, 0 < w i) ∧ ∀ i j,
        w i * ((P i j + Q i j) / 2) - w j * ((P j i + Q j i) / 2) = p j - p i := by
  obtain ⟨⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := tables_valid
  have vB := normalize_valid fourB b1 b2
  have vC := normalize_valid fourC c1 c2
  exact ⟨fun n m A c h => single_kernel_no_prefCycle A h c, normalize fourB, normalize fourC,
    vB.1, vC.1, vB.2.1, vC.2.1, vB.2.2, vC.2.2, four_simultaneous_triangles.1,
    (no_weighted_potential_of_prefCycle _ _ four_simultaneous_triangles.1).1⟩

end GrandBraid
