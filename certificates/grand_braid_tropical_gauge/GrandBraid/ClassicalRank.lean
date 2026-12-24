import GrandBraid.Universality

/-!
# Two ranks for ordinary sums

With an independent positive gauge for every summand, two symmetric tables reproduce every positive
matrix. With stochastic summands and scalar convex weights, some positive stochastic matrices of
order three and four need exactly three summands.
-/

namespace GrandBraid

/-! ## Definitions -/

/-- `M` is a sum of `m` symmetric entrywise positive tables, each divided row by row by its own
positive gauge. -/
def FreeMix {n : Nat} (m : Nat) (M : Mat n) : Prop :=
  ∃ (D : Fin m → Fin n → Rat) (B : Fin m → Mat n), (∀ r i, 0 < D r i) ∧ (∀ r, Symm (B r)) ∧
    (∀ r i j, 0 < B r i j) ∧ ∀ i j, M i j = fsum fun r => B r i j / D r i

/-- The same with nonnegative symmetric tables. -/
def FreeMixNonneg {n : Nat} (m : Nat) (M : Mat n) : Prop :=
  ∃ (D : Fin m → Fin n → Rat) (B : Fin m → Mat n), (∀ r i, 0 < D r i) ∧ (∀ r, Symm (B r)) ∧
    (∀ r i j, 0 ≤ B r i j) ∧ ∀ i j, M i j = fsum fun r => B r i j / D r i

/-- `M` is a convex combination, with scalar weights, of `m` stochastic matrices in detailed
balance. Entries and weights may be zero. -/
def ConvexMix {n : Nat} (m : Nat) (M : Mat n) : Prop :=
  ∃ (w : Fin m → Rat) (P : Fin m → Mat n), (∀ r, 0 ≤ w r) ∧ fsum w = 1 ∧ (∀ r, Stoch (P r)) ∧
    (∀ r, DB (P r)) ∧ ∀ i j, M i j = fsum fun r => w r * P r i j

/-- `m` is the least number of free-gauge summands. -/
def FreeRank {n : Nat} (M : Mat n) (m : Nat) : Prop := FreeMix m M ∧ ∀ k, k < m → ¬ FreeMix k M

/-- `m` is the least number of convex summands. -/
def ConvexRank {n : Nat} (M : Mat n) (m : Nat) : Prop :=
  ConvexMix m M ∧ ∀ k, k < m → ¬ ConvexMix k M

theorem fsum_one (f : Fin 1 → Rat) : fsum f = f 0 := by
  show f 0 + 0 = f 0; grind

theorem fsum_two (f : Fin 2 → Rat) : fsum f = f 0 + f 1 := by
  show f 0 + (f 1 + 0) = _; grind

theorem fsum_three (f : Fin 3 → Rat) : fsum f = f 0 + f 1 + f 2 := by
  show f 0 + (f 1 + (f 2 + 0)) = _; grind

/-! ## Free gauges -/

/-- The part of the entry pair `(a, b)` whose backward entry is `g` times its forward entry. -/
def partUp (a b g : Rat) : Rat := (b * g - a) / (g * g - 1)

/-- The part whose forward entry is `g` times its backward entry. -/
def partDown (a b g : Rat) : Rat := g * (g * a - b) / (g * g - 1)

/-- A pair whose two ratios are both below `g` splits into two pairs with ratios `g` and `1 / g`. -/
theorem two_by_two {a b g : Rat} (hg : 1 < g) :
    partUp a b g + partDown a b g = a ∧ g * partUp a b g + partDown a b g / g = b ∧
    (a < b * g → b < a * g → 0 < partUp a b g ∧ 0 < partDown a b g) := by
  have g2 : 0 < g * g - 1 := by
    have := Rat.mul_lt_mul_of_pos_left hg (show 0 < g by grind); grind
  have gi := Rat.mul_inv_cancel (g * g - 1) (by grind)
  have hi := Rat.mul_inv_cancel g (by grind)
  have ip : 0 < (g * g - 1)⁻¹ := Rat.inv_pos.mpr g2
  unfold partUp partDown
  simp only [Rat.div_def]
  generalize (g * g - 1)⁻¹ = u at *
  generalize g⁻¹ = v at *
  refine ⟨by grind, ?_, fun h1 h2 => ⟨Rat.mul_pos (by grind) ip,
    Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) ip⟩⟩
  have e : g * ((b * g - a) * u) + g * (g * a - b) * u * v =
      (g * (b * g - a) + (g * v) * (g * a - b)) * u := by grind
  rw [e, hi]
  have : (g * (b * g - a) + 1 * (g * a - b)) * u = b * ((g * g - 1) * u) := by grind
  rw [this, gi]; grind

theorem pow_ge_base {h : Rat} (hh : 1 < h) {k : Nat} (hk : 0 < k) : h ≤ h ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right (one_le_pow (Rat.le_of_lt hh) k)
      (show 0 ≤ h by grind)
    grind

/-- First table: multiplied by `h ^ i` in row `i`. -/
def freeB {n : Nat} (M : Mat n) (h : Rat) : Mat n := fun i j =>
  if i.val < j.val then partUp (M i j) (M j i) (h ^ (j.val - i.val)) / h ^ i.val
  else if j.val < i.val then partUp (M j i) (M i j) (h ^ (i.val - j.val)) / h ^ j.val
  else M i i / 2 / h ^ i.val

/-- Second table: divided by `h ^ i` in row `i`. -/
def freeC {n : Nat} (M : Mat n) (h : Rat) : Mat n := fun i j =>
  if i.val < j.val then partDown (M i j) (M j i) (h ^ (j.val - i.val)) * h ^ i.val
  else if j.val < i.val then partDown (M j i) (M i j) (h ^ (i.val - j.val)) * h ^ j.val
  else M i i / 2 * h ^ i.val

theorem free_symm {n : Nat} (M : Mat n) (h : Rat) : Symm (freeB M h) ∧ Symm (freeC M h) := by
  constructor <;> intro i j <;> rcases Nat.lt_trichotomy i.val j.val with k | k | k
  · have : ¬ j.val < i.val := by omega
    simp only [freeB, k, this, ite_true, ite_false]
  · rw [Fin.ext k]
  · have : ¬ i.val < j.val := by omega
    simp only [freeB, k, this, ite_true, ite_false]
  · have : ¬ j.val < i.val := by omega
    simp only [freeC, k, this, ite_true, ite_false]
  · rw [Fin.ext k]
  · have : ¬ i.val < j.val := by omega
    simp only [freeC, k, this, ite_true, ite_false]

/-- The two tables reproduce `M` exactly, at any base above one. -/
theorem free_reconstruct {n : Nat} (M : Mat n) {h : Rat} (hh : 1 < h) (i j : Fin n) :
    M i j = freeB M h i j * h ^ i.val + freeC M h i j / h ^ i.val := by
  have p : ∀ k : Nat, 0 < h ^ k := fun k => Rat.pow_pos (by grind)
  have c1 : ∀ (a : Rat) (k : Nat), a / h ^ k * h ^ k = a := fun a k =>
    Rat.div_mul_cancel (by have := p k; grind)
  have c2 : ∀ (a : Rat) (k : Nat), a * h ^ k / h ^ k = a := fun a k =>
    Rat.mul_div_cancel (by have := p k; grind)
  rcases Nat.lt_trichotomy i.val j.val with k | k | k
  · have g1 : 1 < h ^ (j.val - i.val) := by have := pow_ge_base hh (k := j.val - i.val) (by omega); grind
    simp only [freeB, freeC, k, ite_true, c1, c2]
    exact (two_by_two g1).1.symm
  · have : i = j := Fin.ext k
    subst this
    simp only [freeB, freeC, Nat.lt_irrefl, ite_false, c1, c2]; grind
  · have g1 : 1 < h ^ (i.val - j.val) := by have := pow_ge_base hh (k := i.val - j.val) (by omega); grind
    have k' : ¬ i.val < j.val := by omega
    have e : h ^ i.val = h ^ j.val * h ^ (i.val - j.val) := by
      have : i.val = j.val + (i.val - j.val) := by omega
      have pa : ∀ a b : Nat, h ^ (a + b) = h ^ a * h ^ b := by
        intro a b; induction b with
        | zero => simp
        | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ]; grind
      rw [← pa, ← this]
    simp only [freeB, freeC, k, k', ite_true, ite_false]
    have t := (two_by_two (a := M j i) (b := M i j) g1).2.1
    have q1 := c1 (partUp (M j i) (M i j) (h ^ (i.val - j.val))) j.val
    have q2 := p j.val; have q3 := p (i.val - j.val)
    rw [e]
    generalize h ^ (i.val - j.val) = g at *
    generalize h ^ j.val = u at *
    generalize partUp (M j i) (M i j) g = x at *
    generalize partDown (M j i) (M i j) g = y at *
    have e1 : x / u * (u * g) = g * x := by
      have : x / u * (u * g) = (x / u * u) * g := by grind
      rw [this, q1]; grind
    have e2 : y * u / (u * g) = y / g := by
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      have := Rat.mul_inv_cancel u (by grind)
      have : y * u * (g⁻¹ * u⁻¹) = y * g⁻¹ * (u * u⁻¹) := by grind
      rw [this]; grind
    rw [e1, e2]; exact t.symm

/-- A base above every ratio of opposite entries. -/
theorem exists_ratio_bound {n : Nat} (M : Mat n) :
    ∃ h : Rat, 1 < h ∧ ∀ i j, 0 < M j i → M i j < M j i * h := by
  obtain ⟨H, h0, hH⟩ := exists_bound fun i j => M i j / M j i
  refine ⟨H + 2, by grind, fun i j hj => ?_⟩
  have h2 := (Rat.div_lt_iff hj).mp (show M i j / M j i < H + 2 by have := hH i j; grind)
  grind

theorem free_nonneg {n : Nat} (M : Mat n) (hM : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = 0 ↔ M j i = 0) {h : Rat} (hh : 1 < h)
    (hb : ∀ i j, 0 < M j i → M i j < M j i * h) (i j : Fin n) :
    (0 ≤ freeB M h i j ∧ 0 ≤ freeC M h i j) ∧
      (0 < M i j → 0 < freeB M h i j ∧ 0 < freeC M h i j) := by
  have p : ∀ k : Nat, 0 < h ^ k := fun k => Rat.pow_pos (by grind)
  have dp : ∀ (a : Rat) (k : Nat), (0 ≤ a → 0 ≤ a / h ^ k) ∧ (0 < a → 0 < a / h ^ k) := fun a k => by
    rw [Rat.div_def]
    have := Rat.inv_pos.mpr (p k)
    exact ⟨fun ha => Rat.mul_nonneg ha (Rat.le_of_lt this), fun ha => Rat.mul_pos ha this⟩
  have mp : ∀ (a : Rat) (k : Nat), (0 ≤ a → 0 ≤ a * h ^ k) ∧ (0 < a → 0 < a * h ^ k) := fun a k =>
    ⟨fun ha => Rat.mul_nonneg ha (Rat.le_of_lt (p k)), fun ha => Rat.mul_pos ha (p k)⟩
  have pair : ∀ i j : Fin n, i.val < j.val →
      (0 ≤ partUp (M i j) (M j i) (h ^ (j.val - i.val)) ∧
        0 ≤ partDown (M i j) (M j i) (h ^ (j.val - i.val))) ∧
      (0 < M i j → 0 < partUp (M i j) (M j i) (h ^ (j.val - i.val)) ∧
        0 < partDown (M i j) (M j i) (h ^ (j.val - i.val))) := by
    intro i j hij
    have gb := pow_ge_base hh (k := j.val - i.val) (by omega)
    have strict : 0 < M i j → 0 < partUp (M i j) (M j i) (h ^ (j.val - i.val)) ∧
        0 < partDown (M i j) (M j i) (h ^ (j.val - i.val)) := fun ha => by
      have hb0 : 0 < M j i := by
        have := hM j i
        have : M j i ≠ 0 := fun e => by have := (hs i j).mpr e; grind
        grind
      refine (two_by_two (by grind)).2.2 ?_ ?_
      · have := hb i j hb0
        have := Rat.mul_le_mul_of_nonneg_left gb (Rat.le_of_lt hb0); grind
      · have := hb j i ha
        have := Rat.mul_le_mul_of_nonneg_left gb (Rat.le_of_lt ha); grind
    refine ⟨?_, strict⟩
    by_cases z : M i j = 0
    · have z' := (hs i j).mp z
      rw [z, z']; simp only [partUp, partDown, Rat.div_def]
      constructor <;> grind
    · have := strict (by have := hM i j; grind)
      exact ⟨Rat.le_of_lt this.1, Rat.le_of_lt this.2⟩
  rcases Nat.lt_trichotomy i.val j.val with k | k | k
  · have q := pair i j k
    simp only [freeB, freeC, k, ite_true]
    exact ⟨⟨(dp _ _).1 q.1.1, (mp _ _).1 q.1.2⟩, fun ha =>
      ⟨(dp _ _).2 (q.2 ha).1, (mp _ _).2 (q.2 ha).2⟩⟩
  · have : i = j := Fin.ext k
    subst this
    have a := hM i i
    simp only [freeB, freeC, Nat.lt_irrefl, ite_false]
    exact ⟨⟨(dp _ _).1 (by grind), (mp _ _).1 (by grind)⟩, fun ha =>
      ⟨(dp _ _).2 (by grind), (mp _ _).2 (by grind)⟩⟩
  · have q := pair j i k
    have k' : ¬ i.val < j.val := by omega
    simp only [freeB, freeC, k, k', ite_true, ite_false]
    refine ⟨⟨(dp _ _).1 q.1.1, (mp _ _).1 q.1.2⟩, fun ha => ?_⟩
    have hb0 : 0 < M j i := by
      have := hM j i
      have : M j i ≠ 0 := fun e => by have := (hs j i).mp e; grind
      grind
    exact ⟨(dp _ _).2 (q.2 hb0).1, (mp _ _).2 (q.2 hb0).2⟩

/-- The gauges `h ^ (-i)` and `h ^ i` of the two tables. -/
def freeGauge {n : Nat} (h : Rat) (r : Fin 2) (i : Fin n) : Rat :=
  if r = 0 then (h ^ i.val)⁻¹ else h ^ i.val

theorem free_mix_data {n : Nat} (M : Mat n) {h : Rat} (hh : 1 < h) :
    (∀ (r : Fin 2) (i : Fin n), 0 < freeGauge h r i) ∧
    ∀ i j, M i j = fsum fun r : Fin 2 =>
      (if r = 0 then freeB M h else freeC M h) i j / freeGauge h r i := by
  have p : ∀ k : Nat, 0 < h ^ k := fun k => Rat.pow_pos (by grind)
  refine ⟨fun r i => ?_, fun i j => ?_⟩
  · unfold freeGauge; split
    · exact Rat.inv_pos.mpr (p _)
    · exact p _
  · rw [fsum_two]
    have o : ¬ (1 : Fin 2) = 0 := by decide
    simp only [freeGauge, ite_true, o, ite_false]
    rw [free_reconstruct M hh i j, Rat.div_def (freeB M h i j), Rat.inv_inv]

/-- **Free-gauge rank is at most two** for every positive rational matrix, with no shift. -/
theorem free_rank_le_two {n : Nat} (M : Mat n) (hM : ∀ i j, 0 < M i j) : FreeMix 2 M := by
  obtain ⟨h, hh, hb⟩ := exists_ratio_bound M
  obtain ⟨d1, d2⟩ := free_mix_data M hh
  have s := free_symm M h
  have q := fun i j => (free_nonneg M (fun i j => Rat.le_of_lt (hM i j))
    (fun i j => by have := hM i j; have := hM j i; grind) hh hb i j).2 (hM i j)
  refine ⟨freeGauge h, fun r => if r = 0 then freeB M h else freeC M h, d1, fun r => ?_,
    fun r i j => ?_, d2⟩
  · dsimp only; split
    · exact s.1
    · exact s.2
  · dsimp only; split
    · exact (q i j).1
    · exact (q i j).2

/-- Any number of nonnegative summands forces symmetric support. -/
theorem support_symm_of_free {n m : Nat} (M : Mat n) (h : FreeMixNonneg m M) (i j : Fin n) :
    M i j = 0 ↔ M j i = 0 := by
  obtain ⟨D, B, hD, hB, hp, e⟩ := h
  have key : ∀ i j, M i j = 0 → M j i = 0 := by
    intro i j h0
    have nn : ∀ i j r, 0 ≤ B r i j / D r i := fun i j r => by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (hp r i j) (Rat.le_of_lt (Rat.inv_pos.mpr (hD r i)))
    have zero : ∀ r, B r i j = 0 := fun r => by
      have a := le_fsum (nn i j) r
      rw [← e, h0] at a
      have b : B r i j / D r i = 0 := by have := nn i j r; grind
      have c := Rat.div_mul_cancel (a := B r i j) (b := D r i) (by have := hD r i; grind)
      rw [b] at c; grind
    rw [e j i]
    have : ∀ r, B r j i / D r j = 0 := fun r => by rw [hB r j i, zero, Rat.div_def]; grind
    rw [fsum_congr this]
    have := fsum_mul_left 0 fun _ : Fin m => (0 : Rat)
    simpa using this
  exact ⟨key i j, key j i⟩

/-- **Support criterion.** A nonnegative matrix is a sum of two nonnegative symmetric tables with
free positive gauges exactly when its support is symmetric. -/
theorem nonneg_two_iff_symmetric_support {n : Nat} (M : Mat n) (hM : ∀ i j, 0 ≤ M i j) :
    FreeMixNonneg 2 M ↔ ∀ i j, M i j = 0 ↔ M j i = 0 := by
  refine ⟨fun h i j => support_symm_of_free M h i j, fun hs => ?_⟩
  obtain ⟨h, hh, hb⟩ := exists_ratio_bound M
  obtain ⟨d1, d2⟩ := free_mix_data M hh
  have s := free_symm M h
  have q := fun i j => (free_nonneg M hM hs hh hb i j).1
  refine ⟨freeGauge h, fun r => if r = 0 then freeB M h else freeC M h, d1, fun r => ?_,
    fun r i j => ?_, d2⟩
  · dsimp only; split
    · exact s.1
    · exact s.2
  · dsimp only; split
    · exact (q i j).1
    · exact (q i j).2

/-- One free summand means detailed balance. -/
theorem free_one_iff_DB {n : Nat} (M : Mat n) (hM : ∀ i j, 0 < M i j) : FreeMix 1 M ↔ DB M := by
  constructor
  · rintro ⟨D, B, hD, hB, -, e⟩
    refine ⟨D 0, hD 0, fun i j => ?_⟩
    have c : ∀ i j, D 0 i * M i j = B 0 i j := fun i j => by
      rw [e, fsum_one, Rat.mul_comm]
      exact Rat.div_mul_cancel (by have := hD 0 i; grind)
    rw [c, c]; exact hB 0 i j
  · rintro ⟨w, hw, h⟩
    refine ⟨fun _ => w, fun _ i j => w i * M i j, fun _ => hw, fun _ => h,
      fun _ i j => Rat.mul_pos (hw i) (hM i j), fun i j => ?_⟩
    rw [fsum_one]
    show M i j = w i * M i j / w i
    rw [Rat.mul_comm, Rat.mul_div_cancel (by have := hw i; grind)]

/-- Without detailed balance the free rank is exactly two. -/
theorem free_rank_two {n : Nat} (M : Mat n) (hM : ∀ i j, 0 < M i j) (hn : ¬ DB M) :
    FreeRank M 2 := by
  refine ⟨free_rank_le_two M hM, fun k hk h => hn ?_⟩
  match k, hk, h with
  | 0, _, h =>
    obtain ⟨D, B, -, -, -, e⟩ := h
    refine ⟨fun _ => 1, fun _ => (by decide : (0 : Rat) < 1), fun i j => ?_⟩
    have := hM i j; rw [e i j] at this
    exact absurd this (by show ¬ (0 : Rat) < 0; decide)
  | 1, _, h => exact (free_one_iff_DB M hM).mp h

/-! ## The ceiling for two convex terms -/

theorem exists_argmax : ∀ {m : Nat} (f : Fin (m + 1) → Rat), ∃ i, ∀ j, f j ≤ f i
  | 0, f => ⟨0, fun j => by
      have : j = 0 := Fin.ext (by omega)
      rw [this]; exact Rat.le_refl⟩
  | m + 1, f => by
    obtain ⟨i, hi⟩ := exists_argmax fun j : Fin (m + 1) => f j.succ
    by_cases h : f i.succ ≤ f 0
    · exact ⟨0, fun j => Fin.cases Rat.le_refl (fun j => Rat.le_trans (hi j) h) j⟩
    · exact ⟨i.succ, fun j => Fin.cases (by grind) hi j⟩

theorem stoch_le_one {n : Nat} {P : Mat n} (h : Stoch P) (i j : Fin n) : P i j ≤ 1 := by
  have := le_fsum (h.1 i) j; rwa [h.2] at this

/-- On every closed walk some step has forward entry at most its backward entry. -/
theorem heavy_component_edge {n m : Nat} (P : Mat n) (hp : ∀ i j, 0 ≤ P i j) (h : DB P)
    (c : Fin (m + 1) → Fin n) : ∃ i, P (c i) (c (i + 1)) ≤ P (c (i + 1)) (c i) := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨i, hi⟩ := exists_argmax fun i => w (c i)
  refine ⟨i, ?_⟩
  have a := Rat.mul_le_mul_of_nonneg_right (hi (i + 1)) (hp (c i) (c (i + 1)))
  rw [e] at a
  exact Rat.le_of_mul_le_mul_left a (hw _)

/-- **Two-term ceiling.** Any convex combination of two stochastic matrices in detailed balance has,
on every closed walk, a step whose forward entry exceeds its backward entry by at most `1/2`.
Every directed three-cycle is included. -/
theorem convex_two_margin_le_half {n m : Nat} (M : Mat n) (h : ConvexMix 2 M)
    (c : Fin (m + 1) → Fin n) : ∃ i, M (c i) (c (i + 1)) - M (c (i + 1)) (c i) ≤ 1 / 2 := by
  obtain ⟨w, P, hw, hs, st, db, e⟩ := h
  rw [fsum_two] at hs
  have key : ∀ (P Q : Mat n) (u v : Rat), Stoch P → Stoch Q → DB P → 0 ≤ v → u + v = 1 →
      1 / 2 ≤ u → ∃ i, (u * P (c i) (c (i + 1)) + v * Q (c i) (c (i + 1))) -
        (u * P (c (i + 1)) (c i) + v * Q (c (i + 1)) (c i)) ≤ 1 / 2 := by
    intro P Q u v sP sQ dP hv huv hu
    obtain ⟨i, hi⟩ := heavy_component_edge P sP.1 dP c
    refine ⟨i, ?_⟩
    have a := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ u by grind)
    have b := Rat.mul_le_mul_of_nonneg_left (stoch_le_one sQ (c i) (c (i + 1))) hv
    have d := Rat.mul_nonneg hv (sQ.1 (c (i + 1)) (c i))
    grind
  have e' : ∀ i j, M i j = w 0 * P 0 i j + w 1 * P 1 i j := fun i j => by rw [e, fsum_two]
  by_cases hh : 1 / 2 ≤ w 0
  · obtain ⟨i, hi⟩ := key (P 0) (P 1) (w 0) (w 1) (st 0) (st 1) (db 0) (hw 1) hs hh
    exact ⟨i, by rw [e', e']; exact hi⟩
  · obtain ⟨i, hi⟩ := key (P 1) (P 0) (w 1) (w 0) (st 1) (st 0) (db 1) (hw 0) (by grind) (by grind)
    exact ⟨i, by rw [e', e']; grind⟩

/-- A forward excess above one half on every step of a closed walk rules out fewer than three
convex terms. -/
theorem not_convex_below_three {n m : Nat} (M : Mat n) (c : Fin (m + 1) → Fin n)
    (h : ∀ i, 1 / 2 < M (c i) (c (i + 1)) - M (c (i + 1)) (c i)) (k : Nat) (hk : k < 3) :
    ¬ ConvexMix k M := by
  have two : ¬ ConvexMix 2 M := fun h2 => by
    obtain ⟨i, hi⟩ := convex_two_margin_le_half M h2 c
    have := h i; grind
  match k, hk with
  | 0, _ => rintro ⟨w, -, -, hs, -⟩; exact absurd hs (by show ¬ (0 : Rat) = 1; decide)
  | 1, _ =>
    rintro ⟨w, P, -, hs, st, db, e⟩
    rw [fsum_one] at hs
    refine two ⟨fun _ => 1 / 2, fun _ => P 0, by decide +kernel, ?_, fun _ => st 0,
      fun _ => db 0, fun i j => ?_⟩
    · rw [fsum_two]; grind
    · rw [e, fsum_one, fsum_two, hs]; grind
  | 2, _ => exact two

/-! ## Two matrices of convex rank three -/

/-- Order three. -/
def matrixThree : Mat 3 :=
  rows 30000 [[10099, 18001, 1900], [1900, 10099, 18001], [18001, 1900, 10099]] 3

/-- Order four. -/
def matrixFour : Mat 4 :=
  rows 30000 [[9988, 18001, 1900, 111], [1900, 9988, 18001, 111], [18001, 1900, 9988, 111],
    [300, 300, 300, 29100]] 4

/-- Symmetric scores for order three, with row sums `100, 1000, 10000`. -/
def scoreThree : Mat 3 := rows 1 [[9, 90, 1], [90, 10, 900], [1, 900, 9099]] 3

/-- Symmetric scores for order four, with row sums `100, 1000, 10000, 100`. -/
def scoreFour : Mat 4 :=
  rows 1 [[8, 90, 1, 1], [90, 9, 900, 1], [1, 900, 9098, 1], [1, 1, 1, 97]] 4

/-- Rotate the first three indices by `r`. -/
def rot3 {n : Nat} (hn : 3 ≤ n) (r : Fin 3) (i : Fin n) : Fin n :=
  if i.val < 3 then ⟨(i.val + r.val) % 3, by omega⟩ else i

/-- Row weights. -/
def weight {n : Nat} (i : Fin n) : Rat := [100, 1000, 10000, 100].getD i 0

/-- The three summands: the normalized score with its first three indices rotated. -/
def part {n : Nat} (hn : 3 ≤ n) (S : Mat n) (r : Fin 3) : Mat n := fun i j =>
  S (rot3 hn r i) (rot3 hn r j) / weight (rot3 hn r i)

/-- The three summands are positive stochastic matrices in detailed balance. -/
theorem parts_valid :
    (∀ r, (∀ i j, 0 < part (Nat.le_refl 3) scoreThree r i j) ∧
      Stoch (part (Nat.le_refl 3) scoreThree r) ∧ DB (part (Nat.le_refl 3) scoreThree r)) ∧
    ∀ r, (∀ i j, 0 < part (show 3 ≤ 4 by decide) scoreFour r i j) ∧
      Stoch (part (show 3 ≤ 4 by decide) scoreFour r) ∧
      DB (part (show 3 ≤ 4 by decide) scoreFour r) := by
  refine ⟨fun r => ⟨?_, ⟨?_, ?_⟩, fun i => weight (rot3 (Nat.le_refl 3) r i), ?_, ?_⟩,
    fun r => ⟨?_, ⟨?_, ?_⟩, fun i => weight (rot3 (show 3 ≤ 4 by decide) r i), ?_, ?_⟩⟩ <;>
    revert r <;> decide +kernel

theorem convex_three_3 : ConvexMix 3 matrixThree := by
  refine ⟨fun _ => 1 / 3, part (Nat.le_refl 3) scoreThree, by decide +kernel,
    by decide +kernel, fun r => (parts_valid.1 r).2.1, fun r => (parts_valid.1 r).2.2, ?_⟩
  decide +kernel

theorem convex_three_4 : ConvexMix 3 matrixFour := by
  refine ⟨fun _ => 1 / 3, part (show 3 ≤ 4 by decide) scoreFour, by decide +kernel,
    by decide +kernel, fun r => (parts_valid.2 r).2.1, fun r => (parts_valid.2 r).2.2, ?_⟩
  decide +kernel

/-- Every forward difference on the triangle `0 → 1 → 2 → 0` is `5367/10000`. -/
theorem triangle_margins :
    (∀ i : Fin 3, matrixThree i (i + 1) - matrixThree (i + 1) i = 5367 / 10000) ∧
    ∀ i : Fin 3, matrixFour i.castSucc (i + 1).castSucc - matrixFour (i + 1).castSucc i.castSucc =
      5367 / 10000 := by
  constructor <;> decide +kernel

/-- **Convex rank three at order three.** -/
theorem convex_rank_three_3 : ConvexRank matrixThree 3 :=
  ⟨convex_three_3, fun k hk => not_convex_below_three matrixThree (m := 2) id (fun i => by
    show 1 / 2 < matrixThree i (i + 1) - matrixThree (i + 1) i
    rw [triangle_margins.1]; decide +kernel) k hk⟩

/-- **Convex rank three at order four.** -/
theorem convex_rank_three_4 : ConvexRank matrixFour 3 :=
  ⟨convex_three_4, fun k hk => not_convex_below_three matrixFour (m := 2) Fin.castSucc (fun i => by
    rw [triangle_margins.2]; decide +kernel) k hk⟩

theorem matrices_positive_stochastic :
    ((∀ i j, 0 < matrixThree i j) ∧ Stoch matrixThree) ∧
    ((∀ i j, 0 < matrixFour i j) ∧ Stoch matrixFour) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Separation.** The same positive stochastic matrices have free-gauge rank exactly two and
convex rank exactly three. -/
theorem free_two_convex_three :
    (FreeRank matrixThree 2 ∧ ConvexRank matrixThree 3) ∧
      FreeRank matrixFour 2 ∧ ConvexRank matrixFour 3 := by
  obtain ⟨⟨p3, -⟩, p4, -⟩ := matrices_positive_stochastic
  refine ⟨⟨free_rank_two _ p3 fun h => ?_, convex_rank_three_3⟩,
    free_rank_two _ p4 fun h => ?_, convex_rank_three_4⟩
  · have := (DB_iff_triangles _ p3).mp h 0 1 2
    revert this; decide +kernel
  · have := (DB_iff_triangles _ p4).mp h 0 1 2
    revert this; decide +kernel

end GrandBraid
