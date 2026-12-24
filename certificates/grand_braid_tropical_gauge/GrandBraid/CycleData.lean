import GrandBraid.Basic

/-!
# Matrices, gauges and the two lists attached to a cycle

A cycle of length `m + 1` is indexed by `Fin (m + 1)`, where `i + 1` wraps around.
A difference of gauges `α` on vertices and a difference of scores `σ` on edges give the two lists
`x i = σ i + α i` (forward) and `y i = σ i + α (i + 1)` (backward).
-/

namespace GrandBraid

/-- Sum over `Fin n`. -/
def fsum {n : Nat} (f : Fin n → Rat) : Rat := total (List.ofFn f)

/-- Product over `Fin n`. -/
def fprod {n : Nat} (f : Fin n → Rat) : Rat := prod (List.ofFn f)

theorem ofFn_eq_map {α : Type} {n : Nat} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem <;> simp

theorem fsum_eq {n : Nat} (f : Fin n → Rat) : fsum f = total ((List.finRange n).map f) := by
  rw [fsum, ofFn_eq_map]

theorem fsum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  rw [funext h]

theorem fprod_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : fprod f = fprod g := by
  rw [funext h]

theorem fsum_add {n : Nat} (f g : Fin n → Rat) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  simp only [fsum_eq]; exact total_map_add f g _

theorem fsum_sub {n : Nat} (f g : Fin n → Rat) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  simp only [fsum_eq]; exact total_map_sub f g _

theorem fsum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    fsum (fun i => c * f i) = c * fsum f := by
  simp only [fsum_eq]; exact total_map_mul_left c f _

theorem fsum_succ {n : Nat} (f : Fin (n + 1) → Rat) : fsum f = f 0 + fsum fun i => f i.succ := by
  simp [fsum, List.ofFn_succ]

theorem fprod_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    fprod f = f 0 * fprod fun i => f i.succ := by
  simp [fprod, List.ofFn_succ]

theorem fsum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f :=
  total_nonneg fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i

theorem le_fsum {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ fsum f :=
  le_total (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i)
    (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem fprod_pos {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 < f i) : 0 < fprod f :=
  prod_pos fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i

/-! ## The cyclic successor -/

theorem castSucc_add_one {m : Nat} (i : Fin m) : i.castSucc + 1 = i.succ := by
  ext; simp

theorem last_add_one (m : Nat) : Fin.last m + 1 = 0 := by
  ext; cases m <;> simp

theorem val_add_one {m : Nat} (i : Fin (m + 1)) (h : i.val < m) : (i + 1).val = i.val + 1 := by
  cases m with
  | zero => omega
  | succ m => simp [Fin.val_add]; omega

/-- Reading a cyclic list from the next position only rearranges it. -/
theorem ofFn_rotate_perm {α : Type} {m : Nat} (f : Fin (m + 1) → α) :
    (List.ofFn fun i => f (i + 1)).Perm (List.ofFn f) := by
  rw [List.ofFn_succ_last, List.ofFn_succ (f := f), last_add_one]
  simp only [castSucc_add_one]
  exact List.perm_append_comm

theorem fsum_rotate {m : Nat} (f : Fin (m + 1) → Rat) : fsum (fun i => f (i + 1)) = fsum f :=
  total_perm (ofFn_rotate_perm f)

theorem fprod_rotate {m : Nat} (f : Fin (m + 1) → Rat) : fprod (fun i => f (i + 1)) = fprod f :=
  prod_perm (ofFn_rotate_perm f)

theorem fprod_mul {n : Nat} (f g : Fin n → Rat) :
    fprod (fun i => f i * g i) = fprod f * fprod g := by
  simp only [fprod, ofFn_eq_map]; exact prod_map_mul f g _

/-! ## Forward and backward lists of a cycle -/

/-- Forward list `σ i + α i`. -/
def xs {m : Nat} (α σ : Fin (m + 1) → Rat) : Fin (m + 1) → Rat := fun i => σ i + α i

/-- Backward list `σ i + α (i + 1)`. -/
def ys {m : Nat} (α σ : Fin (m + 1) → Rat) : Fin (m + 1) → Rat := fun i => σ i + α (i + 1)

theorem sum_x_eq_sum_y {m : Nat} (α σ : Fin (m + 1) → Rat) : fsum (xs α σ) = fsum (ys α σ) := by
  unfold xs ys; rw [fsum_add, fsum_add, fsum_rotate]

/-- Sum of the first `i` entries. -/
def partialSum {n : Nat} (f : Fin n → Rat) (i : Nat) : Rat := total ((List.ofFn f).take i)

theorem partialSum_step {n : Nat} (f : Fin n → Rat) (i : Fin n) :
    partialSum f (i.val + 1) = partialSum f i.val + f i := by
  unfold partialSum
  rw [List.take_succ_eq_append_getElem (by simp), total_append]
  simp; grind

/-- Every balanced pair of lists comes from gauges and scores, with the first gauge set to `0`. -/
theorem inverse_zero_gauge {m : Nat} (x y : Fin (m + 1) → Rat) (h : fsum x = fsum y) :
    ∃ α σ, α 0 = 0 ∧ xs α σ = x ∧ ys α σ = y := by
  let α : Fin (m + 1) → Rat := fun i => partialSum (fun j => y j - x j) i.val
  have step : ∀ i, α (i + 1) = α i + (y i - x i) := by
    intro i
    have h1 := partialSum_step (fun j => y j - x j) i
    by_cases hi : i.val < m
    · simp only [α, val_add_one i hi]; exact h1
    · have e : i = Fin.last m := by ext; simp; omega
      subst e
      rw [last_add_one]
      have h2 : partialSum (fun j => y j - x j) (m + 1) = 0 := by
        unfold partialSum
        rw [List.take_of_length_le (by simp)]
        have := fsum_sub y x
        unfold fsum at *; grind
      have h3 : α 0 = 0 := rfl
      rw [h3]; simp only [α, Fin.val_last] at *; grind
  refine ⟨α, fun i => x i - α i, rfl, ?_, ?_⟩
  · funext i; simp only [xs]; grind
  · funext i; simp only [ys, step]; grind

/-- The only freedom left is the common shift `(c, -c)`. -/
theorem inverse_unique_mod_shift {m : Nat} (α σ β τ : Fin (m + 1) → Rat)
    (hx : xs α σ = xs β τ) (hy : ys α σ = ys β τ) :
    ∀ i, β i = α i + (β 0 - α 0) ∧ τ i = σ i - (β 0 - α 0) := by
  have key : ∀ i : Fin (m + 1), β i - α i = β 0 - α 0 := by
    intro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := ih (by omega)
      have hx' := congrFun hx ⟨i, by omega⟩
      have hy' := congrFun hy ⟨i, by omega⟩
      have e : (⟨i, by omega⟩ : Fin (m + 1)) + 1 = ⟨i + 1, hi⟩ := by
        ext; exact val_add_one _ (by simp; omega)
      simp only [xs, ys, e] at hx' hy'
      grind
  intro i
  have h1 := key i
  have hx' := congrFun hx i
  simp only [xs] at hx'
  constructor <;> grind

/-- The multiplicative inverse, without logarithms. Positive forward and backward lists with equal
products are the edge entries `S i / D i` and `S i / D (i + 1)` of one symmetric score `S`
divided by one positive gauge `D`. -/
theorem multiplicative_inverse {m : Nat} (f r : Fin (m + 1) → Rat) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, 0 < r i) (h : fprod f = fprod r) :
    ∃ D S : Fin (m + 1) → Rat, D 0 = 1 ∧ (∀ i, 0 < D i) ∧ (∀ i, 0 < S i) ∧
      (∀ i, f i = S i / D i) ∧ ∀ i, r i = S i / D (i + 1) := by
  let g : Fin (m + 1) → Rat := fun i => f i / r i
  have hg : ∀ i, 0 < g i := fun i => by
    simp only [g, Rat.div_def]; exact Rat.mul_pos (hf i) (Rat.inv_pos.mpr (hr i))
  let D : Fin (m + 1) → Rat := fun i => prod ((List.ofFn g).take i.val)
  have hD : ∀ i, 0 < D i := fun i => prod_pos fun a ha => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha); exact hg j
  have total1 : fprod g = 1 := by
    have e : fprod f = fprod g * fprod r := by
      rw [← fprod_mul]
      refine fprod_congr fun i => ?_
      have := hr i
      exact (Rat.div_mul_cancel (by grind)).symm
    have p := fprod_pos hr
    rw [h] at e
    have : fprod r * (fprod g - 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> grind
  have step : ∀ i, D (i + 1) = D i * g i := by
    intro i
    have h1 : prod ((List.ofFn g).take (i.val + 1)) = D i * g i := by
      rw [List.take_succ_eq_append_getElem (by simp), prod_append]
      simp only [prod_cons, prod_nil, List.getElem_ofFn, Rat.mul_one, D]
    by_cases hi : i.val < m
    · simp only [D, val_add_one i hi] at *; exact h1
    · have e : i = Fin.last m := by ext; simp; omega
      subst e
      rw [last_add_one, ← h1, List.take_of_length_le (by simp)]
      exact total1.symm
  refine ⟨D, fun i => D i * f i, rfl, hD, fun i => Rat.mul_pos (hD i) (hf i), fun i => ?_,
    fun i => ?_⟩
  · have := hD i
    show f i = D i * f i / D i
    rw [Rat.mul_comm, Rat.mul_div_cancel (by grind)]
  · have p1 := hD i; have p2 := hD (i + 1); have p3 := hr i
    have e : D i * f i = r i * D (i + 1) := by
      rw [step]; simp only [g]
      have := Rat.div_mul_cancel (a := f i) (b := r i) (by grind)
      grind
    show r i = D i * f i / D (i + 1)
    rw [e, Rat.mul_div_cancel (by grind)]

/-! ## Square matrices -/

/-- Square rational matrices. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Rat

/-- A matrix read from integer rows over a common denominator. -/
def rows (d : Rat) (l : List (List Int)) (n : Nat) : Mat n := fun i j =>
  (((l.getD i []).getD j 0 : Int) : Rat) / d

/-- Symmetric tables. -/
def Symm {n : Nat} (A : Mat n) : Prop := ∀ i j, A i j = A j i

/-- Detailed balance under some strictly positive weights. -/
def DB {n : Nat} (A : Mat n) : Prop :=
  ∃ w : Fin n → Rat, (∀ i, 0 < w i) ∧ ∀ i j, w i * A i j = w j * A j i

/-- Nonnegative entries and unit row sums. -/
def Stoch {n : Nat} (A : Mat n) : Prop := (∀ i j, 0 ≤ A i j) ∧ ∀ i, fsum (A i) = 1

/-- Forward total minus backward total along a closed walk. -/
def cycleGap {n m : Nat} (W : Mat n) (c : Fin (m + 1) → Fin n) : Rat :=
  fsum (fun i => W (c i) (c (i + 1))) - fsum fun i => W (c (i + 1)) (c i)

/-- The additive curl of a triangle. -/
def curl {n : Nat} (W : Mat n) (i j k : Fin n) : Rat :=
  (W i j - W j i) + (W j k - W k j) + (W k i - W i k)

/-- A gradient has zero discrepancy along every closed walk. -/
theorem cycleGap_of_potential {n m : Nat} (W : Mat n) (p : Fin n → Rat)
    (h : ∀ i j, W i j - W j i = p j - p i) (c : Fin (m + 1) → Fin n) : cycleGap W c = 0 := by
  unfold cycleGap
  rw [← fsum_sub, fsum_congr fun i => h (c i) (c (i + 1)), fsum_sub,
    fsum_rotate fun i => p (c i)]
  grind

/-- On a complete table the triangles decide whether the skew part is a gradient. -/
theorem skew_exact_iff_zeroCurl {n : Nat} (W : Mat n) :
    (∃ p : Fin n → Rat, ∀ i j, W i j - W j i = p j - p i) ↔ ∀ i j k, curl W i j k = 0 := by
  constructor
  · rintro ⟨p, h⟩ i j k
    have a := h i j; have b := h j k; have c := h k i
    unfold curl; grind
  · intro h
    cases n with
    | zero => exact ⟨fun _ => 0, fun i => i.elim0⟩
    | succ n =>
      refine ⟨fun i => W 0 i - W i 0, fun i j => ?_⟩
      have := h 0 i j; unfold curl at this; grind

/-- Kolmogorov's criterion on complete positive tables, tested on triangles. -/
theorem DB_iff_triangles {n : Nat} (A : Mat n) (hA : ∀ i j, 0 < A i j) :
    DB A ↔ ∀ i j k, A i j * A j k * A k i = A i k * A k j * A j i := by
  constructor
  · rintro ⟨w, hw, h⟩ i j k
    have e1 := h i j; have e2 := h j k; have e3 := h k i
    have hne : 0 < w i * w j * w k := Rat.mul_pos (Rat.mul_pos (hw i) (hw j)) (hw k)
    have : w i * w j * w k * (A i j * A j k * A k i - A i k * A k j * A j i) = 0 := by
      have l : w i * w j * w k * (A i j * A j k * A k i) =
        (w i * A i j) * (w j * A j k) * (w k * A k i) := by grind
      have r : w i * w j * w k * (A i k * A k j * A j i) =
        (w j * A j i) * (w k * A k j) * (w i * A i k) := by grind
      have s : ∀ a b c : Rat, a * (b - c) = a * b - a * c := by grind
      rw [s, l, r, e1, e2, e3]; grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> grind
  · intro h
    cases n with
    | zero => exact ⟨fun _ => 1, fun i => i.elim0, fun i => i.elim0⟩
    | succ n =>
      refine ⟨fun i => A 0 i / A i 0, fun i => ?_, fun i j => ?_⟩
      · show 0 < A 0 i / A i 0
        rw [Rat.div_def]; exact Rat.mul_pos (hA 0 i) (Rat.inv_pos.mpr (hA i 0))
      · have h1 := h 0 i j
        have p := hA i 0; have q := hA j 0
        have p' : A i 0 ≠ 0 := by grind
        have q' : A j 0 ≠ 0 := by grind
        show A 0 i / A i 0 * A i j = A 0 j / A j 0 * A j i
        grind

/-! ## Cycles of preferences -/

/-- Along the closed walk `c`, every vertex strictly prefers its successor to its predecessor. -/
def PrefCycle {n m : Nat} (A : Mat n) (c : Fin (m + 1) → Fin n) : Prop :=
  ∀ i, A (c (i + 1)) (c i) < A (c (i + 1)) (c (i + 1 + 1))

theorem total_pos {l : List Rat} (h : ∀ a ∈ l, 0 < a) (hne : l ≠ []) : 0 < total l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    have h1 := h a (by simp)
    have h2 : 0 ≤ total l := total_nonneg fun b hb => Rat.le_of_lt (h b (by simp [hb]))
    simp only [total_cons]; grind

theorem fsum_pos {m : Nat} {f : Fin (m + 1) → Rat} (h : ∀ i, 0 < f i) : 0 < fsum f :=
  total_pos (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i)
    (by simp [List.ofFn_succ])

/-- A preference cycle keeps a strictly positive discrepancy under every positive row weighting. -/
theorem weighted_gap_pos_of_prefCycle {n m : Nat} (A : Mat n) (c : Fin (m + 1) → Fin n)
    (h : PrefCycle A c) (w : Fin n → Rat) (hw : ∀ i, 0 < w i) :
    0 < cycleGap (fun i j => w i * A i j) c := by
  unfold cycleGap
  rw [← fsum_rotate fun i => w (c i) * A (c i) (c (i + 1)), ← fsum_sub]
  refine fsum_pos fun i => ?_
  have := Rat.mul_lt_mul_of_pos_left (h i) (hw (c (i + 1)))
  grind

/-- So no positive row weighting has a gradient skew part, and none is symmetric. -/
theorem no_weighted_potential_of_prefCycle {n m : Nat} (A : Mat n) (c : Fin (m + 1) → Fin n)
    (h : PrefCycle A c) :
    (¬ ∃ w p : Fin n → Rat, (∀ i, 0 < w i) ∧
      ∀ i j, w i * A i j - w j * A j i = p j - p i) ∧ ¬ DB A := by
  constructor
  · rintro ⟨w, p, hw, hp⟩
    have a := weighted_gap_pos_of_prefCycle A c h w hw
    rw [cycleGap_of_potential _ p hp] at a; grind
  · rintro ⟨w, hw, hs⟩
    have a := weighted_gap_pos_of_prefCycle A c h w hw
    rw [cycleGap_of_potential _ (fun _ => 0) fun i j => by rw [hs i j]; grind] at a; grind

end GrandBraid
