/-!
# Finite sums and products of rationals

Sums and products over lists, with the usual rules. Sums over `Fin n` use `List.finRange n`.
Nothing outside the core library is needed.
-/

namespace RevPolytope

/-- The sum of `f` over a list. -/
def sum {α : Type _} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + sum l f

/-- The product of `f` over a list. -/
def prod {α : Type _} : List α → (α → Rat) → Rat
  | [], _ => 1
  | a :: l, f => f a * prod l f

/-- `∑ i, f i` is the sum of `f` over all of `Fin n`. -/
syntax "∑ " ident (" : " term)? ", " term:67 : term

/-- `∏ i, f i` is the product of `f` over all of `Fin n`. -/
syntax "∏ " ident (" : " term)? ", " term:67 : term

macro_rules
  | `(∑ $x:ident, $b) => `(sum (List.finRange _) fun $x => $b)
  | `(∑ $x:ident : $t, $b) => `(sum (List.finRange _) fun $x : $t => $b)
  | `(∏ $x:ident, $b) => `(prod (List.finRange _) fun $x => $b)
  | `(∏ $x:ident : $t, $b) => `(prod (List.finRange _) fun $x : $t => $b)

section
variable {α β : Type _}

@[simp] theorem sum_nil (f : α → Rat) : sum [] f = 0 := rfl
@[simp] theorem sum_cons (a : α) (l : List α) (f : α → Rat) : sum (a :: l) f = f a + sum l f := rfl
@[simp] theorem prod_nil (f : α → Rat) : prod [] f = 1 := rfl
@[simp] theorem prod_cons (a : α) (l : List α) (f : α → Rat) :
    prod (a :: l) f = f a * prod l f := rfl

theorem sum_congr {l : List α} {f g : α → Rat} (h : ∀ a, a ∈ l → f a = g a) :
    sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sum_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem prod_congr {l : List α} {f g : α → Rat} (h : ∀ a, a ∈ l → f a = g a) :
    prod l f = prod l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [prod_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem sum_zero (l : List α) : sum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum_cons, ih]; grind

theorem sum_add (l : List α) (f g : α → Rat) :
    sum l (fun a => f a + g a) = sum l f + sum l g := by
  induction l with
  | nil => simp only [sum_nil]; grind
  | cons a l ih => simp only [sum_cons, ih]; grind

theorem sum_sub (l : List α) (f g : α → Rat) :
    sum l (fun a => f a - g a) = sum l f - sum l g := by
  induction l with
  | nil => simp only [sum_nil]; grind
  | cons a l ih => simp only [sum_cons, ih]; grind

theorem sum_mul_left (l : List α) (c : Rat) (f : α → Rat) :
    sum l (fun a => c * f a) = c * sum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sum_cons, ih]; grind

theorem sum_mul_right (l : List α) (c : Rat) (f : α → Rat) :
    sum l (fun a => f a * c) = sum l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sum_cons, ih]; grind

theorem sum_div (l : List α) (c : Rat) (f : α → Rat) :
    sum l (fun a => f a / c) = sum l f / c := by
  simp only [Rat.div_def]; exact sum_mul_right l _ f

theorem sum_const (l : List α) (c : Rat) : sum l (fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sum_cons, ih, List.length_cons]; grind

theorem sum_comm (l : List α) (m : List β) (f : α → β → Rat) :
    sum l (fun a => sum m (f a)) = sum m (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil => simp [sum_zero]
  | cons a l ih => simp only [sum_cons, ih, sum_add]

theorem sum_le {l : List α} {f g : α → Rat} (h : ∀ a, a ∈ l → f a ≤ g a) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [sum_cons]; grind

theorem sum_nonneg {l : List α} {f : α → Rat} (h : ∀ a, a ∈ l → 0 ≤ f a) : 0 ≤ sum l f := by
  have := sum_le (l := l) (f := fun _ => 0) (g := f) h
  rwa [sum_zero] at this

theorem sum_lt {l : List α} {f g : α → Rat} (h : ∀ a, a ∈ l → f a ≤ g a)
    (hs : ∃ a, a ∈ l ∧ f a < g a) : sum l f < sum l g := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := sum_le (l := l) (f := f) (g := g) fun b hb => h b (by simp [hb])
    simp only [sum_cons]
    obtain ⟨b, hb, hlt⟩ := hs
    rcases List.mem_cons.1 hb with rfl | hb
    · grind
    · have := ih (fun b hb => h b (by simp [hb])) ⟨b, hb, hlt⟩
      grind

/-- A single term is at most a sum of nonnegative terms. -/
theorem le_sum {l : List α} {f : α → Rat} (h : ∀ a, a ∈ l → 0 ≤ f a) {a : α} (ha : a ∈ l) :
    f a ≤ sum l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := sum_nonneg (l := l) (f := f) fun c hc => h c (by simp [hc])
    simp only [sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · grind
    · have := ih (fun c hc => h c (by simp [hc])) ha
      grind

/-- Termwise bounded sums that agree in total agree term by term. -/
theorem sum_eq_forall {l : List α} {f g : α → Rat} (h : ∀ a, a ∈ l → f a ≤ g a)
    (he : sum l g ≤ sum l f) : ∀ a, a ∈ l → f a = g a := by
  intro a ha
  have h1 := h a ha
  by_cases h2 : f a < g a
  · have := sum_lt h ⟨a, ha, h2⟩; grind
  · grind

theorem sum_filter (l : List α) (p : α → Bool) (f : α → Rat) :
    sum (l.filter p) f = sum l (fun a => if p a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih] <;> grind

theorem sum_map (l : List α) (g : α → β) (f : β → Rat) :
    sum (l.map g) f = sum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem prod_map (l : List α) (g : α → β) (f : β → Rat) :
    prod (l.map g) f = prod l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_append (l m : List α) (f : α → Rat) : sum (l ++ m) f = sum l f + sum m f := by
  induction l with
  | nil => simp only [List.nil_append, sum_nil]; grind
  | cons a l ih => simp [ih]; grind

theorem prod_append (l m : List α) (f : α → Rat) : prod (l ++ m) f = prod l f * prod m f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem sum_perm {l m : List α} (h : l.Perm m) (f : α → Rat) : sum l f = sum m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem prod_perm {l m : List α} (h : l.Perm m) (f : α → Rat) : prod l f = prod m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem prod_mul (l : List α) (f g : α → Rat) :
    prod l (fun a => f a * g a) = prod l f * prod l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [prod_cons, ih]; grind

theorem prod_const (l : List α) (c : Rat) : prod l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [prod_cons, ih, List.length_cons]; grind

theorem prod_pos {l : List α} {f : α → Rat} (h : ∀ a, a ∈ l → 0 < f a) : 0 < prod l f := by
  induction l with
  | nil => simp; decide
  | cons a l ih =>
    simp only [prod_cons]
    exact Rat.mul_pos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem prod_nonneg {l : List α} {f : α → Rat} (h : ∀ a, a ∈ l → 0 ≤ f a) : 0 ≤ prod l f := by
  induction l with
  | nil => simp; decide
  | cons a l ih =>
    simp only [prod_cons]
    exact Rat.mul_nonneg (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem prod_eq_zero {l : List α} {f : α → Rat} {a : α} (ha : a ∈ l) (h : f a = 0) :
    prod l f = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [prod_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h]; grind
    · rw [ih ha]; grind

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : 0 ≤ a) (h4 : 0 ≤ d) :
    a * c ≤ b * d := by
  have e1 := Rat.mul_nonneg (a := b - a) (b := d) (by grind) h4
  have e2 := Rat.mul_nonneg (a := a) (b := d - c) h3 (by grind)
  grind

theorem prod_le {l : List α} {f g : α → Rat} (h0 : ∀ a, a ∈ l → 0 ≤ f a)
    (h : ∀ a, a ∈ l → f a ≤ g a) : prod l f ≤ prod l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [prod_cons]
    exact mul_le_mul' (h a (by simp))
      (ih (fun b hb => h0 b (by simp [hb])) fun b hb => h b (by simp [hb])) (h0 a (by simp))
      (prod_nonneg fun b hb => by
        have := h0 b (by simp [hb]); have := h b (by simp [hb]); grind)

theorem prod_div (l : List α) (f g : α → Rat) :
    prod l (fun a => f a / g a) = prod l f / prod l g := by
  induction l with
  | nil => simp only [prod_nil]; grind
  | cons a l ih => simp only [prod_cons, ih]; grind

/-- A sum with one possibly nonzero term. -/
theorem sum_ite_eq [DecidableEq α] {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l)
    (f : α → Rat) : sum l (fun b => if b = a then f b else 0) = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hn' := List.nodup_cons.1 hn
    simp only [sum_cons]
    by_cases hb : b = a
    · subst hb
      have : sum l (fun c => if c = b then f c else 0) = 0 :=
        (sum_congr fun c hc => by
          have : c ≠ b := fun h => hn'.1 (h ▸ hc)
          simp [this]).trans (sum_zero l)
      simp only [this, ite_true]; grind
    · have ha' : a ∈ l := by simpa [Ne.symm hb] using ha
      rw [ih hn'.2 ha']; simp only [hb, ite_false]; grind

end

section
variable {n : Nat}

theorem mem_fin (i : Fin n) : i ∈ List.finRange n := List.mem_finRange i

theorem fsum_congr {f g : Fin n → Rat} (h : ∀ i, f i = g i) : ∑ i, f i = ∑ i, g i :=
  sum_congr fun i _ => h i

theorem fsum_le {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i :=
  sum_le fun i _ => h i

theorem fsum_nonneg {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i :=
  sum_nonneg fun i _ => h i

theorem fsum_lt {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) (hs : ∃ i, f i < g i) :
    ∑ i, f i < ∑ i, g i :=
  sum_lt (fun i _ => h i) (let ⟨i, hi⟩ := hs; ⟨i, mem_fin i, hi⟩)

theorem le_fsum {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ ∑ j, f j :=
  le_sum (fun i _ => h i) (mem_fin i)

theorem fsum_single (a : Fin n) (f : Fin n → Rat) : ∑ i, (if i = a then f i else 0) = f a :=
  sum_ite_eq (List.nodup_finRange n) (mem_fin a) f

theorem fsum_single' (a : Fin n) (f : Fin n → Rat) : ∑ i, (if a = i then f i else 0) = f a := by
  rw [← fsum_single a f]; exact fsum_congr fun i => by simp [eq_comm]

theorem fsum_const (c : Rat) : ∑ _i : Fin n, c = (n : Rat) * c := by
  rw [sum_const, List.length_finRange]

theorem fprod_const (c : Rat) : ∏ _i : Fin n, c = c ^ n := by
  rw [prod_const, List.length_finRange]

theorem fsum_eq_zero {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (h0 : ∑ i, f i = 0) (i : Fin n) :
    f i = 0 := by
  have := le_fsum h i; have := h i; grind

theorem exists_ne_of_fsum_pos {f : Fin n → Rat} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  apply Classical.byContradiction
  intro hc
  have : ∑ i, f i ≤ ∑ _i : Fin n, (0 : Rat) :=
    fsum_le fun i => by
      have : ¬ 0 < f i := fun h => hc ⟨i, h⟩
      grind
  rw [sum_zero] at this; grind

theorem fsum_succ (f : Fin (n + 1) → Rat) : ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ := by
  rw [List.finRange_succ, sum_cons, sum_map]

theorem fprod_succ (f : Fin (n + 1) → Rat) : ∏ i, f i = f 0 * ∏ i : Fin n, f i.succ := by
  rw [List.finRange_succ, prod_cons, prod_map]

theorem fsum_succ_last (f : Fin (n + 1) → Rat) :
    ∑ i, f i = ∑ i : Fin n, f i.castSucc + f (Fin.last n) := by
  rw [List.finRange_succ_last, sum_append, sum_map]; simp only [sum_cons, sum_nil]; grind

theorem fprod_succ_last (f : Fin (n + 1) → Rat) :
    ∏ i, f i = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) := by
  rw [List.finRange_succ_last, prod_append, prod_map]; simp

/-- The two orders of summation over a square agree after swapping the indices. -/
theorem fsum_swap (f : Fin n → Fin n → Rat) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i :=
  sum_comm _ _ f

/-- Double sums depend only on the symmetric part. -/
theorem fsum_symm_congr {f g : Fin n → Fin n → Rat} (h : ∀ i j, f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have e : ∑ i, ∑ j, (f i j + f j i) = ∑ i, ∑ j, (g i j + g j i) :=
    fsum_congr fun i => fsum_congr fun j => h i j
  have e1 : ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j := by
    rw [fsum_congr (fun i => sum_add _ (f i) fun j => f j i), sum_add, ← fsum_swap f]; grind
  have e2 : ∑ i, ∑ j, (g i j + g j i) = 2 * ∑ i, ∑ j, g i j := by
    rw [fsum_congr (fun i => sum_add _ (g i) fun j => g j i), sum_add, ← fsum_swap g]; grind
  grind

theorem fsum_symm_le {f g : Fin n → Fin n → Rat} (h : ∀ i j, f i j + f j i ≤ g i j + g j i) :
    ∑ i, ∑ j, f i j ≤ ∑ i, ∑ j, g i j := by
  have e : ∑ i, ∑ j, (f i j + f j i) ≤ ∑ i, ∑ j, (g i j + g j i) :=
    fsum_le fun i => fsum_le fun j => h i j
  have e1 : ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j := by
    rw [fsum_congr (fun i => sum_add _ (f i) fun j => f j i), sum_add, ← fsum_swap f]; grind
  have e2 : ∑ i, ∑ j, (g i j + g j i) = 2 * ∑ i, ∑ j, g i j := by
    rw [fsum_congr (fun i => sum_add _ (g i) fun j => g j i), sum_add, ← fsum_swap g]; grind
  grind

/-- An injective self-map of `Fin n` only reorders the index list. -/
theorem finRange_map_perm {σ : Fin n → Fin n} (hσ : ∀ i j, σ i = σ j → i = j)
    (hs : ∀ j, ∃ i, σ i = j) : ((List.finRange n).map σ).Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).2 fun j => ?_
  · exact List.Pairwise.map σ (fun a b hab h => hab (hσ a b h)) (List.nodup_finRange n)
  · obtain ⟨i, hi⟩ := hs j
    simp only [List.mem_finRange, iff_true, List.mem_map, true_and]
    exact ⟨i, hi⟩

end

theorem sq_nonneg' (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind

theorem div_le_iff' {a b c : Rat} (h : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h1
    have := Rat.mul_nonneg (a := b - a / c) (b := c) (by grind) (by grind)
    have e : (b - a / c) * c = b * c - a := by grind
    grind
  · intro h1
    have := Rat.mul_nonneg (a := b * c - a) (b := c⁻¹) (by grind) (Rat.le_of_lt (Rat.inv_pos.2 h))
    have e : (b * c - a) * c⁻¹ = b - a / c := by grind
    grind

theorem le_div_iff' {a b c : Rat} (h : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h1
    have := Rat.mul_nonneg (a := b / c - a) (b := c) (by grind) (by grind)
    have e : (b / c - a) * c = b - a * c := by grind
    grind
  · intro h1
    have := Rat.mul_nonneg (a := b - a * c) (b := c⁻¹) (by grind) (Rat.le_of_lt (Rat.inv_pos.2 h))
    have e : (b - a * c) * c⁻¹ = b / c - a := by grind
    grind

theorem div_lt_iff' {a b c : Rat} (h : 0 < c) : a / c < b ↔ a < b * c := by
  have := le_div_iff' (a := b) (b := a) h
  grind

theorem lt_div_iff' {a b c : Rat} (h : 0 < c) : a < b / c ↔ a * c < b := by
  have := div_le_iff' (a := b) (b := a) h
  grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rcases Rat.le_iff_lt_or_eq.1 hb with h | h
  · rw [le_div_iff' h]; grind
  · subst h; grind

theorem div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [lt_div_iff' hb]; grind

/-- Pigeonhole: a list of distinct elements of `Fin n` has at most `n` entries. -/
theorem nodup_length_le {n : Nat} {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  have hp : l.Perm ((List.finRange n).filter fun i => decide (i ∈ l)) :=
    (List.perm_ext_iff_of_nodup h ((List.nodup_finRange n).filter _)).2 fun i => by simp
  have := List.length_filter_le (fun i => decide (i ∈ l)) (List.finRange n)
  rw [hp.length_eq]; simpa using this

/-- Every nonempty finite list has an entry minimizing a rational function. -/
theorem exists_min {α : Type _} (l : List α) (h : l ≠ []) (f : α → Rat) :
    ∃ a, a ∈ l ∧ ∀ b, b ∈ l → f a ≤ f b := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl; exact ⟨a, by simp, by simp⟩
    · obtain ⟨b, hb, hm⟩ := ih hl
      by_cases hab : f a ≤ f b
      · refine ⟨a, by simp, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact Rat.le_refl
        · exact Rat.le_trans hab (hm c hc)
      · refine ⟨b, by simp [hb], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · grind
        · exact hm c hc

end RevPolytope
