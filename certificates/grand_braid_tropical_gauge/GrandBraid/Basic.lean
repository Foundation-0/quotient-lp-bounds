/-!
# Sums, products, hinges and integer powers over the rationals

Small list lemmas used everywhere else. Only the Lean core library is needed.
-/

namespace GrandBraid

/-- The sum of a list. -/
def total : List Rat → Rat
  | [] => 0
  | a :: l => a + total l

/-- The product of a list. -/
def prod : List Rat → Rat
  | [] => 1
  | a :: l => a * prod l

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (a : Rat) (l : List Rat) : total (a :: l) = a + total l := rfl
@[simp] theorem prod_nil : prod [] = 1 := rfl
@[simp] theorem prod_cons (a : Rat) (l : List Rat) : prod (a :: l) = a * prod l := rfl

theorem total_append (l r : List Rat) : total (l ++ r) = total l + total r := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem prod_append (l r : List Rat) : prod (l ++ r) = prod l * prod r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem total_perm {l r : List Rat} (h : l.Perm r) : total l = total r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem prod_perm {l r : List Rat} (h : l.Perm r) : prod l = prod r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem total_map_add {α : Type} (f g : α → Rat) (l : List α) :
    total (l.map fun a => f a + g a) = total (l.map f) + total (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem total_map_sub {α : Type} (f g : α → Rat) (l : List α) :
    total (l.map fun a => f a - g a) = total (l.map f) - total (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem total_map_mul_left {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    total (l.map fun a => c * f a) = c * total (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem total_map_const {α : Type} (c : Rat) (l : List α) :
    total (l.map fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem prod_map_mul {α : Type} (f g : α → Rat) (l : List α) :
    prod (l.map fun a => f a * g a) = prod (l.map f) * prod (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem prod_pos {l : List Rat} (h : ∀ a ∈ l, 0 < a) : 0 < prod l := by
  induction l with
  | nil => simp; decide
  | cons a l ih =>
    simp only [prod_cons]
    exact Rat.mul_pos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem total_nonneg {l : List Rat} (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ total l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [total_cons]; grind

theorem le_total {l : List Rat} (h : ∀ a ∈ l, 0 ≤ a) {a : Rat} (ha : a ∈ l) : a ≤ total l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hb := h b (by simp)
    have hl : 0 ≤ total l := total_nonneg fun c hc => h c (by simp [hc])
    simp only [total_cons]
    rcases List.mem_cons.mp ha with e | e
    · grind
    · have := ih (fun c hc => h c (by simp [hc])) e; grind

theorem lt_tri (a b : Rat) : a < b ∨ a = b ∨ b < a := by grind

theorem mul_self_pos {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  rcases lt_tri a 0 with l | l | l
  · have := Rat.mul_pos (show 0 < -a by grind) (show 0 < -a by grind); grind
  · exact absurd l h
  · exact Rat.mul_pos l l

/-! ## Hinges -/

/-- The positive part `max 0 z`. -/
def hinge (z : Rat) : Rat := if 0 ≤ z then z else 0

theorem hinge_eq_max (z : Rat) : hinge z = max 0 z := by unfold hinge; grind
theorem hinge_nonneg (z : Rat) : 0 ≤ hinge z := by unfold hinge; grind
theorem hinge_of_nonneg {z : Rat} (h : 0 ≤ z) : hinge z = z := by unfold hinge; grind
theorem hinge_of_nonpos {z : Rat} (h : z ≤ 0) : hinge z = 0 := by unfold hinge; grind
theorem hinge_sub_hinge_neg (z : Rat) : hinge z - hinge (-z) = z := by unfold hinge; grind

/-! ## Integer powers of a base above one -/

theorem zpow_pos {q : Rat} (hq : 1 < q) (z : Int) : 0 < q ^ z := Rat.zpow_pos (by grind)

theorem zpow_add {q : Rat} (hq : 1 < q) (a b : Int) : q ^ (a + b) = q ^ a * q ^ b :=
  Rat.zpow_add (by grind) a b

theorem zpow_neg_mul {q : Rat} (hq : 1 < q) (a : Int) : q ^ a * q ^ (-a) = 1 := by
  rw [← zpow_add hq, Int.add_right_neg, Rat.zpow_zero]

theorem zpow_nat {q : Rat} (n : Nat) : q ^ (n : Int) = q ^ n := Rat.zpow_natCast q n

theorem one_le_pow {q : Rat} (hq : 1 ≤ q) (n : Nat) : 1 ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ q ^ n by grind)
    grind

theorem one_le_zpow {q : Rat} (hq : 1 < q) {z : Int} (hz : 0 ≤ z) : 1 ≤ q ^ z := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  rw [zpow_nat]; exact one_le_pow (by grind) n

theorem base_le_zpow {q : Rat} (hq : 1 < q) {z : Int} (hz : 1 ≤ z) : q ≤ q ^ z := by
  have h := one_le_zpow hq (z := z - 1) (by omega)
  have e : z = (z - 1) + 1 := by omega
  rw [e, zpow_add hq, Rat.zpow_one]
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ q by grind)
  grind

theorem zpow_le_zpow {q : Rat} (hq : 1 < q) {a b : Int} (h : a ≤ b) : q ^ a ≤ q ^ b := by
  have h1 := one_le_zpow hq (z := b - a) (by omega)
  have e : b = a + (b - a) := by omega
  rw [e, zpow_add hq]
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (zpow_pos hq a))
  grind

theorem zpow_lt_zpow {q : Rat} (hq : 1 < q) {a b : Int} (h : a < b) : q ^ a < q ^ b := by
  have h1 := base_le_zpow hq (z := b - a) (by omega)
  have e : b = a + (b - a) := by omega
  rw [e, zpow_add hq]
  have := Rat.mul_lt_mul_of_pos_left (show 1 < q ^ (b - a) by grind) (zpow_pos hq a)
  grind

theorem zpow_inj {q : Rat} (hq : 1 < q) {a b : Int} (h : q ^ a = q ^ b) : a = b := by
  rcases Int.lt_trichotomy a b with l | l | l
  · have := zpow_lt_zpow hq l; grind
  · exact l
  · have := zpow_lt_zpow hq l; grind

/-- Bernoulli's inequality. -/
theorem bernoulli {q : Rat} (hq : 1 ≤ q) (n : Nat) : 1 + (n : Rat) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ q by grind)
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ n from Rat.natCast_nonneg)
      (show 0 ≤ q - 1 by grind)) (show 0 ≤ q - 1 by grind)
    have e : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [e]; grind

/-- Every rational lies below some natural number. -/
theorem exists_nat_gt (r : Rat) : ∃ n : Nat, r < n := by
  refine ⟨(r.floor + 1).toNat, ?_⟩
  have h := Rat.lt_floor_add_one r
  have h2 : r.floor + 1 ≤ ((r.floor + 1).toNat : Int) := by omega
  have h3 : ((r.floor + 1 : Int) : Rat) ≤ (((r.floor + 1).toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h2
  exact Std.lt_of_lt_of_le h h3

/-- Powers of a base above one are unbounded. -/
theorem exists_pow_gt {q : Rat} (hq : 1 < q) (r : Rat) : ∃ n : Nat, r < q ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (q - 1))
  refine ⟨n, ?_⟩
  have h := bernoulli (Rat.le_of_lt hq) n
  have h2 := (Rat.div_lt_iff (show 0 < q - 1 by grind)).mp hn
  grind

end GrandBraid
