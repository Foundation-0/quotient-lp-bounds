/-!
# Finite sums of rationals

Sums over `Fin n` with the usual rules. Nothing outside the core library is needed.
-/

namespace PsdCorrCompletion

/-- The sum of `f` over `Fin n`. -/
def fsum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- `∑ i, f i` is the sum of `f` over all of `Fin n`. -/
syntax "∑ " ident (" : " term)? ", " term:67 : term

macro_rules
  | `(∑ $x:ident, $b) => `(fsum fun $x => $b)
  | `(∑ $x:ident : $t, $b) => `(fsum fun $x : $t => $b)

variable {m n : Nat}

@[simp] theorem fsum_zero (f : Fin 0 → Rat) : fsum f = 0 := rfl

theorem fsum_succ (f : Fin (n + 1) → Rat) :
    fsum f = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := rfl

theorem fsum_congr {f g : Fin n → Rat} (h : ∀ i, f i = g i) : fsum f = fsum g :=
  congrArg fsum (funext h)

theorem fsum_const_zero : (∑ _i : Fin n, 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, ih]; grind

theorem fsum_add (f g : Fin n → Rat) : (∑ i, (f i + g i)) = fsum f + fsum g := by
  induction n with
  | zero => simp only [fsum_zero]; grind
  | succ n ih => simp only [fsum_succ, ih]; grind

theorem fsum_mul_left (c : Rat) (f : Fin n → Rat) : (∑ i, (c * f i)) = c * fsum f := by
  induction n with
  | zero => simp only [fsum_zero]; grind
  | succ n ih => simp only [fsum_succ, ih]; grind

theorem fsum_mul_right (c : Rat) (f : Fin n → Rat) : (∑ i, (f i * c)) = fsum f * c := by
  induction n with
  | zero => simp only [fsum_zero]; grind
  | succ n ih => simp only [fsum_succ, ih]; grind

theorem fsum_comm (f : Fin m → Fin n → Rat) :
    (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := by
  induction m with
  | zero => simp only [fsum_zero, fsum_const_zero]
  | succ m ih => simp only [fsum_succ, ih, fsum_add]

theorem fsum_nonneg {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  induction n with
  | zero => simp only [fsum_zero]; grind
  | succ n ih =>
    have h1 := ih fun i => h i.castSucc
    have h2 := h (Fin.last n)
    rw [fsum_succ]; grind

/-- A sum over `Fin (m + n)` splits into its first `m` and last `n` terms. -/
theorem fsum_split (f : Fin (m + n) → Rat) :
    fsum f = (∑ i : Fin m, f (Fin.castAdd n i)) + ∑ j : Fin n, f (Fin.natAdd m j) := by
  induction n with
  | zero =>
    simp only [fsum_zero]
    have : fsum f = ∑ i : Fin m, f (Fin.castAdd 0 i) := rfl
    rw [this]; grind
  | succ n ih =>
    have h : fsum f = fsum (fun i : Fin (m + n) => f i.castSucc) + f (Fin.last (m + n)) := rfl
    rw [h, ih, fsum_succ (fun j => f (Fin.natAdd m j))]
    have h1 : (∑ i : Fin m, f (Fin.castAdd n i).castSucc) = ∑ i : Fin m, f (Fin.castAdd (n + 1) i) :=
      rfl
    have h2 : (∑ j : Fin n, f (Fin.natAdd m j).castSucc) = ∑ j : Fin n, f (Fin.natAdd m j.castSucc) :=
      rfl
    have h3 : f (Fin.last (m + n)) = f (Fin.natAdd m (Fin.last n)) := rfl
    rw [h1, h2, h3]; grind

theorem fsum_three (f : Fin 3 → Rat) : fsum f = f 0 + f 1 + f 2 := by
  have : fsum f = 0 + f 0 + f 1 + f 2 := rfl
  rw [this]; grind

theorem fsum_four (f : Fin 4 → Rat) : fsum f = f 0 + f 1 + f 2 + f 3 := by
  have : fsum f = 0 + f 0 + f 1 + f 2 + f 3 := rfl
  rw [this]; grind

theorem fsum_five (f : Fin 5 → Rat) : fsum f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have : fsum f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 := rfl
  rw [this]; grind

/-! ## Case analysis on small index sets -/

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2
theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
theorem fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
theorem fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5

@[simp] theorem val_three_four : ((3 : Fin 4) : Nat) = 3 := rfl
@[simp] theorem val_three_five : ((3 : Fin 5) : Nat) = 3 := rfl
@[simp] theorem val_four_five : ((4 : Fin 5) : Nat) = 4 := rfl

/-! ## Squares -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -x := by grind
    have h2 := Rat.mul_nonneg h1 h1
    grind

theorem sq_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := fun h0 => (Rat.mul_eq_zero.1 h0).elim h h
  grind

theorem sq_le_sq {x y : Rat} (h0 : 0 ≤ x) (h : x ≤ y) : x * x ≤ y * y := by
  have h1 := Rat.mul_nonneg h0 (show (0 : Rat) ≤ y - x by grind)
  have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ y by grind) (show (0 : Rat) ≤ y - x by grind)
  grind

/-- A quadratic `a t² + 2 b t s + c s²` that is never negative has `b² ≤ a c`. -/
theorem discriminant {a b c : Rat}
    (h : ∀ t s : Rat, 0 ≤ t * t * a + 2 * (t * s) * b + s * s * c) : b * b ≤ a * c := by
  have ha : 0 ≤ a := by have := h 1 0; grind
  by_cases h0 : a = 0
  · subst h0
    have h1 := h (-(c + 1)) b
    have h2 := h (-(c + 1) / 2) b
    have h3 := sq_nonneg b
    have h4 : 0 ≤ c := by have := h 0 1; grind
    have h5 := Rat.mul_nonneg h3 h4
    grind
  · have h1 := h (-b) a
    have h2 : 0 ≤ a * (a * c - b * b) := by grind
    apply Classical.byContradiction
    intro h3
    have h4 := Rat.mul_pos (show 0 < a by grind) (show 0 < b * b - a * c by grind)
    grind

/-- Cauchy-Schwarz for finite rational sums. -/
theorem fsum_cauchy_schwarz (f g : Fin n → Rat) :
    (∑ i, (f i * g i)) * (∑ i, (f i * g i)) ≤ (∑ i, (f i * f i)) * ∑ i, (g i * g i) := by
  apply discriminant
  intro t s
  have h := fsum_nonneg (f := fun i => (t * f i + s * g i) * (t * f i + s * g i))
    fun i => sq_nonneg _
  have e : (∑ i, ((t * f i + s * g i) * (t * f i + s * g i))) =
      t * t * (∑ i, (f i * f i)) + 2 * (t * s) * (∑ i, (f i * g i)) + s * s * ∑ i, (g i * g i) := by
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_mul_left, ← fsum_add, ← fsum_add]
    exact fsum_congr fun i => by grind
  rwa [e] at h

end PsdCorrCompletion
