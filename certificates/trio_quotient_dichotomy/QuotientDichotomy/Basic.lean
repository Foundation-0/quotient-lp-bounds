/-
Exact arithmetic used by the other files: ordered-field facts, finite sums over `Fin n`,
dot products and squared distances. Everything holds in every linearly ordered field, so in
particular in `Rat`. No square root appears anywhere.
-/
namespace QuotientDichotomy
open Lean.Grind

attribute [scoped instance] Semiring.natCast

section Field
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

theorem mul_pos' {a b : K} (h : 0 < a) (g : 0 < b) : 0 < a * b := OrderedRing.mul_pos h g

theorem mul_nn {a b : K} (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg h g

theorem sq_nn (a : K) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0 : K)) (b := a) with h | h
  · exact mul_nn h h
  · have := mul_nn (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem mul_le_mul_l {a b c : K} (h : 0 ≤ c) (g : a ≤ b) : c * a ≤ c * b := by
  have := mul_nn h (show 0 ≤ b - a by grind)
  grind

theorem le_of_mul_le {a b c : K} (h : 0 < c) (g : c * a ≤ c * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := mul_pos' h (show 0 < a - b by grind)
  grind

theorem one_pos : (0 : K) < 1 := OrderedRing.zero_lt_one

theorem cast_succ (n : Nat) : ((n + 1 : Nat) : K) = (n : K) + 1 := Semiring.natCast_succ n

theorem cast_zero : ((0 : Nat) : K) = 0 := Semiring.natCast_zero

theorem cast_nn (n : Nat) : (0 : K) ≤ (n : K) := by
  induction n with
  | zero => rw [cast_zero]; grind
  | succ n ih => rw [cast_succ]; grind [one_pos (K := K)]

theorem cast_pos {n : Nat} (h : 0 < n) : (0 : K) < (n : K) := by
  cases n with
  | zero => omega
  | succ n => rw [cast_succ]; have := cast_nn (K := K) n; have := one_pos (K := K); grind

theorem cast_add (m n : Nat) : ((m + n : Nat) : K) = (m : K) + n := Semiring.natCast_add m n

theorem cast_mul (m n : Nat) : ((m * n : Nat) : K) = (m : K) * n := Semiring.natCast_mul m n

theorem cast_le {m n : Nat} (h : m ≤ n) : (m : K) ≤ (n : K) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := cast_nn (K := K) k
  rw [cast_add]; grind

theorem inv_pos' {a : K} (h : 0 < a) : 0 < a⁻¹ := by
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rcases Std.le_total (a := (0 : K)) (b := a⁻¹) with h2 | h2
  · grind
  · have := mul_nn (a := a) (b := -a⁻¹) (by grind) (by grind)
    grind

theorem div_pos' {a b : K} (h : 0 < a) (g : 0 < b) : 0 < a / b := by
  have := mul_pos' h (inv_pos' g)
  grind

theorem div_nn {a b : K} (h : 0 ≤ a) (g : 0 < b) : 0 ≤ a / b := by
  have := mul_nn h (Std.le_of_lt (inv_pos' g))
  grind

theorem pow_zero' (a : K) : a ^ 0 = 1 := Semiring.pow_zero a
theorem pow_succ' (a : K) (n : Nat) : a ^ (n + 1) = a ^ n * a := Semiring.pow_succ a n

theorem pow_pos' {a : K} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [pow_zero']; exact one_pos
  | succ n ih => rw [pow_succ']; exact mul_pos' ih h

theorem pow_nn {a : K} (h : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [pow_zero']; exact Std.le_of_lt one_pos
  | succ n ih => rw [pow_succ']; exact mul_nn ih h

theorem pow_mono {a b : K} (h : 0 ≤ a) (g : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [pow_zero', pow_zero']; grind
  | succ n ih =>
    rw [pow_succ', pow_succ']
    have h1 := mul_le_mul_l h ih
    have h2 := mul_le_mul_l (pow_nn (Std.le_trans h g) n) g
    grind

theorem mul_pow' (a b : K) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero', pow_zero', pow_zero']; grind
  | succ n ih => rw [pow_succ', pow_succ', pow_succ', ih]; grind

theorem pow_add' (a : K) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero']; grind
  | succ n ih => rw [← Nat.add_assoc, pow_succ', pow_succ', ih]; grind

theorem pow_mul' (a : K) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero', pow_zero']
  | succ n ih => rw [Nat.mul_succ, pow_add', pow_succ', ih]

/-- On `[0, 1]` higher powers are smaller. -/
theorem pow_anti {a : K} (h : 0 ≤ a) (g : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => grind
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ']
    have h1 := mul_le_mul_l (pow_nn h (m + k)) g
    have := ih (Nat.le_add_right ..)
    grind

/-- A lower power of a small parameter cannot be bounded by a higher one. -/
theorem no_power_bound {A B : K} (hA : 0 < A) (hB : 0 ≤ B) {r s : Nat} (hrs : r < s)
    (h : ∀ t : K, 0 < t → t ≤ 1 → A * t ^ r ≤ B * t ^ s) : False := by
  have hAB : 0 < A + B := by grind
  have ht := div_pos' hA hAB
  have e : (A + B) * (A / (A + B)) = A := by grind
  generalize A / (A + B) = t at ht e
  have ht1 : t ≤ 1 := by
    apply le_of_mul_le hAB; rw [e]; grind
  have h0 := h t ht ht1
  have h1 := pow_anti (Std.le_of_lt ht) ht1 (show r + 1 ≤ s from hrs)
  have h2 := mul_le_mul_l hB h1
  rw [pow_succ'] at h2
  have h3 : t ^ r * A ≤ t ^ r * (B * t) := by grind
  have h4 := le_of_mul_le (pow_pos' ht r) h3
  have h5 := mul_pos' hA ht
  grind

/-- `|x| ≤ y` implies `x² ≤ y²`, with no absolute value. -/
theorem sq_le_of_abs {x y : K} (h1 : x ≤ y) (h2 : -y ≤ x) : x * x ≤ y * y := by
  have := mul_nn (a := y - x) (b := y + x) (by grind) (by grind)
  grind

/-! ### Finite sums -/

/-- The sum of `f 0, ..., f (n-1)`. -/
def fsum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => fsum (fun i => f i.castSucc) + f (Fin.last _)

theorem fsum_zero (n : Nat) : fsum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_add {n : Nat} (f g : Fin n → K) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul {n : Nat} (c : K) (f : Fin n → K) :
    fsum (fun i => c * f i) = c * fsum f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_sub {n : Nat} (f g : Fin n → K) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_const (n : Nat) (c : K) : fsum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp only [fsum]; rw [cast_zero]; grind
  | succ n ih => simp only [fsum, ih]; rw [cast_succ]; grind

theorem fsum_mono {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    have h1 := ih fun i => h i.castSucc
    have h2 := h (Fin.last n)
    simp only [fsum]; grind

theorem fsum_nn {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  have := fsum_mono h
  rwa [fsum_zero] at this

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  rw [funext h]

theorem le_fsum {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ fsum f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have h0 := fsum_nn fun i : Fin n => h i.castSucc
    have hl := h (Fin.last n)
    simp only [fsum]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · grind
    · have := ih (fun i => h i.castSucc) j
      grind

theorem fsum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    fsum (fun i => fsum fun j => f i j) = fsum (fun j => fsum fun i => f i j) := by
  induction m with
  | zero => simp only [fsum]; exact (fsum_zero n).symm
  | succ m ih => simp only [fsum, fsum_add, ih]

theorem fsum_eq_zero {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (hs : fsum f ≤ 0) (i : Fin n) :
    f i = 0 := by
  have := le_fsum h i
  have := h i
  grind

/-- If a nonnegative combination `∑ w h` with total weight `∑ w > 0` is at most `c`, some
index of positive weight satisfies `(∑ w) * h ≤ c`. -/
theorem exists_le_average {n : Nat} {w h : Fin n → K} (hw : ∀ i, 0 ≤ w i) (hs : 0 < fsum w)
    {c : K} (hc : fsum (fun i => w i * h i) ≤ c) : ∃ i, 0 < w i ∧ fsum w * h i ≤ c := by
  apply Classical.byContradiction
  intro hno
  have hterm : ∀ i, 0 ≤ w i * (fsum w * h i - c) := by
    intro i
    by_cases hi : 0 < w i
    · have : ¬ fsum w * h i ≤ c := fun h' => hno ⟨i, hi, h'⟩
      exact mul_nn (hw i) (by grind)
    · have : w i = 0 := by have := hw i; grind
      rw [this]; grind
  have htot : fsum (fun i => w i * (fsum w * h i - c)) ≤ 0 := by
    have e : fsum (fun i => w i * (fsum w * h i - c))
        = fsum w * fsum (fun i => w i * h i) - c * fsum w := by
      rw [← fsum_mul, ← fsum_mul, ← fsum_sub]
      exact fsum_congr fun i => by grind
    rw [e]
    have := mul_le_mul_l (Std.le_of_lt hs) hc
    grind
  have hz : ∀ i, w i = 0 := by
    intro i
    have h0 := fsum_eq_zero hterm htot i
    by_cases hi : 0 < w i
    · have h1 : ¬ fsum w * h i ≤ c := fun h' => hno ⟨i, hi, h'⟩
      have := mul_pos' hi (show 0 < fsum w * h i - c by grind)
      grind
    · have := hw i; grind
  have : fsum w = 0 := by rw [fsum_congr hz]; exact fsum_zero n
  grind

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_lower {n : Nat} (f : Fin n → K) :
    ∃ m : K, 0 < m ∧ ∀ i, 0 < f i → m ≤ f i := by
  induction n with
  | zero => exact ⟨1, one_pos, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih fun i => f i.castSucc
    by_cases hl : 0 < f (Fin.last n) ∧ f (Fin.last n) ≤ m
    · refine ⟨f (Fin.last n), hl.1, fun i => ?_⟩
      refine Fin.lastCases (fun _ => by grind) (fun j hj => ?_) i
      have := h j hj; grind
    · refine ⟨m, hm, fun i => ?_⟩
      refine Fin.lastCases (fun hp => ?_) (fun j hj => h j hj) i
      have : ¬ f (Fin.last n) ≤ m := fun h' => hl ⟨hp, h'⟩
      grind

/-! ### Vectors -/

/-- Dot product. -/
def dot {d : Nat} (x y : Fin d → K) : K := fsum fun k => x k * y k

/-- Squared length. -/
def nsq {d : Nat} (x : Fin d → K) : K := dot x x

/-- Squared distance. -/
def dist2 {d : Nat} (x y : Fin d → K) : K := fsum fun k => (x k - y k) * (x k - y k)

theorem dist2_nn {d : Nat} (x y : Fin d → K) : 0 ≤ dist2 x y := fsum_nn fun _ => sq_nn _

theorem nsq_nn {d : Nat} (x : Fin d → K) : 0 ≤ nsq x := fsum_nn fun _ => sq_nn _

theorem dist2_self {d : Nat} (x : Fin d → K) : dist2 x x = 0 := by
  unfold dist2
  rw [← fsum_zero d]
  exact fsum_congr fun k => by grind

theorem dist2_comm {d : Nat} (x y : Fin d → K) : dist2 x y = dist2 y x :=
  fsum_congr fun k => by grind

/-- Polarization. -/
theorem dist2_eq {d : Nat} (x y : Fin d → K) : dist2 x y = nsq x + nsq y - 2 * dot x y := by
  unfold dist2 nsq dot
  rw [← fsum_mul, ← fsum_add, ← fsum_sub]
  exact fsum_congr fun k => by grind

/-- Quantitative triangle inequality without square roots. -/
theorem dist2_step {d : Nat} (x y z : Fin d → K) (n : K) :
    n * dist2 x z ≤ (n + 1) * dist2 x y + n * (n + 1) * dist2 y z := by
  have h : 0 ≤ fsum fun k => ((x k - y k) - n * (y k - z k)) * ((x k - y k) - n * (y k - z k)) :=
    fsum_nn fun _ => sq_nn _
  have e : (fsum fun k => ((x k - y k) - n * (y k - z k)) * ((x k - y k) - n * (y k - z k)))
      = (n + 1) * dist2 x y + n * (n + 1) * dist2 y z - n * dist2 x z := by
    unfold dist2
    rw [← fsum_mul, ← fsum_mul, ← fsum_mul, ← fsum_add, ← fsum_sub]
    exact fsum_congr fun k => by grind
  grind

/-- One more step of a path: squared length budget `n * W` becomes `(n + 1) * (W + w)`. -/
theorem dist2_extend {d : Nat} {x y z : Fin d → K} {n : Nat} {W w : K} (hW : 0 ≤ W)
    (h1 : dist2 x y ≤ n * W) (h2 : dist2 y z ≤ w) (h0 : n = 0 → x = y) :
    dist2 x z ≤ ((n + 1 : Nat) : K) * (W + w) := by
  rw [cast_succ]
  by_cases hn : n = 0
  · rw [h0 hn, hn, cast_zero]; grind
  · have hp : (0 : K) < n := cast_pos (by omega)
    apply le_of_mul_le hp
    have a1 := dist2_step x y z (n : K)
    have a2 := mul_le_mul_l (c := (n : K) + 1) (by grind [one_pos (K := K)]) h1
    have a3 := mul_le_mul_l (c := (n : K) * (n + 1))
      (mul_nn (by grind) (by grind [one_pos (K := K)])) h2
    grind

/-- Cauchy-Schwarz in the only case needed: unit dot product. -/
theorem one_le_nsq_mul {d : Nat} {x y : Fin d → K} (h : dot x y = 1) : 1 ≤ nsq x * nsq y := by
  have key : ∀ t : K, 0 ≤ t * t * nsq x - 2 * t + nsq y := by
    intro t
    have h0 := dist2_nn (fun k => t * x k) y
    rw [dist2_eq] at h0
    have e1 : nsq (fun k => t * x k) = t * t * nsq x := by
      unfold nsq dot; rw [← fsum_mul]; exact fsum_congr fun k => by grind
    have e2 : dot (fun k => t * x k) y = t * dot x y := by
      unfold dot; rw [← fsum_mul]; exact fsum_congr fun k => by grind
    rw [e1, e2, h] at h0
    grind
  have hx := nsq_nn x
  have hy := nsq_nn y
  by_cases h0 : 0 < nsq y
  · have h1 := key (nsq y)
    have : 0 ≤ nsq y * (nsq x * nsq y - 1) := by grind
    have h2 := le_of_mul_le h0 (a := 0) (b := nsq x * nsq y - 1) (by grind)
    grind
  · have hy0 : nsq y = 0 := by grind
    have hp : 0 < nsq x + 1 := by grind [one_pos (K := K)]
    have h1 := key ((nsq x + 1)⁻¹)
    have e : (nsq x + 1) * (nsq x + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have ht := inv_pos' hp
    generalize (nsq x + 1)⁻¹ = t at h1 e ht
    rw [hy0] at h1
    have e2 : t * t * nsq x = t - t * t := by grind
    have := mul_pos' ht ht
    grind

end Field
end QuotientDichotomy
