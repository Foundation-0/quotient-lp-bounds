import Init

/-!
Finite algebra for spherical design certificates. All ordered calculations
work over an ordered field, in particular over Rat. The character arguments
also work over fields without an order.
-/

namespace SphericalDesignsCert
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K I : Type}

def total [Field K] (v : I → K) : List I → K
  | [] => 0
  | i :: is => v i + total v is

section Sums
variable [Field K]

theorem total_add (x y : I → K) (is : List I) :
    total (fun i => x i + y i) is = total x is + total y is := by
  induction is with
  | nil => simp only [total, Semiring.add_zero]
  | cons _ _ ih => simp only [total, ih]; grind

theorem total_sub (x y : I → K) (is : List I) :
    total (fun i => x i - y i) is = total x is - total y is := by
  induction is with
  | nil => simp only [total]; grind
  | cons _ _ ih => simp only [total, ih]; grind

theorem total_scale (a : K) (x : I → K) (is : List I) :
    total (fun i => a * x i) is = a * total x is := by
  induction is with
  | nil => simp only [total, Semiring.mul_zero]
  | cons _ _ ih => simp only [total, ih]; grind

theorem total_right (a : K) (x : I → K) (is : List I) :
    total (fun i => x i * a) is = total x is * a := by
  induction is with
  | nil => simp only [total, Semiring.zero_mul]
  | cons _ _ ih => simp only [total, ih]; grind

theorem total_const (a : K) (is : List I) :
    total (fun _ => a) is = (NatCast.natCast is.length : K) * a := by
  induction is with
  | nil => simp only [total, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
  | cons _ _ ih => simp only [total, List.length_cons, Semiring.natCast_succ, ih]; grind

theorem total_swap (f : I → I → K) (is js : List I) :
    total (fun i => total (f i) js) is =
      total (fun j => total (fun i => f i j) is) js := by
  induction is with
  | nil => simp only [total, total_const, Semiring.mul_zero]
  | cons _ _ ih => simp only [total, ih, total_add]

end Sums

section OrderedSums
variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_le {x y : I → K} (is : List I) (h : ∀ i ∈ is, x i ≤ y i) :
    total x is ≤ total y is := by
  induction is with
  | nil => exact le_refl _
  | cons i is ih =>
    have hi := h i (by simp)
    have his := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem total_nonneg {x : I → K} (is : List I) (h : ∀ i ∈ is, 0 ≤ x i) :
    0 ≤ total x is := by
  have H := total_le (x := fun _ => (0 : K)) is h
  simpa only [total_const, Semiring.mul_zero] using H

end OrderedSums

namespace Krawczyk

variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable [DecidableLE K] {n : Nat}

abbrev Vec (n : Nat) (K : Type) := Fin n → K
abbrev Mat (n : Nat) (K : Type) := Fin n → Fin n → K

def mag (x : K) : K := if 0 ≤ x then x else -x

theorem mag_nonneg (x : K) : 0 ≤ mag x := by unfold mag; split <;> grind

theorem mag_triangle (x y : K) : mag (x + y) ≤ mag x + mag y := by
  unfold mag
  split <;> split <;> split <;> grind

theorem mag_neg (x : K) : mag (-x) = mag x := by
  unfold mag
  split <;> split <;> grind

theorem mag_mul (x y : K) : mag (x * y) = mag x * mag y := by
  have h := @OrderedRing.mul_nonneg K _ _ _ _ _ _ x y
  have h' := @OrderedRing.mul_nonneg_of_nonpos_of_nonpos K _ _ _ _ _ _ x y
  have hx := @OrderedRing.mul_nonpos_of_nonneg_of_nonpos K _ _ _ _ _ _ x y
  have hy := @OrderedRing.mul_nonpos_of_nonpos_of_nonneg K _ _ _ _ _ _ x y
  unfold mag
  split <;> split <;> split <;> grind

def peak (v : I → K) : List I → K
  | [] => 0
  | i :: is => if v i ≤ peak v is then peak v is else v i

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem peak_le (v : I → K) (is : List I) {b : K} (hb : 0 ≤ b)
    (h : ∀ i ∈ is, v i ≤ b) : peak v is ≤ b := by
  induction is with
  | nil => exact hb
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [peak]
    split <;> assumption

theorem peak_nonneg (v : I → K) (is : List I) : 0 ≤ peak v is := by
  induction is with
  | nil => exact le_refl _
  | cons _ _ _ => rw [peak]; split <;> grind

theorem le_peak (v : I → K) (is : List I) {i : I} (h : i ∈ is) : v i ≤ peak v is := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl | ht
    · split <;> grind
    · have := ih ht
      split <;> grind

theorem mag_total (x : I → K) (is : List I) :
    mag (total x is) ≤ total (fun i => mag (x i)) is := by
  induction is with
  | nil => simp only [total, mag, le_refl, ite_true]
  | cons i is ih =>
    simp only [total]
    have := mag_triangle (x i) (total x is)
    grind

def norm (x : Vec n K) := peak (fun i => mag (x i)) (List.finRange n)
def rowsum (A : Mat n K) (i : Fin n) := total (fun j => mag (A i j)) (List.finRange n)
def op (A : Mat n K) := peak (rowsum A) (List.finRange n)
def mv (A : Mat n K) (x : Vec n K) (i : Fin n) :=
  total (fun j => A i j * x j) (List.finRange n)
def mm (A B : Mat n K) (i j : Fin n) :=
  total (fun k => A i k * B k j) (List.finRange n)

theorem norm_nonneg (x : Vec n K) : 0 ≤ norm x := peak_nonneg _ _
theorem op_nonneg (A : Mat n K) : 0 ≤ op A := peak_nonneg _ _
theorem mag_le_norm (x : Vec n K) (i : Fin n) : mag (x i) ≤ norm x :=
  le_peak (fun j => mag (x j)) _ (List.mem_finRange i)
theorem rowsum_le (A : Mat n K) (i : Fin n) : rowsum A i ≤ op A :=
  le_peak (rowsum A) _ (List.mem_finRange i)

theorem norm_triangle (x y : Vec n K) :
    norm (fun i => x i + y i) ≤ norm x + norm y := by
  apply peak_le _ _ (by have := norm_nonneg x; have := norm_nonneg y; grind)
  intro i _
  have hx := mag_le_norm x i
  have hy := mag_le_norm y i
  have := mag_triangle (x i) (y i)
  grind

theorem op_triangle (A B : Mat n K) :
    op (fun i j => A i j + B i j) ≤ op A + op B := by
  apply peak_le _ _ (by have := op_nonneg A; have := op_nonneg B; grind)
  intro i _
  have h := total_le (x := fun j => mag (A i j + B i j))
    (y := fun j => mag (A i j) + mag (B i j))
    (List.finRange n) (fun _ _ => mag_triangle _ _)
  rw [total_add] at h
  have ha := rowsum_le A i
  have hb := rowsum_le B i
  unfold rowsum at *
  grind

theorem mv_bound (A : Mat n K) (x : Vec n K) :
    norm (mv A x) ≤ op A * norm x := by
  apply peak_le _ _ (OrderedRing.mul_nonneg (op_nonneg A) (norm_nonneg x))
  intro i _
  apply le_trans (mag_total (fun j => A i j * x j) _)
  apply le_trans _ (OrderedRing.mul_le_mul_of_nonneg_right (rowsum_le A i) (norm_nonneg x))
  unfold rowsum
  rw [← total_right]
  apply total_le
  intro j _
  rw [mag_mul]
  exact OrderedRing.mul_le_mul_of_nonneg_left (mag_le_norm x j) (mag_nonneg _)

theorem mm_bound (A B : Mat n K) : op (mm A B) ≤ op A * op B := by
  apply peak_le _ _ (OrderedRing.mul_nonneg (op_nonneg A) (op_nonneg B))
  intro i _
  let ix := List.finRange n
  apply le_trans (b := total (fun j => total (fun k => mag (A i k * B k j)) ix) ix)
  · exact total_le ix (fun j _ => mag_total (fun k => A i k * B k j) ix)
  rw [total_swap (fun j k => mag (A i k * B k j))]
  apply le_trans _ (OrderedRing.mul_le_mul_of_nonneg_right (rowsum_le A i) (op_nonneg B))
  unfold rowsum
  rw [← total_right]
  apply total_le
  intro k _
  simp only [mag_mul, total_scale]
  exact OrderedRing.mul_le_mul_of_nonneg_left (rowsum_le B k) (mag_nonneg _)

def defect (R J : Mat n K) (i j : Fin n) :=
  (if i = j then 1 else 0) - mm R J i j

def factor (R J : Mat n K) (δ : K) := op (defect R J) + op R * δ

theorem perturbation (R J E : Mat n K) {δ : K} (hE : op E ≤ δ) :
    op (defect R (fun i j => J i j + E i j)) ≤ factor R J δ := by
  have splitDefect :
      defect R (fun i j => J i j + E i j) =
        (fun i j => defect R J i j + -(mm R E i j)) := by
    funext i j
    simp only [defect, mm, Semiring.left_distrib, total_add]
    grind
  rw [splitDefect]
  apply le_trans (op_triangle (defect R J) (fun i j => -mm R E i j))
  have hneg : op (fun i j => -mm R E i j) = op (mm R E) := by
    unfold op
    congr 1
    funext i
    simp only [rowsum, mag_neg]
  rw [hneg]
  have ht := le_trans (mm_bound R E) (OrderedRing.mul_le_mul_of_nonneg_left hE (op_nonneg R))
  unfold factor
  grind

theorem strict_factor {η q r : K} (hr : 0 < r) (hη : 0 ≤ η)
    (h : η + q * r < r) : q < 1 := by
  by_cases hq : 1 ≤ q
  · have := OrderedRing.mul_le_mul_of_nonneg_right hq (le_of_lt hr)
    grind
  · grind

/-- Coordinates are offsets from the box center. The exact Jacobian
    or a slope matrix can be anywhere in the allowed perturbation. -/
def image (R J : Mat n K) (f v : Vec n K) (i : Fin n) :=
  -(mv R f i) + mv (defect R J) v i

theorem strict_inclusion (R J E : Mat n K) (f v : Vec n K) {δ r : K}
    (hE : op E ≤ δ) (hv : norm v ≤ r)
    (test : op R * norm f + factor R J δ * r < r) :
    norm (image R (fun i j => J i j + E i j) f v) < r := by
  let D := defect R (fun i j => J i j + E i j)
  apply lt_of_le_of_lt (norm_triangle (fun i => -mv R f i) (mv D v))
  have hneg : norm (fun i => -mv R f i) = norm (mv R f) := by
    simp only [norm, mag_neg]
  rw [hneg]
  have hD : op D ≤ factor R J δ := perturbation R J E hE
  have h1 := mv_bound R f
  have h2 := le_trans (mv_bound D v)
    (le_trans (OrderedRing.mul_le_mul_of_nonneg_left hv (op_nonneg D))
      (OrderedRing.mul_le_mul_of_nonneg_right hD (le_trans (norm_nonneg v) hv)))
  grind

def dist (x y : Vec n K) := norm (fun i => x i - y i)

theorem dist_separates (x y : Vec n K) (h : dist x y ≤ 0) : x = y := by
  funext i
  have hi : mag (x i - y i) ≤ 0 := le_trans (mag_le_norm (fun j => x j - y j) i) h
  unfold mag at hi
  split at hi <;> grind

/-- A uniform slope enclosure on a box implies a Lipschitz bound. -/
theorem slope_contraction (R J : Mat n K) (T : Vec n K → Vec n K) {δ r : K}
    (slope : ∀ x y, norm x ≤ r → norm y ≤ r → ∃ E : Mat n K, op E ≤ δ ∧
      (fun i => T x i - T y i) =
        mv (defect R (fun i j => J i j + E i j)) (fun j => x j - y j))
    (x y : Vec n K) (hx : norm x ≤ r) (hy : norm y ≤ r) :
    dist (T x) (T y) ≤ factor R J δ * dist x y := by
  obtain ⟨E,hE,he⟩ := slope x y hx hy
  unfold dist
  rw [he]
  exact le_trans (mv_bound _ _)
    (OrderedRing.mul_le_mul_of_nonneg_right (perturbation R J E hE) (norm_nonneg _))

theorem fixed_unique (T : Vec n K → Vec n K) {r α : K}
    (hα : α < 1) (lip : ∀ x y, norm x ≤ r → norm y ≤ r →
      dist (T x) (T y) ≤ α * dist x y)
    {x y : Vec n K} (hx : norm x ≤ r) (hy : norm y ≤ r)
    (fx : T x = x) (fy : T y = y) : x = y := by
  have h := lip x y hx hy
  rw [fx, fy] at h
  apply dist_separates
  by_cases hd : 0 < dist x y
  · have := OrderedRing.mul_lt_mul_of_pos_right hα hd
    grind
  · grind

/-- Integer test after clearing denominators. For scale S the numerator
    of the Lipschitz bound is A, and E bounds the scaled center defect.
    V and W bound the input and output distances to the center. -/
theorem scaled_step {S A E V W r : Nat}
    (test : E + A*r < S*r) (box : V ≤ r) (step : S*W ≤ E + A*V) :
    A < S ∧ W < r := by
  have hv := Nat.mul_le_mul_left A box
  have ha : A*r < S*r := by omega
  have hw : S*W < S*r := by omega
  exact ⟨Nat.lt_of_mul_lt_mul_right ha, Nat.lt_of_mul_lt_mul_left hw⟩

end Krawczyk

namespace Orbits
variable [Field K]

theorem append_sum (v : I → K) (is js : List I) :
    total v (is ++ js) = total v is + total v js := by
  induction is with
  | nil => simp only [List.nil_append, total]; grind
  | cons _ _ ih => simp only [List.cons_append, total, ih, Semiring.add_assoc]

theorem one_power (a : Nat) : (1 : K)^a = 1 := by
  induction a with
  | zero => exact Semiring.pow_zero _
  | succ _ ih => rw [Semiring.pow_succ, ih, Semiring.mul_one]

theorem power_mul (x : K) (a b : Nat) : (x^a)^b = x^(a*b) := by
  induction b with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ b ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]

theorem power_swap (x : K) (a b : Nat) : (x^a)^b = (x^b)^a := by
  rw [power_mul, power_mul, Nat.mul_comm]

theorem geometric (q : K) (m : Nat) :
    (q - 1) * total (fun j : Nat => q^j) (List.range m) = q^m - 1 := by
  induction m with
  | zero => simp only [List.range_zero, total, Semiring.pow_zero]; grind
  | succ m ih =>
    rw [List.range_succ, append_sum, Semiring.pow_succ]
    simp only [total]
    grind

/-- Primitive order in the coefficient field, for example in a cyclotomic field. -/
def Primitive (ζ : K) (m : Nat) := 0 < m ∧ ∀ k : Nat, ζ^k = 1 ↔ m ∣ k

theorem character_zero {ζ : K} {m k : Nat} (hζ : Primitive ζ m) (hk : ¬m ∣ k) :
    total (fun j : Nat => (ζ^k)^j) (List.range m) = 0 := by
  have hm := (hζ.2 m).mpr (Nat.dvd_refl _)
  have hn : ζ^k ≠ 1 := fun he => hk ((hζ.2 k).mp he)
  have hg := geometric (ζ^k) m
  rw [power_swap ζ k m, hm, one_power] at hg
  grind

/-- Unnormalized sum of an observable and its value at the opposite point. -/
def paired {d : Nat} (P : I → Fin d → K) (f : (Fin d → K) → K) (is : List I) :=
  total (fun i => f (P i) + f (fun j => -P i j)) is

def Homogeneous {d : Nat} (f : (Fin d → K) → K) (k : Nat) :=
  ∀ a : K, ∀ p : Fin d → K, f (fun j => a * p j) = a^k * f p

theorem odd_sign (s : Nat) : (-1 : K)^(2*s+1) = -1 := by
  have hs : (-1 : K)^2 = 1 := by grind
  rw [Semiring.pow_succ, ← power_mul, hs, one_power, Semiring.one_mul]

theorem odd_vanish {d s : Nat} (P : I → Fin d → K) (f : (Fin d → K) → K)
    (is : List I) (hf : Homogeneous f (2*s+1)) : paired P f is = 0 := by
  have opp (p : Fin d → K) : f (fun j => -p j) = -f p := by
    have h := hf (-1) p
    simp only [odd_sign, Ring.neg_mul, Semiring.one_mul] at h
    exact h
  unfold paired
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, opp (P i), ih]
    grind

/-- The 60 proper rotations of the icosahedron and their negatives.
    Any enumeration, including one with a point stabilizer, is allowed. -/
theorem ih_odd {s : Nat} (P : Fin 60 → Fin 3 → K) (f : (Fin 3 → K) → K)
    (hf : Homogeneous f (2*s+1)) : paired P f (List.finRange 60) = 0 :=
  odd_vanish P f _ hf

theorem cyclic_odd {m s : Nat} (P : Fin m → Fin 3 → K) (f : (Fin 3 → K) → K)
    (hf : Homogeneous f (2*s+1)) : paired P f (List.finRange m) = 0 :=
  odd_vanish P f _ hf

/-- Two circles of rotated points, one starting at (w,z) and the other at
    its negative. In reduced complex coordinates a mode is w^k z^r. -/
def mode (m k r : Nat) (ζ w z : K) :=
  total (fun j : Nat => (ζ^j * w)^k * z^r + (-(ζ^j * w))^k * (-z)^r) (List.range m)

theorem circle_zero {ζ : K} {m k : Nat} (hζ : Primitive ζ m) (hk : ¬m ∣ k)
    (w z : K) (r : Nat) :
    total (fun j : Nat => (ζ^j * w)^k * z^r) (List.range m) = 0 := by
  have h (j : Nat) : (ζ^j * w)^k * z^r = (ζ^k)^j * (w^k * z^r) := by
    rw [CommSemiring.mul_pow, power_swap ζ j k, Semiring.mul_assoc]
  simp only [h, total_right, character_zero hζ hk, Semiring.zero_mul]

theorem cyclic_nonmultiple {ζ : K} {m k : Nat} (hζ : Primitive ζ m) (hk : ¬m ∣ k)
    (w z : K) (r : Nat) : mode m k r ζ w z = 0 := by
  have h (j : Nat) : -(ζ^j * w) = ζ^j * (-w) := (Ring.mul_neg _ _).symm
  unfold mode
  rw [total_add]
  simp only [h, circle_zero hζ hk, Semiring.add_zero]

/-- Right cosets of the order-five axial rotation subgroup in the 60 rotations. -/
theorem ih_nonmultiple {ζ : K} {k : Nat} (hζ : Primitive ζ 5) (hk : ¬5 ∣ k)
    (w z : Fin 12 → K) (r : Nat) :
    total (fun i => mode 5 k r ζ (w i) (z i)) (List.finRange 12) = 0 := by
  simp only [cyclic_nonmultiple hζ hk, total_const, Semiring.mul_zero]

/-- The inverse rotation also has primitive order m. -/
theorem inverse_primitive {ζ ξ : K} {m : Nat} (hζ : Primitive ζ m)
    (h : ζ*ξ = 1) : Primitive ξ m := by
  refine ⟨hζ.1, fun k => ?_⟩
  have hu : ζ^k * ξ^k = 1 := by
    rw [← CommSemiring.mul_pow, h, one_power]
  rw [← hζ.2 k]
  grind

theorem phase_index {ζ ξ : K} {m p q : Nat}
    (hζ : Primitive ζ m) (hu : ζ*ξ = 1) (hle : q ≤ p) (he : ζ^p = ζ^q) :
    p % m = q % m := by
  have hc : ζ^q * ξ^q = 1 := by
    rw [← CommSemiring.mul_pow, hu, one_power]
  have ht : ζ^(p-q) * ζ^q = ζ^q := by
    rw [← Semiring.pow_add, Nat.sub_add_cancel hle, he]
  have hr : ζ^(p-q) = 1 := by grind
  have hz := Nat.dvd_iff_mod_eq_zero.mp ((hζ.2 (p-q)).mp hr)
  calc
    p % m = (p-q+q) % m := by rw [Nat.sub_add_cancel hle]
    _ = q % m := by rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]

/-- The full monomial w^p times conjugate(w)^q times z^r on a circle.
    For a geometric orbit v is conjugate(w) and ξ is conjugate(ζ). -/
def mixed (m p q r : Nat) (ζ ξ w v z : K) :=
  total (fun j : Nat => (ζ^j * w)^p * (ξ^j * v)^q * z^r) (List.range m)

theorem mixed_zero {ζ ξ : K} {m p q : Nat} (hζ : Primitive ζ m)
    (hu : ζ*ξ = 1) (hmode : p % m ≠ q % m) (w v z : K) (r : Nat) :
    mixed m p q r ζ ξ w v z = 0 := by
  have hξ := inverse_primitive hζ hu
  have hm := (hζ.2 m).mpr (Nat.dvd_refl _)
  have hn := (hξ.2 m).mpr (Nat.dvd_refl _)
  have hpow : (ζ^p * ξ^q)^m = 1 := by
    rw [CommSemiring.mul_pow, power_swap ζ p m, power_swap ξ q m,
        hm, hn, one_power, one_power, Semiring.one_mul]
  have hc : ζ^q * ξ^q = 1 := by
    rw [← CommSemiring.mul_pow, hu, one_power]
  have hne : ζ^p * ξ^q ≠ 1 := by
    intro h
    have he : ζ^p = ζ^q := by grind
    apply hmode
    rcases Nat.le_total q p with hl | hl
    · exact phase_index hζ hu hl he
    · exact (phase_index hζ hu hl he.symm).symm
  have hg := geometric (ζ^p * ξ^q) m
  have hs : total (fun j : Nat => (ζ^p * ξ^q)^j) (List.range m) = 0 := by grind
  have hf (j : Nat) : (ζ^j * w)^p * (ξ^j * v)^q * z^r =
      (ζ^p * ξ^q)^j * (w^p * v^q * z^r) := by
    rw [CommSemiring.mul_pow, CommSemiring.mul_pow, CommSemiring.mul_pow (ζ^p) (ξ^q),
        power_swap ζ j p, power_swap ξ j q]
    grind
  unfold mixed
  simp only [hf, total_right, hs, Semiring.zero_mul]

theorem paired_mixed_zero {ζ ξ : K} {m p q : Nat} (hζ : Primitive ζ m)
    (hu : ζ*ξ = 1) (hmode : p % m ≠ q % m) (w v z : K) (r : Nat) :
    mixed m p q r ζ ξ w v z + mixed m p q r ζ ξ (-w) (-v) (-z) = 0 := by
  rw [mixed_zero hζ hu hmode, mixed_zero hζ hu hmode, Semiring.add_zero]

end Orbits

namespace Delsarte

/- For a fixed point of the design let L list its inner products with
   all the points, including itself. The moment assumptions are the
   projected sphere moments, with all denominators cleared. -/

variable [Field K]

def N (L : List K) : K := NatCast.natCast L.length
def M (L : List K) (j : Nat) := total (fun x => x^j) L

structure Moments2 (d : K) (L : List K) : Prop where
  first : M L 1 = 0
  second : d * M L 2 = N L

structure Moments3 (d : K) (L : List K) : Prop extends Moments2 d L where
  third : M L 3 = 0

structure Moments4 (d : K) (L : List K) : Prop extends Moments3 d L where
  fourth : d * (d + 2) * M L 4 = 3 * N L

structure Moments5 (d : K) (L : List K) : Prop extends Moments4 d L where
  fifth : M L 5 = 0

def F2 (d x : K) := (1 + d*x)^2
def F3 (x : K) := (1 + x)*x^2
def F4 (d x : K) := ((d+2)*x^2 + 2*x - 1)^2
def F5 (d x : K) := (1+x)*((d+2)*x^2 - 1)^2

theorem identity2 {d : K} {L : List K} (h : Moments2 d L) :
    total (F2 d) L = (d+1)*N L := by
  have hf : F2 d = fun x => 1 + (2*d)*x^1 + d^2*x^2 := by
    funext x
    unfold F2
    grind
  have h1 := h.first
  have h2 := h.second
  unfold M N at *
  rw [hf]
  simp only [total_add, total_scale, total_const]
  grind

theorem identity3 {d : K} {L : List K} (h : Moments3 d L) :
    d * total F3 L = N L := by
  have hf : F3 = fun x : K => x^2 + x^3 := by
    funext x
    unfold F3
    grind
  have h2 := h.second
  have h3 := h.third
  unfold M at *
  rw [hf, total_add]
  grind

theorem identity4 {d : K} {L : List K} (h : Moments4 d L) :
    d * total (F4 d) L = 2*(d+3)*N L := by
  have hf : F4 d = fun x => (d+2)^2*x^4 + (4*(d+2))*x^3 -
      (2*d)*x^2 - 4*x^1 + 1 := by
    funext x
    unfold F4
    grind
  have h1 := h.first
  have h2 := h.second
  have h3 := h.third
  have h4 := h.fourth
  unfold M N at *
  rw [hf]
  simp only [total_add, total_sub, total_scale, total_const]
  grind

theorem identity5 {d : K} {L : List K} (h : Moments5 d L) :
    d * total (F5 d) L = 2*(d+1)*N L := by
  have hf : F5 d = fun x => (d+2)^2*x^5 + (d+2)^2*x^4 -
      (2*(d+2))*x^3 - (2*(d+2))*x^2 + x^1 + 1 := by
    funext x
    unfold F5
    grind
  have h1 := h.first
  have h2 := h.second
  have h3 := h.third
  have h4 := h.fourth
  have h5 := h.fifth
  unfold M N at *
  rw [hf]
  simp only [total_add, total_sub, total_scale, total_const]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem diagonal (f : K → K) {L : List K} (one : 1 ∈ L)
    (pos : ∀ x ∈ L, 0 ≤ f x) : f 1 ≤ total f L := by
  induction L with
  | nil => simp at one
  | cons x xs ih =>
    have hp := pos x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ f y := fun y hy => pos y (by simp [hy])
    rw [total]
    rcases List.mem_cons.mp one with he | hm
    · have := total_nonneg xs ht
      grind
    · have := ih hm ht
      grind

theorem cancel_positive {a b c : K} (ha : 0 < a) (h : a*b ≤ a*c) : b ≤ c := by
  by_cases hc : c < b
  · have := OrderedRing.mul_lt_mul_of_pos_left hc ha
    grind
  · grind

theorem bound2 {d : K} {L : List K} (hd : 0 < d) (one : 1 ∈ L) (h : Moments2 d L) :
    d+1 ≤ N L := by
  have hp := diagonal (F2 d) one (fun _ _ => OrderedRing.sq_nonneg)
  rw [identity2 h] at hp
  apply cancel_positive (a := d+1) (by grind)
  unfold F2 at hp
  grind

theorem bound3 {d : K} {L : List K} (hd : 0 < d) (one : 1 ∈ L)
    (domain : ∀ x ∈ L, -1 ≤ x) (h : Moments3 d L) : 2*d ≤ N L := by
  have hp := diagonal F3 one (fun x hx =>
    OrderedRing.mul_nonneg (by have := domain x hx; grind) OrderedRing.sq_nonneg)
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hp (le_of_lt hd)
  rw [identity3 h] at hw
  unfold F3 at hw
  grind

theorem bound4 {d : K} {L : List K} (hd : 0 < d) (one : 1 ∈ L) (h : Moments4 d L) :
    d*(d+3) ≤ 2*N L := by
  have hp := diagonal (F4 d) one (fun _ _ => OrderedRing.sq_nonneg)
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hp (le_of_lt hd)
  rw [identity4 h] at hw
  apply cancel_positive (a := d+3) (by grind)
  unfold F4 at hw
  grind

theorem bound5 {d : K} {L : List K} (hd : 0 < d) (one : 1 ∈ L)
    (domain : ∀ x ∈ L, -1 ≤ x) (h : Moments5 d L) : d*(d+1) ≤ N L := by
  have hp := diagonal (F5 d) one (fun x hx =>
    OrderedRing.mul_nonneg (by have := domain x hx; grind) OrderedRing.sq_nonneg)
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hp (le_of_lt hd)
  rw [identity5 h] at hw
  apply cancel_positive (a := 2*(d+1)) (by grind)
  unfold F5 at hw
  grind

end Delsarte

end SphericalDesignsCert
