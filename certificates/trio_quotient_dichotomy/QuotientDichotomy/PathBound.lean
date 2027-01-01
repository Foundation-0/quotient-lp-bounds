/-
Error bounds for completing a positive rank-one matrix from the cells of a mask.

Coordinates are normalized. The target is `M i j = u i * v j` with `a i = (u i)^2`,
`b j = (v j)^2`. A competitor `X = A Bᵀ` is described by `P i = A i / u i`, `Q j = B j / v j`,
so `X i j = u i * v j * dot (P i) (Q j)` and agreement on a cell means dot product 1. Then
* `err a b P Q` is the squared Frobenius distance `‖X - M‖²`,
* `gap a b P Q` is `(‖A‖² + ‖B‖²) / 2 - 1`, the excess cost of the factorization.
`path_bound_matrix` states the main bound in the original coordinates.
-/
import QuotientDichotomy.Basic

namespace QuotientDichotomy
open Lean.Grind

/-- Vertices of the bipartite mask graph: rows on the left, columns on the right. -/
abbrev Vtx (p q : Nat) := Sum (Fin p) (Fin q)

/-- `Path R n x y`: `n` steps of `R` lead from `x` to `y`. -/
inductive Path {V : Type} (R : V → V → Prop) : Nat → V → V → Prop
  | nil (x : V) : Path R 0 x x
  | snoc {n : Nat} {x y z : V} : Path R n x y → R y z → Path R (n + 1) x z

theorem Path.append {V : Type} {R : V → V → Prop} {m n : Nat} {x y z : V}
    (h : Path R m x y) (g : Path R n y z) : Path R (m + n) x z := by
  induction g with
  | nil => exact h
  | snoc _ r ih => exact .snoc (ih h) r

theorem Path.mono {V : Type} {R S : V → V → Prop} (hRS : ∀ x y, R x y → S x y) {n : Nat}
    {x y : V} (h : Path R n x y) : Path S n x y := by
  induction h with
  | nil => exact .nil _
  | snoc _ r ih => exact .snoc ih (hRS _ _ r)

theorem Path.symm {V : Type} {R : V → V → Prop} (hR : ∀ x y, R x y → R y x) {n : Nat}
    {x y : V} (h : Path R n x y) : Path R n y x := by
  induction h with
  | nil => exact .nil _
  | @snoc n x y z _ r ih =>
    have := (Path.snoc (.nil z) (hR _ _ r)).append ih
    rwa [show 0 + 1 + n = n + 1 by omega] at this

/-- A set closed under `R` is closed under paths. -/
theorem Path.closed {V : Type} {R : V → V → Prop} {S : V → Prop}
    (hS : ∀ x y, R x y → S x → S y) {n : Nat} {x y : V} (h : Path R n x y) (hx : S x) : S y := by
  induction h with
  | nil => exact hx
  | snoc _ r ih => exact hS _ _ r (ih hx)

/-- Undirected adjacency of the mask. -/
def Adj {p q : Nat} (E : Fin p → Fin q → Prop) : Vtx p q → Vtx p q → Prop
  | .inl i, .inr j => E i j
  | .inr j, .inl i => E i j
  | _, _ => False

theorem Adj.symm {p q : Nat} {E : Fin p → Fin q → Prop} : ∀ x y, Adj E x y → Adj E y x
  | .inl _, .inr _, h => h
  | .inr _, .inl _, h => h
  | .inl _, .inl _, h => h
  | .inr _, .inr _, h => h

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- Residual steps of a table `F`: every mask cell row to column, and column to row where the
table is positive. Its strongly connected classes are the active blocks. -/
def Res {p q : Nat} (E : Fin p → Fin q → Prop) (F : Fin p → Fin q → K) :
    Vtx p q → Vtx p q → Prop
  | .inl i, .inr j => E i j
  | .inr j, .inl i => 0 < F i j
  | _, _ => False

/-- `F` is a nonnegative table on the mask `E` with positive margins `a`, `b` of total 1. -/
structure Transport {p q : Nat} (E : Fin p → Fin q → Prop) (F : Fin p → Fin q → K)
    (a : Fin p → K) (b : Fin q → K) : Prop where
  nonneg : ∀ i j, 0 ≤ F i j
  supp : ∀ i j, 0 < F i j → E i j
  row : ∀ i, fsum (fun j => F i j) = a i
  col : ∀ j, fsum (fun i => F i j) = b j
  row_pos : ∀ i, 0 < a i
  col_pos : ∀ j, 0 < b j
  total : fsum a = 1

/-- Agreement with the target on every observed cell. -/
def Fits {p q d : Nat} (E : Fin p → Fin q → Prop) (P : Fin p → Fin d → K)
    (Q : Fin q → Fin d → K) : Prop := ∀ i j, E i j → dot (P i) (Q j) = 1

/-- Excess factor cost over the target. -/
def gap {p q d : Nat} (a : Fin p → K) (b : Fin q → K) (P : Fin p → Fin d → K)
    (Q : Fin q → Fin d → K) : K :=
  (fsum (fun i => a i * nsq (P i)) + fsum (fun j => b j * nsq (Q j))) / 2 - 1

/-- Squared Frobenius distance to the target. -/
def err {p q d : Nat} (a : Fin p → K) (b : Fin q → K) (P : Fin p → Fin d → K)
    (Q : Fin q → Fin d → K) : K :=
  fsum fun i => fsum fun j => a i * b j * ((dot (P i) (Q j) - 1) * (dot (P i) (Q j) - 1))

variable {p q d : Nat} {E : Fin p → Fin q → Prop} {F : Fin p → Fin q → K}
  {a : Fin p → K} {b : Fin q → K} {P : Fin p → Fin d → K} {Q : Fin q → Fin d → K}

theorem Transport.total_col (T : Transport E F a b) : fsum b = 1 := by
  rw [← T.total, ← fsum_congr T.col, ← fsum_congr T.row]
  exact (fsum_comm F).symm

theorem Transport.zero_of_not (T : Transport E F a b) {i : Fin p} {j : Fin q} (h : ¬ 0 < F i j) :
    F i j = 0 := by have := T.nonneg i j; grind

/-- On an observed cell the two excess lengths add up to a squared distance. -/
theorem Fits.dist (hf : Fits E P Q) {i : Fin p} {j : Fin q} (h : E i j) :
    dist2 (P i) (Q j) = nsq (P i) + nsq (Q j) - 2 := by
  rw [dist2_eq, hf i j h]; grind

/-- The excess cost is the average squared distance over the table. -/
theorem flow_identity (T : Transport E F a b) (hf : Fits E P Q) :
    fsum (fun i => fsum fun j => F i j * dist2 (P i) (Q j)) = 2 * gap a b P Q := by
  have e : ∀ i j, F i j * dist2 (P i) (Q j)
      = (nsq (P i) * F i j + nsq (Q j) * F i j) - 2 * F i j := by
    intro i j
    by_cases h : 0 < F i j
    · rw [hf.dist (T.supp i j h)]; grind
    · rw [T.zero_of_not h]; grind
  have e1 : fsum (fun i => fsum fun j => nsq (P i) * F i j) = fsum fun i => a i * nsq (P i) :=
    fsum_congr fun i => by rw [fsum_mul, T.row]; grind
  have e2 : fsum (fun i => fsum fun j => nsq (Q j) * F i j) = fsum fun j => b j * nsq (Q j) := by
    rw [fsum_comm]
    exact fsum_congr fun j => by rw [fsum_mul, T.col]; grind
  have e3 : fsum (fun i => fsum fun j => 2 * F i j) = 2 := by
    rw [fsum_congr fun i => fsum_mul 2 (F i), fsum_mul, fsum_congr T.row, T.total]; grind
  rw [fsum_congr fun i => fsum_congr (e i)]
  rw [fsum_congr fun i => fsum_sub _ _, fsum_sub, fsum_congr fun i => fsum_add _ _, fsum_add,
    e1, e2, e3]
  unfold gap; grind

theorem flow_term_nn (T : Transport E F a b) (i : Fin p) (j : Fin q) :
    0 ≤ F i j * dist2 (P i) (Q j) := mul_nn (T.nonneg i j) (dist2_nn _ _)

/-- The excess cost of an agreeing competitor is never negative: the target is optimal. -/
theorem gap_nn (T : Transport E F a b) (hf : Fits E P Q) : 0 ≤ gap a b P Q := by
  have h : 0 ≤ fsum (fun i => fsum fun j => F i j * dist2 (P i) (Q j)) :=
    fsum_nn fun i => fsum_nn fun j => flow_term_nn T i j
  rw [flow_identity T hf] at h; grind

/-- One cell of the table costs at most the whole. -/
theorem flow_cell (T : Transport E F a b) (hf : Fits E P Q) (i : Fin p) (j : Fin q) :
    F i j * dist2 (P i) (Q j) ≤ 2 * gap a b P Q := by
  rw [← flow_identity T hf]
  exact Std.le_trans (le_fsum (fun j => flow_term_nn T i j) j)
    (le_fsum (f := fun i => fsum fun j => F i j * dist2 (P i) (Q j))
      (fun i => fsum_nn fun j => flow_term_nn T i j) i)

/-- Every row has an observed cell with a short edge, by averaging over its margin. -/
theorem row_edge (T : Transport E F a b) (hf : Fits E P Q) (i : Fin p) :
    ∃ j, E i j ∧ a i * dist2 (P i) (Q j) ≤ 2 * gap a b P Q := by
  have hs : 0 < fsum (F i) := by rw [show fsum (F i) = a i from T.row i]; exact T.row_pos i
  obtain ⟨j, h1, h2⟩ := exists_le_average (T.nonneg i) hs
    (h := fun j => dist2 (P i) (Q j)) (c := 2 * gap a b P Q) (by
      rw [← flow_identity T hf]
      exact le_fsum (f := fun i => fsum fun j => F i j * dist2 (P i) (Q j))
        (fun i => fsum_nn fun j => flow_term_nn T i j) i)
  rw [show fsum (F i) = a i from T.row i] at h2
  exact ⟨j, T.supp i j h1, h2⟩

theorem col_edge (T : Transport E F a b) (hf : Fits E P Q) (j : Fin q) :
    ∃ i, E i j ∧ b j * dist2 (P i) (Q j) ≤ 2 * gap a b P Q := by
  have hs : 0 < fsum (fun i => F i j) := by rw [T.col j]; exact T.col_pos j
  obtain ⟨i, h1, h2⟩ := exists_le_average (fun i => T.nonneg i j) hs
    (h := fun i => dist2 (P i) (Q j)) (c := 2 * gap a b P Q) (by
      rw [← flow_identity T hf, fsum_comm]
      exact le_fsum (f := fun j => fsum fun i => F i j * dist2 (P i) (Q j))
        (fun j => fsum_nn fun i => flow_term_nn T i j) j)
  rw [T.col j] at h2
  exact ⟨i, T.supp i j h1, h2⟩

/-- If `(1+s)(1+t) ≥ 1` and `0 ≤ s + t ≤ z` then `s² + t² ≤ z² + 2z`. -/
theorem pinch {s t z : K} (h : 1 ≤ (1 + s) * (1 + t)) (lo : 0 ≤ s + t) (hi : s + t ≤ z) :
    s * s + t * t ≤ z * z + 2 * z := by
  have := mul_nn (a := z - (s + t)) (b := z + (s + t)) (by grind) (by grind)
  grind

/-- `pinch` on an observed cell. -/
theorem cell_pinch (hf : Fits E P Q) {i : Fin p} {j : Fin q} (hE : E i j) {z : K}
    (hz : dist2 (P i) (Q j) ≤ z) :
    (nsq (P i) - 1) * (nsq (P i) - 1) + (nsq (Q j) - 1) * (nsq (Q j) - 1) ≤ z * z + 2 * z := by
  have h1 := one_le_nsq_mul (hf i j hE)
  have h2 := hf.dist hE
  have h3 := dist2_nn (P i) (Q j)
  exact pinch (by grind) (by grind) (by grind)

/-- A finite family with `f i ² ≤ T` has a common bound `B` on `|f i|` with `B² ≤ T`. No square
root is taken: `B` is the largest of the absolute values. -/
theorem exists_abs_bound {n : Nat} {f : Fin n → K} {T : K} (hT : 0 ≤ T)
    (h : ∀ i, f i * f i ≤ T) : ∃ B : K, 0 ≤ B ∧ B * B ≤ T ∧ ∀ i, f i ≤ B ∧ -B ≤ f i := by
  induction n with
  | zero => exact ⟨0, by grind, by grind, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨B, h0, h1, h2⟩ := ih fun i => h i.castSucc
    have hl := h (Fin.last n)
    by_cases c1 : B ≤ f (Fin.last n)
    · refine ⟨f (Fin.last n), by grind, hl, fun i => ?_⟩
      refine Fin.lastCases (by grind) (fun j => ?_) i
      have := h2 j; grind
    · by_cases c2 : B ≤ -f (Fin.last n)
      · refine ⟨-f (Fin.last n), by grind, by grind, fun i => ?_⟩
        refine Fin.lastCases (by grind) (fun j => ?_) i
        have := h2 j; grind
      · refine ⟨B, h0, h1, fun i => ?_⟩
        exact Fin.lastCases (by grind) (fun j => h2 j) i

/-- The vector attached to a vertex. -/
def vec (P : Fin p → Fin d → K) (Q : Fin q → Fin d → K) : Vtx p q → Fin d → K
  | .inl i => P i
  | .inr j => Q j

/-- `n` steps of squared length at most `C` cover squared distance at most `n² C`. -/
theorem path_dist {V : Type} {R : V → V → Prop} {f : V → Fin d → K} {C : K} (hC : 0 ≤ C)
    (hR : ∀ x y, R x y → dist2 (f x) (f y) ≤ C) {n : Nat} {x y : V} (h : Path R n x y) :
    dist2 (f x) (f y) ≤ n * (n * C) := by
  induction h with
  | nil => rw [dist2_self, cast_zero]; grind
  | @snoc n x y z hp r ih =>
    have := dist2_extend (n := n) (mul_nn (cast_nn n) hC) ih (hR _ _ r)
      (fun h0 => by subst h0; cases hp; rfl)
    rw [cast_succ] at this ⊢
    grind

/-- Pointwise form of the quadratic bound: each normalized entry is off by at most
`(1 + D²)² (z² + 2z)` in square, where `z = 2 gap / μ`. -/
theorem path_bound_pointwise (T : Transport E F a b) (hf : Fits E P Q) {μ : K} (hμ : 0 < μ)
    (ha : ∀ i, μ ≤ a i) (hb : ∀ j, μ ≤ b j) {D : Nat}
    (hD : ∀ i j, ∃ n, n ≤ D ∧ Path (Adj E) n (.inl i) (.inr j)) (i : Fin p) (j : Fin q) :
    (dot (P i) (Q j) - 1) * (dot (P i) (Q j) - 1) ≤
      (1 + (D : K) * D) * (1 + (D : K) * D) *
        (2 * gap a b P Q / μ * (2 * gap a b P Q / μ) + 2 * (2 * gap a b P Q / μ)) := by
  have hg := gap_nn T hf
  have hz : 0 ≤ 2 * gap a b P Q / μ := div_nn (by grind) hμ
  have hμz : μ * (2 * gap a b P Q / μ) = 2 * gap a b P Q := by grind
  generalize 2 * gap a b P Q / μ = z at hz hμz
  have small : ∀ {w x : K}, μ ≤ w → 0 ≤ x → w * x ≤ 2 * gap a b P Q → x ≤ z := by
    intro w x hw hx h
    apply le_of_mul_le hμ
    have := mul_le_mul_l hx hw
    grind
  have hT : 0 ≤ z * z + 2 * z := by have := sq_nn z; grind
  have hrow : ∀ i, (nsq (P i) - 1) * (nsq (P i) - 1) ≤ z * z + 2 * z := by
    intro i
    obtain ⟨j, hE, h⟩ := row_edge T hf i
    have := cell_pinch hf hE (small (ha i) (dist2_nn _ _) h)
    have := sq_nn (nsq (Q j) - 1)
    grind
  have hcol : ∀ j, (nsq (Q j) - 1) * (nsq (Q j) - 1) ≤ z * z + 2 * z := by
    intro j
    obtain ⟨i, hE, h⟩ := col_edge T hf j
    have := cell_pinch hf hE (small (hb j) (dist2_nn _ _) h)
    have := sq_nn (nsq (P i) - 1)
    grind
  obtain ⟨B1, p1, p2, p3⟩ := exists_abs_bound hT hrow
  obtain ⟨B2, q1, q2, q3⟩ := exists_abs_bound hT hcol
  obtain ⟨B, r1, r2, r3, r4⟩ : ∃ B : K, 0 ≤ B ∧ B * B ≤ z * z + 2 * z ∧ B1 ≤ B ∧ B2 ≤ B := by
    rcases Std.le_total (a := B1) (b := B2) with h | h
    · exact ⟨B2, q1, q2, h, by grind⟩
    · exact ⟨B1, p1, p2, by grind, h⟩
  have hedge : ∀ x y, Adj E x y → dist2 (vec P Q x) (vec P Q y) ≤ 2 * B := by
    intro x y h
    match x, y, h with
    | .inl i, .inr j, h =>
      have h1 := hf.dist (show E i j from h)
      have := p3 i; have := q3 j
      simp only [vec]; grind
    | .inr j, .inl i, h =>
      have h1 := hf.dist (show E i j from h)
      have := p3 i; have := q3 j
      simp only [vec]; rw [dist2_comm]; grind
  obtain ⟨n, hn, hpath⟩ := hD i j
  have h1 := path_dist (f := vec P Q) (by grind) hedge hpath
  simp only [vec] at h1
  have hnD : (n : K) * n ≤ (D : K) * D := by
    have h := cast_le (K := K) hn
    have hn0 := cast_nn (K := K) n
    exact sq_le_of_abs h (by grind)
  have h2 := mul_le_mul_l r1 hnD
  have h3 := dist2_eq (P i) (Q j)
  have h4 := dist2_nn (P i) (Q j)
  have := p3 i; have := q3 j
  have hB' : 0 ≤ (D : K) * D * B := mul_nn (sq_nn _) r1
  have h5 := sq_le_of_abs (x := dot (P i) (Q j) - 1) (y := (1 + (D : K) * D) * B)
    (by grind) (by grind)
  have h6 := mul_le_mul_l (sq_nn (1 + (D : K) * D)) r2
  grind

theorem err_nn (T : Transport E F a b) : 0 ≤ err a b P Q :=
  fsum_nn fun i => fsum_nn fun j => mul_nn
    (mul_nn (Std.le_of_lt (T.row_pos i)) (Std.le_of_lt (T.col_pos j))) (sq_nn _)

/-- A bound on every normalized entry bounds the squared Frobenius distance. -/
theorem err_le_of_pointwise (T : Transport E F a b) {c : K}
    (h : ∀ i j, (dot (P i) (Q j) - 1) * (dot (P i) (Q j) - 1) ≤ c) : err a b P Q ≤ c := by
  have h1 : err a b P Q ≤ fsum fun i => fsum fun j => (a i * c) * b j := by
    refine fsum_mono fun i => fsum_mono fun j => ?_
    have := mul_le_mul_l (mul_nn (Std.le_of_lt (T.row_pos i)) (Std.le_of_lt (T.col_pos j))) (h i j)
    grind
  have h2 : (fsum fun i => fsum fun j => (a i * c) * b j) = c := by
    rw [fsum_congr fun i => fsum_mul (a i * c) b, T.total_col,
      fsum_congr fun i => show a i * c * 1 = c * a i by grind, fsum_mul, T.total]
    grind
  grind

/-- **Quadratic path bound.** For a mask whose row-column pairs are joined by paths of at most
`D` cells, and margins at least `μ`,
`‖X - M‖² ≤ 4 (1 + D²)² (η/μ + (η/μ)²)` where `η` is the excess factor cost. -/
theorem path_bound (T : Transport E F a b) (hf : Fits E P Q) {μ : K} (hμ : 0 < μ)
    (ha : ∀ i, μ ≤ a i) (hb : ∀ j, μ ≤ b j) {D : Nat}
    (hD : ∀ i j, ∃ n, n ≤ D ∧ Path (Adj E) n (.inl i) (.inr j)) :
    err a b P Q ≤ 4 * ((1 + (D : K) * D) * (1 + (D : K) * D)) *
      (gap a b P Q / μ + gap a b P Q / μ * (gap a b P Q / μ)) := by
  have h := err_le_of_pointwise T (path_bound_pointwise T hf hμ ha hb hD)
  have e : 2 * gap a b P Q / μ = 2 * (gap a b P Q / μ) := by grind
  rw [e] at h
  grind

/-- On the unit ball the path bound is a quadratic growth estimate with an explicit constant. -/
theorem quadratic_growth (T : Transport E F a b) (hf : Fits E P Q) {μ : K} (hμ : 0 < μ)
    (ha : ∀ i, μ ≤ a i) (hb : ∀ j, μ ≤ b j) {D : Nat}
    (hD : ∀ i j, ∃ n, n ≤ D ∧ Path (Adj E) n (.inl i) (.inr j)) (h1 : err a b P Q ≤ 1) :
    μ * err a b P Q ≤ 8 * ((1 + (D : K) * D) * (1 + (D : K) * D)) * gap a b P Q := by
  have h := path_bound T hf hμ ha hb hD
  have hg := gap_nn T hf
  have hA : 1 ≤ (1 + (D : K) * D) * (1 + (D : K) * D) := by
    have h0 := sq_nn (D : K)
    have := mul_nn h0 h0
    grind
  generalize (1 + (D : K) * D) * (1 + (D : K) * D) = A at h hA ⊢
  have hx : 0 ≤ gap a b P Q / μ := div_nn hg hμ
  have hxμ : μ * (gap a b P Q / μ) = gap a b P Q := by grind
  generalize gap a b P Q / μ = x at h hx hxμ
  rw [← hxμ]
  have key : err a b P Q ≤ 8 * A * x := by
    by_cases hx1 : x ≤ 1
    · have h2 := mul_nn hx (show 0 ≤ 1 - x by grind)
      have h3 := mul_nn (show 0 ≤ 4 * A by grind) h2
      grind
    · have h2 := mul_nn (show 0 ≤ A - 1 by grind) hx
      grind
  have := mul_le_mul_l (Std.le_of_lt hμ) key
  grind

/-- **The path bound in matrix coordinates.** `u`, `v` positive with `∑ u² = 1`, the table has
margins `u²`, `v²`, and `A Bᵀ` agrees with `u vᵀ` on the mask. -/
theorem path_bound_matrix {u : Fin p → K} {v : Fin q → K} (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (T : Transport E F (fun i => u i * u i) (fun j => v j * v j))
    {A : Fin p → Fin d → K} {B : Fin q → Fin d → K}
    (hobs : ∀ i j, E i j → dot (A i) (B j) = u i * v j) {μ : K} (hμ : 0 < μ)
    (ha : ∀ i, μ ≤ u i * u i) (hb : ∀ j, μ ≤ v j * v j) {D : Nat}
    (hD : ∀ i j, ∃ n, n ≤ D ∧ Path (Adj E) n (.inl i) (.inr j)) {η : K}
    (hη : η = (fsum (fun i => nsq (A i)) + fsum (fun j => nsq (B j))) / 2 - 1) :
    fsum (fun i => fsum fun j =>
      (dot (A i) (B j) - u i * v j) * (dot (A i) (B j) - u i * v j)) ≤
      4 * ((1 + (D : K) * D) * (1 + (D : K) * D)) * (η / μ + η / μ * (η / μ)) := by
  have hdot : ∀ i j, dot (fun k => (u i)⁻¹ * A i k) (fun k => (v j)⁻¹ * B j k)
      = (u i)⁻¹ * (v j)⁻¹ * dot (A i) (B j) := by
    intro i j; unfold dot; rw [← fsum_mul]; exact fsum_congr fun k => by grind
  have iu : ∀ i, u i * (u i)⁻¹ = 1 := fun i => Field.mul_inv_cancel (by have := hu i; grind)
  have iv : ∀ j, v j * (v j)⁻¹ = 1 := fun j => Field.mul_inv_cancel (by have := hv j; grind)
  have hf : Fits E (fun i k => (u i)⁻¹ * A i k) (fun j k => (v j)⁻¹ * B j k) := by
    intro i j h
    rw [hdot, hobs i j h]
    have := iu i; have := iv j; grind
  have h := path_bound T hf hμ ha hb hD
  have eg : gap (fun i => u i * u i) (fun j => v j * v j) (fun i k => (u i)⁻¹ * A i k)
      (fun j k => (v j)⁻¹ * B j k) = η := by
    rw [hη]; unfold gap
    have e1 : ∀ i, u i * u i * nsq (fun k => (u i)⁻¹ * A i k) = nsq (A i) := by
      intro i; unfold nsq dot; rw [← fsum_mul]
      exact fsum_congr fun k => by have := iu i; grind
    have e2 : ∀ j, v j * v j * nsq (fun k => (v j)⁻¹ * B j k) = nsq (B j) := by
      intro j; unfold nsq dot; rw [← fsum_mul]
      exact fsum_congr fun k => by have := iv j; grind
    rw [fsum_congr e1, fsum_congr e2]
  have ee : err (fun i => u i * u i) (fun j => v j * v j) (fun i k => (u i)⁻¹ * A i k)
      (fun j k => (v j)⁻¹ * B j k) = fsum (fun i => fsum fun j =>
      (dot (A i) (B j) - u i * v j) * (dot (A i) (B j) - u i * v j)) := by
    refine fsum_congr fun i => fsum_congr fun j => ?_
    rw [hdot]
    have := iu i; have := iv j; grind
  rw [eg, ee] at h
  exact h

/-! ### One active block: a linear bound -/

/-- `nsq` on rows, `2 - nsq` on columns. It never rises along a mask cell and rises by at most
one short edge along a reversed table cell. -/
def height (P : Fin p → Fin d → K) (Q : Fin q → Fin d → K) : Vtx p q → K
  | .inl i => nsq (P i)
  | .inr j => 2 - nsq (Q j)

theorem height_path (hf : Fits E P Q) {C : K} (hC : 0 ≤ C)
    (hback : ∀ i j, 0 < F i j → E i j ∧ dist2 (P i) (Q j) ≤ C) {n : Nat} {x y : Vtx p q}
    (h : Path (Res E F) n x y) : height P Q y ≤ height P Q x + n * C := by
  induction h with
  | nil => rw [cast_zero]; grind
  | @snoc n x y z _ r ih =>
    rw [cast_succ]
    match y, z, r with
    | .inl i, .inr j, r =>
      have h1 := hf.dist (show E i j from r)
      have h2 := dist2_nn (P i) (Q j)
      simp only [height] at ih ⊢; grind
    | .inr j, .inl i, r =>
      obtain ⟨hE, h2⟩ := hback i j r
      have h1 := hf.dist hE
      simp only [height] at ih ⊢; grind

/-- **Linear bound for a single active block.** If the residual graph of some table is strongly
connected with paths of at most `D` steps, and positive table entries are at least `φ`, then
`‖X - M‖ ≤ D (1 + D²) η / φ` (stated for squares). -/
theorem linear_bound (T : Transport E F a b) (hf : Fits E P Q) {φ : K} (hφ : 0 < φ)
    (hF : ∀ i j, 0 < F i j → φ ≤ F i j) {D : Nat}
    (hD : ∀ x y, ∃ n, n ≤ D ∧ Path (Res E F) n x y) :
    err a b P Q ≤ ((D : K) * (1 + (D : K) * D) / φ) * ((D : K) * (1 + (D : K) * D) / φ) *
      (gap a b P Q * gap a b P Q) := by
  have hg := gap_nn T hf
  have hC0 : 0 ≤ 2 * gap a b P Q / φ := div_nn (by grind) hφ
  have hCφ : φ * (2 * gap a b P Q / φ) = 2 * gap a b P Q := by grind
  have hCe : gap a b P Q / φ = 2 * gap a b P Q / φ / 2 := by grind
  generalize 2 * gap a b P Q / φ = C at hC0 hCφ hCe
  have hback : ∀ i j, 0 < F i j → E i j ∧ dist2 (P i) (Q j) ≤ C := by
    intro i j h
    refine ⟨T.supp i j h, ?_⟩
    apply le_of_mul_le hφ
    have h1 := flow_cell T hf i j
    have h2 := mul_le_mul_l (dist2_nn (P i) (Q j)) (hF i j h)
    grind
  have hh : ∀ x y, height P Q y ≤ height P Q x + D * C := by
    intro x y
    obtain ⟨n, hn, hp⟩ := hD x y
    have h1 := height_path hf hC0 hback hp
    have h2 := mul_le_mul_l hC0 (cast_le (K := K) hn)
    grind
  have hD0 := cast_nn (K := K) D
  have hDC : 0 ≤ (D : K) * C := mul_nn hD0 hC0
  have hedge : ∀ x y, Adj E x y → dist2 (vec P Q x) (vec P Q y) ≤ D * C := by
    intro x y h
    match x, y, h with
    | .inl i, .inr j, h =>
      have h1 := hf.dist (show E i j from h)
      have h2 := hh (.inr j) (.inl i)
      simp only [vec, height] at h2 ⊢; grind
    | .inr j, .inl i, h =>
      have h1 := hf.dist (show E i j from h)
      have h2 := hh (.inr j) (.inl i)
      simp only [vec, height] at h2 ⊢; rw [dist2_comm]; grind
  have hRA : ∀ x y, Res E F x y → Adj E x y := by
    intro x y h
    match x, y, h with
    | .inl i, .inr j, h => exact h
    | .inr j, .inl i, h => exact T.supp i j h
  refine err_le_of_pointwise T fun i j => ?_
  obtain ⟨n, hn, hp⟩ := hD (.inl i) (.inr j)
  have h1 := path_dist (f := vec P Q) hDC hedge (hp.mono hRA)
  simp only [vec] at h1
  have hnD : (n : K) * n ≤ (D : K) * D := by
    have h := cast_le (K := K) hn
    have hn0 := cast_nn (K := K) n
    exact sq_le_of_abs h (by grind)
  have h2 := mul_le_mul_l hDC hnD
  have h3 := dist2_eq (P i) (Q j)
  have h4 := dist2_nn (P i) (Q j)
  have h5 := hh (.inl i) (.inr j)
  have h6 := hh (.inr j) (.inl i)
  simp only [height] at h5 h6
  have h7 : 0 ≤ (D : K) * D * (D * C) := mul_nn (sq_nn _) hDC
  have h8 := sq_le_of_abs (x := dot (P i) (Q j) - 1) (y := (D : K) * (1 + (D : K) * D) * C / 2)
    (by grind) (by grind)
  have e : (D : K) * (1 + (D : K) * D) / φ * gap a b P Q = (D : K) * (1 + (D : K) * D) * C / 2 := by
    grind
  have e2 : ∀ s t : K, s * s * (t * t) = (s * t) * (s * t) := by intro s t; grind
  rw [e2, e]
  exact h8

end
end QuotientDichotomy
