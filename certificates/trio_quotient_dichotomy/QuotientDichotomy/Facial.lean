/-
Two facial reductions are needed already for a 2 by 2 triangular mask.

Target `u = v = (1,1)/√2`, so every entry of `u vᵀ` is `1/2`; observed cells `(0,0), (1,0), (1,1)`.
The trace-optimal Gram lift is a 4 by 4 positive semidefinite `Z` (indices 0, 1 are rows and
2, 3 are columns) with `Z 0 2 = Z 1 2 = Z 1 3 = 1/2` and trace 2. The number of exposing vectors
needed to reach its minimal face is 2, not 0 or 1. So quadratic growth of the matrix problem does
not mean that the lift has singularity degree 1.
-/
import QuotientDichotomy.Chain

namespace QuotientDichotomy
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- 4 by 4 matrices. -/
abbrev Mat4 (K : Type) := Fin 4 → Fin 4 → K

/-- Trace pairing. -/
def inner (W Z : Mat4 K) : K := fsum fun i => fsum fun j => W i j * Z i j

/-- Quadratic form. -/
def qf (Z : Mat4 K) (x : Fin 4 → K) : K := fsum fun i => fsum fun j => x i * Z i j * x j

/-- Symmetric positive semidefinite. -/
def PSD (Z : Mat4 K) : Prop := (∀ i j, Z i j = Z j i) ∧ ∀ x, 0 ≤ qf Z x

theorem fsum4 (f : Fin 4 → K) : fsum f = f 0 + f 1 + f 2 + f 3 := by
  simp only [fsum]
  show 0 + f 0 + f 1 + f 2 + f 3 = _
  grind

/-- The vector `(a, b, c, d)`. -/
def vec4 (a b c d : K) : Fin 4 → K
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem qf_vec4 {Z : Mat4 K} (h : ∀ i j, Z i j = Z j i) (a b c d : K) :
    qf Z (vec4 a b c d) = a * a * Z 0 0 + b * b * Z 1 1 + c * c * Z 2 2 + d * d * Z 3 3
      + 2 * (a * b * Z 0 1 + a * c * Z 0 2 + a * d * Z 0 3
        + b * c * Z 1 2 + b * d * Z 1 3 + c * d * Z 2 3) := by
  unfold qf; simp only [fsum4, vec4]
  rw [h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2]; grind

/-- If `2 s v + s² c ≥ 0` for all `s` then `v = 0`. -/
theorem linear_part_zero {v c : K} (hc : 0 ≤ c) (h : ∀ s : K, 0 ≤ 2 * s * v + s * s * c) :
    v = 0 := by
  have hp : 0 < c + 1 := by grind [one_pos (K := K)]
  have h1 := h (-(v * (c + 1)⁻¹))
  have hi : (c + 1) * (c + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hw := inv_pos' hp
  generalize (c + 1)⁻¹ = w at h1 hi hw
  have e : c * w = 1 - w := by grind
  have h2 : 2 * -(v * w) * v + -(v * w) * -(v * w) * c = -(w * (v * v)) * (1 + w) := by grind
  rw [h2] at h1
  have h3 := sq_nn v
  apply Classical.byContradiction
  intro hv
  have h4 : 0 < v * v := by
    rcases Std.le_total (a := (0 : K)) (b := v) with g | g
    · exact mul_pos' (by grind) (by grind)
    · have := mul_pos' (a := -v) (b := -v) (by grind) (by grind); grind
  have := mul_pos' (mul_pos' hw h4) (show 0 < 1 + w by grind [one_pos (K := K)])
  grind

/-- A positive semidefinite form vanishes on `x` only when the matrix sends `x` to 0. -/
theorem PSD.kernel {Z : Mat4 K} (h : PSD Z) {a b c d : K} (h0 : qf Z (vec4 a b c d) = 0) :
    a * Z 0 0 + b * Z 0 1 + c * Z 0 2 + d * Z 0 3 = 0 ∧
    a * Z 0 1 + b * Z 1 1 + c * Z 1 2 + d * Z 1 3 = 0 ∧
    a * Z 0 2 + b * Z 1 2 + c * Z 2 2 + d * Z 2 3 = 0 ∧
    a * Z 0 3 + b * Z 1 3 + c * Z 2 3 + d * Z 3 3 = 0 := by
  have hs := h.1
  have q := fun a b c d => h.2 (vec4 a b c d)
  have d0 := q 1 0 0 0
  have d1 := q 0 1 0 0
  have d2 := q 0 0 1 0
  have d3 := q 0 0 0 1
  simp only [qf_vec4 hs] at h0 d0 d1 d2 d3 q
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine linear_part_zero (c := Z 0 0) (by grind) fun s => ?_
    have := q (a + s) b c d; grind
  · refine linear_part_zero (c := Z 1 1) (by grind) fun s => ?_
    have := q a (b + s) c d; grind
  · refine linear_part_zero (c := Z 2 2) (by grind) fun s => ?_
    have := q a b (c + s) d; grind
  · refine linear_part_zero (c := Z 3 3) (by grind) fun s => ?_
    have := q a b c (d + s); grind

/-- Feasible set of the trace-optimal lift. -/
def Feasible (Z : Mat4 K) : Prop :=
  PSD Z ∧ Z 0 2 = 1 / 2 ∧ Z 1 2 = 1 / 2 ∧ Z 1 3 = 1 / 2 ∧ Z 0 0 + Z 1 1 + Z 2 2 + Z 3 3 = 2

/-- Combination of the constraint matrices with multiplier `t` on the trace and `y₀, y₁, y₂` on
the three observed cells. Its pairing with a feasible `Z` is `2 t + (y₀ + y₁ + y₂) / 2`. -/
def comb (t y₀ y₁ y₂ : K) : Mat4 K
  | 0, 0 => t | 1, 1 => t | 2, 2 => t | 3, 3 => t
  | 0, 2 => y₀ / 2 | 2, 0 => y₀ / 2
  | 1, 2 => y₁ / 2 | 2, 1 => y₁ / 2
  | 1, 3 => y₂ / 2 | 3, 1 => y₂ / 2
  | _, _ => 0

theorem inner_comb (t y₀ y₁ y₂ : K) {Z : Mat4 K} (h : ∀ i j, Z i j = Z j i) :
    inner (comb t y₀ y₁ y₂) Z =
      t * (Z 0 0 + Z 1 1 + Z 2 2 + Z 3 3) + y₀ * Z 0 2 + y₁ * Z 1 2 + y₂ * Z 1 3 := by
  unfold inner; simp only [fsum4, comb]
  rw [h 2 0, h 2 1, h 3 1]; grind

/-- `W` is an admissible exposing vector for the face `C`: a combination of the constraint
matrices with zero right-hand side that is nonnegative on `C`. -/
def Exposes (C : Mat4 K → Prop) (W : Mat4 K) : Prop :=
  (∃ t y₀ y₁ y₂, W = comb t y₀ y₁ y₂ ∧ 2 * t + (y₀ + y₁ + y₂) / 2 = 0) ∧
    ∀ Z, C Z → 0 ≤ inner W Z

/-- Faces reached from the full cone after exactly `n` facial reductions. -/
inductive ReducedFace : Nat → (Mat4 K → Prop) → Prop
  | start : ReducedFace 0 PSD
  | step {n : Nat} {C : Mat4 K → Prop} {W : Mat4 K} :
      ReducedFace n C → Exposes C W → ReducedFace (n + 1) fun Z => C Z ∧ inner W Z = 0

/-- The minimal face of the cone containing the feasible set. -/
def MinFace (Z : Mat4 K) : Prop :=
  PSD Z ∧ ∃ X : Mat4 K, Feasible X ∧ ∃ ε : K, 0 < ε ∧ PSD fun i j => X i j - ε * Z i j

/-- `n` facial reductions can reach the minimal face. The least such `n` is the singularity
degree. -/
def ReachesMinFace (K : Type) [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [OrderedRing K] (n : Nat) : Prop :=
  ∃ C : Mat4 K → Prop, ReducedFace n C ∧ ∀ Z, C Z ↔ MinFace Z

/-- The constant matrix is positive semidefinite. -/
theorem psd_const {c : K} (hc : 0 ≤ c) : PSD fun _ _ : Fin 4 => c := by
  refine ⟨fun _ _ => rfl, fun x => ?_⟩
  have h := mul_nn hc (sq_nn (x 0 + x 1 + x 2 + x 3))
  unfold qf; simp only [fsum4]; grind

theorem feasible_const : Feasible fun _ _ : Fin 4 => (1 / 2 : K) :=
  ⟨psd_const (by grind [one_pos (K := K)]), rfl, rfl, rfl,
    show (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 : K) = 2 by grind⟩

/-- The lift has a single feasible point, of rank one. -/
theorem feasible_unique {Z : Mat4 K} (h : Feasible Z) : ∀ i j, Z i j = 1 / 2 := by
  obtain ⟨hp, h1, h2, h3, h4⟩ := h
  have hs := hp.1
  have q1 := hp.2 (vec4 1 0 (-1) 0)
  have q2 := hp.2 (vec4 0 1 0 (-1))
  rw [qf_vec4 hs] at q1 q2
  rw [h1] at q1
  rw [h3] at q2
  have p1 : 1 ≤ Z 0 0 + Z 2 2 := by grind
  have p2 : 1 ≤ Z 1 1 + Z 3 3 := by grind
  have p3 : Z 0 0 + Z 2 2 = 1 := Std.le_antisymm (by grind) p1
  have p4 : Z 1 1 + Z 3 3 = 1 := Std.le_antisymm (by grind) p2
  obtain ⟨a1, a2, a3, a4⟩ := hp.kernel (a := 1) (b := 0) (c := -1) (d := 0)
    (by rw [qf_vec4 hs]; grind)
  obtain ⟨b1, b2, b3, b4⟩ := hp.kernel (a := 0) (b := 1) (c := 0) (d := -1)
    (by rw [qf_vec4 hs]; grind)
  obtain ⟨c1, c2, c3, c4⟩ := hp.kernel (a := 0) (b := 1) (c := -1) (d := 0)
    (by rw [qf_vec4 hs]; grind)
  have key : Z 0 0 = 1 / 2 ∧ Z 0 1 = 1 / 2 ∧ Z 0 2 = 1 / 2 ∧ Z 0 3 = 1 / 2 ∧ Z 1 1 = 1 / 2 ∧
      Z 1 2 = 1 / 2 ∧ Z 1 3 = 1 / 2 ∧ Z 2 2 = 1 / 2 ∧ Z 2 3 = 1 / 2 ∧ Z 3 3 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  obtain ⟨k00, k01, k02, k03, k11, k12, k13, k22, k23, k33⟩ := key
  have all : ∀ i j : Fin 4, i ≤ j → Z i j = 1 / 2 := by
    intro i j hij
    match i, j, hij with
    | 0, 0, _ => exact k00 | 0, 1, _ => exact k01 | 0, 2, _ => exact k02 | 0, 3, _ => exact k03
    | 1, 1, _ => exact k11 | 1, 2, _ => exact k12 | 1, 3, _ => exact k13
    | 2, 2, _ => exact k22 | 2, 3, _ => exact k23
    | 3, 3, _ => exact k33
  intro i j
  rcases Nat.le_total i.val j.val with h | h
  · exact all i j h
  · rw [hs]; exact all j i h

/-- The rank-two matrix that survives every single reduction: `[[I, I], [I, I]]`. -/
def witness : Mat4 K
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
  | 0, 2 => 1 | 2, 0 => 1 | 1, 3 => 1 | 3, 1 => 1
  | _, _ => 0

theorem sym4 {Z : Mat4 K} (h1 : Z 0 1 = Z 1 0) (h2 : Z 0 2 = Z 2 0) (h3 : Z 0 3 = Z 3 0)
    (h4 : Z 1 2 = Z 2 1) (h5 : Z 1 3 = Z 3 1) (h6 : Z 2 3 = Z 3 2) : ∀ i j, Z i j = Z j i
  | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl | 3, 3 => rfl
  | 0, 1 => h1 | 1, 0 => h1.symm | 0, 2 => h2 | 2, 0 => h2.symm
  | 0, 3 => h3 | 3, 0 => h3.symm | 1, 2 => h4 | 2, 1 => h4.symm
  | 1, 3 => h5 | 3, 1 => h5.symm | 2, 3 => h6 | 3, 2 => h6.symm

theorem witness_psd : PSD (witness : Mat4 K) := by
  refine ⟨sym4 rfl rfl rfl rfl rfl rfl, fun x => ?_⟩
  have h1 := sq_nn (x 0 + x 2)
  have h2 := sq_nn (x 1 + x 3)
  unfold qf; simp only [fsum4, witness]; grind

theorem witness_not_minFace : ¬ MinFace (witness : Mat4 K) := by
  rintro ⟨_, X, hX, ε, hε, h⟩
  have hu := feasible_unique hX
  have h1 := h.2 (vec4 1 (-1) 0 0)
  rw [qf_vec4 h.1] at h1
  simp only [hu, witness] at h1
  grind

/-- Rank-one matrices are positive semidefinite, so an exposing vector of the full cone is itself
positive semidefinite. -/
theorem exposes_full {W : Mat4 K} (hs : ∀ i j, W i j = W j i)
    (h : ∀ Z, PSD Z → 0 ≤ inner W Z) : PSD W := by
  refine ⟨hs, fun x => ?_⟩
  have h1 := h (fun i j => x i * x j) ⟨fun i j => by grind, fun y => by
    have := sq_nn (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3)
    unfold qf; simp only [fsum4]; grind⟩
  unfold inner at h1; unfold qf
  simp only [fsum4] at h1 ⊢; grind

theorem comb_symm (t y₀ y₁ y₂ : K) : ∀ i j, comb t y₀ y₁ y₂ i j = comb t y₀ y₁ y₂ j i :=
  sym4 rfl rfl rfl rfl rfl rfl

/-- Every exposing vector of the full cone also vanishes on the rank-two witness. -/
theorem first_step_blind {W : Mat4 K} (h : Exposes PSD W) : inner W witness = 0 := by
  obtain ⟨⟨t, y₀, y₁, y₂, rfl, hb⟩, hn⟩ := h
  have hp := exposes_full (comb_symm t y₀ y₁ y₂) hn
  obtain ⟨a1, a2, a3, a4⟩ := hp.kernel (a := 1) (b := 1) (c := 1) (d := 1) (by
    rw [qf_vec4 hp.1]; simp only [comb]; grind)
  rw [inner_comb _ _ _ _ witness_psd.1]
  simp only [comb, witness] at a1 a4 ⊢
  grind

/-- **Degree 2 at size 2 by 2.** Zero or one facial reductions never reach the minimal face of
the triangular lift; two do. -/
theorem triangular_degree_two :
    ¬ ReachesMinFace K 0 ∧ ¬ ReachesMinFace K 1 ∧ ReachesMinFace K 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨C, h, hC⟩
    cases h
    exact witness_not_minFace ((hC _).mp witness_psd)
  · rintro ⟨C, h, hC⟩
    cases h with
    | step h hW =>
      cases h
      exact witness_not_minFace ((hC _).mp ⟨witness_psd, first_step_blind hW⟩)
  · -- first reduction: identify each row with its diagonal column
    have w1 : ∀ Z : Mat4 K, PSD Z → inner (comb 1 (-2) 0 (-2)) Z
        = qf Z (vec4 1 0 (-1) 0) + qf Z (vec4 0 1 0 (-1)) := by
      intro Z h; rw [inner_comb _ _ _ _ h.1, qf_vec4 h.1, qf_vec4 h.1]; grind
    have e1 : Exposes PSD (comb 1 (-2) 0 (-2) : Mat4 K) := by
      refine ⟨⟨_, _, _, _, rfl, by grind⟩, fun Z h => ?_⟩
      rw [w1 Z h]
      have := h.2 (vec4 1 0 (-1) 0); have := h.2 (vec4 0 1 0 (-1)); grind
    -- what the first face looks like
    have f1 : ∀ Z : Mat4 K, PSD Z → inner (comb 1 (-2) 0 (-2)) Z = 0 →
        Z 0 0 = Z 0 2 ∧ Z 0 1 = Z 1 2 ∧ Z 2 2 = Z 0 2 ∧ Z 0 3 = Z 2 3 ∧
        Z 0 1 = Z 0 3 ∧ Z 1 1 = Z 1 3 ∧ Z 1 2 = Z 2 3 ∧ Z 1 3 = Z 3 3 := by
      intro Z h h0
      rw [w1 Z h] at h0
      have q1 := h.2 (vec4 1 0 (-1) 0); have q2 := h.2 (vec4 0 1 0 (-1))
      obtain ⟨a1, a2, a3, a4⟩ := h.kernel (a := 1) (b := 0) (c := -1) (d := 0) (by grind)
      obtain ⟨b1, b2, b3, b4⟩ := h.kernel (a := 0) (b := 1) (c := 0) (d := -1) (by grind)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    -- second reduction: the graph Laplacian of the observed cell `(1, 0)`
    have w2 : ∀ Z : Mat4 K, PSD Z → inner (comb 1 (-2) 0 (-2)) Z = 0 →
        inner (comb 0 1 (-2) 1) Z = qf Z (vec4 1 (-1) 0 0) := by
      intro Z h h0
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := f1 Z h h0
      rw [inner_comb _ _ _ _ h.1, qf_vec4 h.1]; grind
    have e2 : Exposes (fun Z : Mat4 K => PSD Z ∧ inner (comb 1 (-2) 0 (-2)) Z = 0)
        (comb 0 1 (-2) 1) := by
      refine ⟨⟨_, _, _, _, rfl, by grind⟩, fun Z h => ?_⟩
      rw [w2 Z h.1 h.2]; exact h.1.2 _
    refine ⟨_, .step (.step .start e1) e2, fun Z => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨h, h0⟩, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := f1 Z h h0
      rw [w2 Z h h0] at h1
      obtain ⟨a1, a2, a3, a4⟩ := h.kernel h1
      refine ⟨h, _, feasible_const, ?_⟩
      -- every entry equals `c = Z 0 0`
      have c0 : 0 ≤ Z 0 0 := by
        have := h.2 (vec4 1 0 0 0); rw [qf_vec4 h.1] at this; grind
      have hp : 0 < 2 * (Z 0 0 + 1) := by grind [one_pos (K := K)]
      have hi : 2 * (Z 0 0 + 1) * (2 * (Z 0 0 + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      have hw := inv_pos' hp
      refine ⟨(2 * (Z 0 0 + 1))⁻¹, hw, ?_⟩
      generalize (2 * (Z 0 0 + 1))⁻¹ = w at hi hw
      have hall : ∀ i j, Z i j = Z 0 0 := by
        have all : ∀ i j : Fin 4, i ≤ j → Z i j = Z 0 0 := by
          intro i j hij
          match i, j, hij with
          | 0, 0, _ => rfl
          | 0, 1, _ => grind
          | 0, 2, _ => grind
          | 0, 3, _ => grind
          | 1, 1, _ => grind
          | 1, 2, _ => grind
          | 1, 3, _ => grind
          | 2, 2, _ => grind
          | 2, 3, _ => grind
          | 3, 3, _ => grind
        intro i j
        rcases Nat.le_total i.val j.val with h' | h'
        · exact all i j h'
        · rw [h.1]; exact all j i h'
      have e : (fun i j => 1 / 2 - w * Z i j) = fun _ _ : Fin 4 => w := by
        funext i j; rw [hall]; grind
      show PSD fun i j => 1 / 2 - w * Z i j
      rw [e]; exact psd_const (Std.le_of_lt hw)
    · rintro ⟨h, X, hX, ε, hε, hd⟩
      have hu := feasible_unique hX
      have zero : ∀ a b c d : K, a + b + c + d = 0 → qf Z (vec4 a b c d) = 0 := by
        intro a b c d hs
        have q1 := h.2 (vec4 a b c d)
        have q2 := hd.2 (vec4 a b c d)
        have e : qf (fun i j => X i j - ε * Z i j) (vec4 a b c d)
            = (a + b + c + d) * (a + b + c + d) / 2 - ε * qf Z (vec4 a b c d) := by
          rw [qf_vec4 hd.1, qf_vec4 h.1]; simp only [hu]; grind
        rw [e, hs] at q2
        have q3 : ε * qf Z (vec4 a b c d) ≤ ε * 0 := by grind
        have := le_of_mul_le hε q3
        grind
      have h0 : inner (comb 1 (-2) 0 (-2)) Z = 0 := by
        rw [w1 Z h, zero 1 0 (-1) 0 (by grind), zero 0 1 0 (-1) (by grind)]; grind
      exact ⟨⟨h, h0⟩, by rw [w2 Z h h0]; exact zero 1 (-1) 0 0 (by grind)⟩

/-- The same mask, seen as a matrix problem, has growth exponent exactly 2. -/
theorem triangular_growth_two (r s : Nat) :
    Growth (chainE 2) (unif K 2) (unif K 2) r s ↔ 2 * s ≤ r := chain_growth (by omega) r s

end
end QuotientDichotomy
