import PsdCorrCompletion.CrossLdDuality

/-!
# Every small part can be completed, the whole cannot

Two blocks of three variables. The cross block is observed off its diagonal, so three cells are
hidden. The observed cells form eight maximal cliques, all of size three.
-/

namespace PsdCorrCompletion

/-- The cross mask: only the three diagonal cells are hidden. -/
def offMask : RectMask 3 3 := fun i j => i != j

/-- Equal correlation `ρ` between three variables. -/
def equi (ρ : Rat) : Mat 3 := tri3 ρ ρ ρ
/-- Cross block with `r` off the diagonal. -/
def symCross (r x y z : Rat) : Rect 3 3 := mat [[x, r, r], [r, y, r], [r, r, z]]
/-- Cross block with `r` and `-r` arranged cyclically off the diagonal. -/
def curlCross (r x y z : Rat) : Rect 3 3 := mat [[x, r, -r], [-r, y, r], [r, -r, z]]

/-- The observed cells of the symmetric family. -/
def symPartial (ρ r : Rat) : Mat (3 + 3) := block (equi ρ) (symCross r 0 0 0) (equi ρ)
/-- The observed cells of the cyclic family. -/
def curlPartial (ρ r : Rat) : Mat (3 + 3) := block (equi ρ) (curlCross r 0 0 0) (equi ρ)

/-- The eight maximal cliques of observed cells. -/
def clique : Fin 8 → Fin 3 → Fin (3 + 3)
  | 0 => triple 0 1 2 | 1 => triple 3 4 5 | 2 => triple 0 1 5 | 3 => triple 0 2 4
  | 4 => triple 1 2 3 | 5 => triple 0 4 5 | 6 => triple 1 3 5 | 7 => triple 2 3 4

/-- The list is complete: every three vertices with all pairs observed are listed, and no four
vertices have all pairs observed. -/
theorem clique_complete :
    (∀ a b c : Fin (3 + 3), a < b → b < c → blockMask offMask a b = true →
      blockMask offMask a c = true → blockMask offMask b c = true →
        ∃ k, ∀ i, clique k i = triple a b c i) ∧
    ∀ a b c d : Fin (3 + 3), a < b → b < c → c < d → ¬ (blockMask offMask a b = true ∧
      blockMask offMask a c = true ∧ blockMask offMask a d = true ∧ blockMask offMask b c = true ∧
        blockMask offMask b d = true ∧ blockMask offMask c d = true) := by
  constructor <;> decide +kernel

theorem equi_isUnitDiag (ρ : Rat) : IsUnitDiag (equi ρ) := tri3_isUnitDiag _ _ _

theorem symCross_agrees (r x y z : Rat) : Agrees offMask (symCross r 0 0 0) (symCross r x y z) := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> intro h <;>
    first | rfl | exact absurd h (by decide)
theorem curlCross_agrees (r x y z : Rat) :
    Agrees offMask (curlCross r 0 0 0) (curlCross r x y z) := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> intro h <;>
    first | rfl | exact absurd h (by decide)

theorem eq_symCross {r : Rat} {X : Rect 3 3} (h : Agrees offMask (symCross r 0 0 0) X) :
    X = symCross r (X 0 0) (X 1 1) (X 2 2) := by
  funext i j
  revert i j
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> first | rfl | exact h _ _ (by decide)
theorem eq_curlCross {r : Rat} {X : Rect 3 3} (h : Agrees offMask (curlCross r 0 0 0) X) :
    X = curlCross r (X 0 0) (X 1 1) (X 2 2) := by
  funext i j
  revert i j
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> first | rfl | exact h _ _ (by decide)

theorem bilin_symCross (r x y z : Rat) (u v : Vec 3) :
    bilin u (symCross r x y z) v = x * u 0 * v 0 + y * u 1 * v 1 + z * u 2 * v 2 +
      r * (u 0 * v 1 + u 0 * v 2 + u 1 * v 0 + u 1 * v 2 + u 2 * v 0 + u 2 * v 1) := by
  simp [bilin, fsum_three, symCross, mat]; grind
theorem bilin_curlCross (r x y z : Rat) (u v : Vec 3) :
    bilin u (curlCross r x y z) v = x * u 0 * v 0 + y * u 1 * v 1 + z * u 2 * v 2 +
      r * (u 0 * v 1 - u 0 * v 2 - u 1 * v 0 + u 1 * v 2 + u 2 * v 0 - u 2 * v 1) := by
  simp [bilin, fsum_three, curlCross, mat]; grind

/-! ## Symmetric family -/

theorem pair_nonneg {k x y : Rat} (hk : k * k ≤ 1) : 0 ≤ x * x + y * y + 2 * k * x * y := by
  have h1 := sq_nonneg (x + k * y)
  have h2 := Rat.mul_nonneg (show 0 ≤ 1 - k * k by grind) (sq_nonneg y)
  grind

/-- With hidden cells `k (4ρ - 1) / 3` and observed cells `k (2 + ρ) / 3`, `|k| ≤ 1`, the matrix is
positive semidefinite. -/
theorem sym_primal {ρ k : Rat} (h1 : -1 / 2 < ρ) (h2 : ρ < 1) (hk : k * k ≤ 1) :
    IsPsd (block (equi ρ) (symCross (k * (2 + ρ) / 3) (k * (4 * ρ - 1) / 3)
      (k * (4 * ρ - 1) / 3) (k * (4 * ρ - 1) / 3)) (equi ρ)) := by
  refine ⟨block_isSym (tri3_isSym _ _ _) (tri3_isSym _ _ _) _, fun w => ?_⟩
  rw [quadForm_block, bilin_symCross, equi, quadForm_tri3, quadForm_tri3]
  generalize w (Fin.castAdd 3 0) = a
  generalize w (Fin.castAdd 3 1) = b
  generalize w (Fin.castAdd 3 2) = c
  generalize w (Fin.natAdd 3 0) = x
  generalize w (Fin.natAdd 3 1) = y
  generalize w (Fin.natAdd 3 2) = z
  have hk' : -k * -k ≤ 1 := by grind
  have p1 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (pair_nonneg (x := a - b) (y := x - y) hk')
  have p2 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (pair_nonneg (x := a - c) (y := x - z) hk')
  have p3 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (pair_nonneg (x := b - c) (y := y - z) hk')
  have p4 := Rat.mul_nonneg (show 0 ≤ 1 + 2 * ρ by grind)
    (pair_nonneg (x := a + b + c) (y := x + y + z) hk)
  grind

/-- **Exact threshold, symmetric family.** For `-1/2 < ρ < 1` a completion exists exactly when
`|r| ≤ (2 + ρ) / 3`. -/
theorem sym6_completable_iff {ρ : Rat} (h1 : -1 / 2 < ρ) (h2 : ρ < 1) (r : Rat) :
    Completable (blockMask offMask) (symPartial ρ r) ↔ -(2 + ρ) ≤ 3 * r ∧ 3 * r ≤ 2 + ρ := by
  rw [symPartial, completable_block_iff (equi_isUnitDiag ρ) (equi_isUnitDiag ρ)]
  constructor
  · intro ⟨X, hX, hP⟩
    rw [eq_symCross hX] at hP
    have q : ∀ u v : Vec 3, _ := fun u v => hP.2 (join u v)
    simp only [quadForm_block_join, bilin_symCross, equi, quadForm_tri3] at q
    have a1 := q (vec [1, 1, 1]) (vec [-1, -1, -1])
    have a2 := q (vec [1, -1, 0]) (vec [1, -1, 0])
    have a3 := q (vec [1, 1, -2]) (vec [1, 1, -2])
    have b1 := q (vec [1, 1, 1]) (vec [1, 1, 1])
    have b2 := q (vec [1, -1, 0]) (vec [-1, 1, 0])
    have b3 := q (vec [1, 1, -2]) (vec [-1, -1, 2])
    simp [vec] at a1 a2 a3 b1 b2 b3
    constructor <;> grind
  · intro ⟨h3, h4⟩
    have hk : 3 * r / (2 + ρ) * (2 + ρ) = 3 * r := by grind
    generalize 3 * r / (2 + ρ) = k at hk
    have hk1 : k ≤ 1 := Classical.byContradiction fun h => by
      have := Rat.mul_pos (show 0 < k - 1 by grind) (show 0 < 2 + ρ by grind); grind
    have hk2 : -1 ≤ k := Classical.byContradiction fun h => by
      have := Rat.mul_pos (show 0 < -1 - k by grind) (show 0 < 2 + ρ by grind); grind
    have hr : r = k * (2 + ρ) / 3 := by grind
    have hkk := Rat.mul_nonneg (show 0 ≤ 1 - k by grind) (show 0 ≤ 1 + k by grind)
    exact ⟨_, symCross_agrees _ _ _ _, hr ▸ sym_primal h1 h2 (by grind)⟩

/-- Three squares with weights `2/3, 1/2, 1/6`. -/
def symTerms : List (Rat × Vec (3 + 3)) :=
  [(2 / 3, join (vec [1, 1, 1]) (vec [-1, -1, -1])),
   (1 / 2, join (vec [1, -1, 0]) (vec [1, -1, 0])),
   (1 / 6, join (vec [1, 1, -2]) (vec [1, 1, -2]))]

theorem symTerms_weighted : Weighted symTerms := by
  intro t ht
  simp only [symTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp only <;> grind

theorem symTerms_pairing (ρ r : Rat) :
    frobInner (sosMat symTerms) (symPartial ρ r) = 4 * (2 + ρ - 3 * r) := by
  simp only [symTerms, frobInner_sosMat_cons, frobInner_sosMat_nil, symPartial,
    quadForm_block_join, bilin_symCross, equi, quadForm_tri3]
  simp [vec]; grind

/-- A 3-clique with equal entries `ρ`. -/
theorem tri_equal_pd {ρ : Rat} (h1 : -1 / 2 < ρ) (h2 : ρ < 1) : IsPd (tri3 ρ ρ ρ) := by
  refine ⟨tri3_isSym _ _ _, fun v ⟨i, hi⟩ => ?_⟩
  rw [quadForm_tri3]
  have e1 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (sq_nonneg (v 0 - v 1))
  have e2 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (sq_nonneg (v 0 - v 2))
  have e3 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (sq_nonneg (v 1 - v 2))
  have e4 := Rat.mul_nonneg (show 0 ≤ 1 + 2 * ρ by grind) (sq_nonneg (v 0 + v 1 + v 2))
  by_cases h01 : v 0 - v 1 = 0
  · by_cases h02 : v 0 - v 2 = 0
    · have h0 : v 0 + v 1 + v 2 ≠ 0 := fun h => by
        revert i
        refine fin3 ?_ ?_ ?_ <;> intro hi <;> grind
      have := Rat.mul_pos (show 0 < 1 + 2 * ρ by grind) (sq_pos h0)
      grind
    · have := Rat.mul_pos (show 0 < 1 - ρ by grind) (sq_pos h02); grind
  · have := Rat.mul_pos (show 0 < 1 - ρ by grind) (sq_pos h01); grind

theorem mixed_pos {ρ r x y z : Rat} (h2 : ρ < 1) (h3 : 2 * (r * r) < 1 + ρ)
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < x * x + y * y + z * z + 2 * (ρ * x * y + r * x * z + r * y * z) := by
  have e0 := sq_nonneg (z + r * x + r * y)
  have e1 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (sq_nonneg (x - y))
  have e2 := Rat.mul_nonneg (show 0 ≤ 1 + ρ - 2 * (r * r) by grind) (sq_nonneg (x + y))
  by_cases a : x - y = 0
  · by_cases b : x + y = 0
    · have hx : x = 0 := by grind
      have hy : y = 0 := by grind
      have := sq_pos (show z ≠ 0 by grind)
      subst hx hy; grind
    · have := Rat.mul_pos (show 0 < 1 + ρ - 2 * (r * r) by grind) (sq_pos b); grind
  · have := Rat.mul_pos (show 0 < 1 - ρ by grind) (sq_pos a); grind

theorem vec3_ne {v : Vec 3} : (∃ i, v i ≠ 0) → v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := fun ⟨i, hi⟩ => by
  revert i
  refine fin3 ?_ ?_ ?_ <;> intro h <;> simp [h]

theorem tri_left_pd {ρ r : Rat} (h2 : ρ < 1) (h3 : 2 * (r * r) < 1 + ρ) :
    IsPd (tri3 ρ r r) := ⟨tri3_isSym _ _ _, fun v hv => by
  have := mixed_pos (x := v 0) (y := v 1) (z := v 2) h2 h3 (vec3_ne hv)
  rw [quadForm_tri3]; grind⟩
theorem tri_right_pd {ρ r : Rat} (h2 : ρ < 1) (h3 : 2 * (r * r) < 1 + ρ) :
    IsPd (tri3 r r ρ) := ⟨tri3_isSym _ _ _, fun v hv => by
  have := mixed_pos (x := v 1) (y := v 2) (z := v 0) h2 h3 (by have := vec3_ne hv; grind)
  rw [quadForm_tri3]; grind⟩

theorem mat3_ext {A B : Mat 3} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- All eight observed cliques are positive definite whenever `r² < (1 + ρ) / 2`. -/
theorem sym6_cliques_pd {ρ r : Rat} (h1 : -1 / 2 < ρ) (h2 : ρ < 1) (h3 : 2 * (r * r) < 1 + ρ)
    (k : Fin 8) : IsPd (pick (symPartial ρ r) (clique k)) := by
  have hE := tri_equal_pd h1 h2
  have hL := tri_left_pd (r := r) h2 h3
  have hR := tri_right_pd (r := r) h2 h3
  have e : ∀ {A B : Mat 3}, IsPd B → (∀ i j, A i j = B i j) → IsPd A := fun h h' =>
    mat3_ext h' ▸ h
  match k with
  | 0 | 1 => exact e hE (by refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> rfl)
  | 2 | 3 | 4 => exact e hL (by refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> rfl)
  | 5 | 6 | 7 => exact e hR (by refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> rfl)

/-- **Symmetric family: local success, global failure, no duality gap.** For `-1/2 < ρ < 1`:
the three squares give a certificate with pairing `4 (2 + ρ - 3r)`; the clique limit `(1+ρ)/2` for
`r²` exceeds the global limit `((2+ρ)/3)²` by `(1-ρ)(1+2ρ)/18 > 0`; and for `r > (2+ρ)/3` the
largest shrinkage factor is `(2+ρ)/(3r)` and the least squared distance is `6 (r - (2+ρ)/3)²`, both
attained. The last lines give two numerical cases. -/
theorem sym6_cross_ld_exact_gap :
    (IsPsd (sosMat symTerms) ∧ Supported (blockMask offMask) (sosMat symTerms)) ∧
    (∀ ρ r : Rat, -1 / 2 < ρ → ρ < 1 →
      frobInner (sosMat symTerms) (symPartial ρ r) = 4 * (2 + ρ - 3 * r) ∧
      (1 + ρ) / 2 - (2 + ρ) / 3 * ((2 + ρ) / 3) = (1 - ρ) * (1 + 2 * ρ) / 18 ∧
      0 < (1 - ρ) * (1 + 2 * ρ) / 18 ∧
      IsPsd (block (equi ρ) (symCross ((2 + ρ) / 3) ((4 * ρ - 1) / 3) ((4 * ρ - 1) / 3)
        ((4 * ρ - 1) / 3)) (equi ρ)) ∧
      ((2 + ρ) / 3 < r →
        ¬ Completable (blockMask offMask) (symPartial ρ r) ∧
        Completable (blockMask offMask) (symPartial ρ ((2 + ρ) / (3 * r) * r)) ∧
        (∀ s, Completable (blockMask offMask) (symPartial ρ (s * r)) → s ≤ (2 + ρ) / (3 * r)) ∧
        (∀ X, IsPsd (block (equi ρ) X (equi ρ)) → 6 * ((r - (2 + ρ) / 3) * (r - (2 + ρ) / 3)) ≤
          frobNormSq (onMask offMask fun i j => X i j - symCross r 0 0 0 i j)) ∧
        ∀ x, frobNormSq (onMask offMask fun i j =>
          symCross ((2 + ρ) / 3) x x x i j - symCross r 0 0 0 i j) =
            6 * ((r - (2 + ρ) / 3) * (r - (2 + ρ) / 3)))) ∧
    ((∀ k, IsPd (pick (symPartial 0 (7 / 10)) (clique k))) ∧
      ¬ Completable (blockMask offMask) (symPartial 0 (7 / 10))) ∧
    ((∀ k, IsPd (pick (symPartial (1 / 4) (39 / 50)) (clique k))) ∧
      ¬ Completable (blockMask offMask) (symPartial (1 / 4) (39 / 50))) := by
  have hc : Supported offMask (cross (sosMat symTerms)) := by decide +kernel
  have hN : frobNormSq (cross (sosMat symTerms)) = 6 := by decide +kernel
  refine ⟨⟨sosMat_isPsd symTerms_weighted,
    supported_block (sosMat_isPsd symTerms_weighted).1 hc⟩, fun ρ r h1 h2 => ?_,
    ⟨sym6_cliques_pd (by grind) (by grind) (by grind), fun h => by
      have := (sym6_completable_iff (by grind) (by grind) _).1 h; grind⟩,
    ⟨sym6_cliques_pd (by grind) (by grind) (by grind), fun h => by
      have := (sym6_completable_iff (by grind) (by grind) _).1 h; grind⟩⟩
  refine ⟨symTerms_pairing ρ r, by grind, ?_, ?_, fun hr => ⟨fun h => ?_, ?_, fun s hs => ?_,
    fun X hX => ?_, fun x => ?_⟩⟩
  · have := Rat.mul_pos (show 0 < 1 - ρ by grind) (show 0 < 1 + 2 * ρ by grind); grind
  · have := sym_primal (k := 1) h1 h2 (by grind)
    rwa [show 1 * (2 + ρ) / 3 = (2 + ρ) / 3 by grind,
      show 1 * (4 * ρ - 1) / 3 = (4 * ρ - 1) / 3 by grind] at this
  · have := (sym6_completable_iff h1 h2 r).1 h; grind
  · have : (2 + ρ) / (3 * r) * r = (2 + ρ) / 3 := by grind
    rw [this]
    exact (sym6_completable_iff h1 h2 _).2 ⟨by grind, by grind⟩
  · have h3 := ((sym6_completable_iff h1 h2 _).1 hs).2
    have h4 : (2 + ρ) / (3 * r) * (3 * r) = 2 + ρ := by grind
    apply Classical.byContradiction
    intro h5
    have := Rat.mul_pos (show 0 < s - (2 + ρ) / (3 * r) by grind) (show 0 < 3 * r by grind)
    grind
  · have h3 := (cross_ld_per_locus_descent symTerms_weighted hc (by rw [hN]; decide +kernel)
      (equi ρ) (equi ρ) (symCross r 0 0 0)).2.2
    rw [← symPartial, symTerms_pairing, frobNormSq_smul, hN] at h3
    have := h3 (by grind) X hX
    grind
  · simp [frobNormSq, frobInner, fsum_three, onMask, offMask, symCross, mat]; grind

/-! ## Cyclic family -/

/-- **Exact threshold, cyclic family.** For `-1/2 ≤ ρ < 1` a completion exists exactly when
`3 r² ≤ (1 - ρ)²`, and then zeros on the hidden cells already work. -/
theorem skew6_completable_iff {ρ : Rat} (h1 : -1 / 2 ≤ ρ) (h2 : ρ < 1) (r : Rat) :
    Completable (blockMask offMask) (curlPartial ρ r) ↔ 3 * (r * r) ≤ (1 - ρ) * (1 - ρ) := by
  rw [curlPartial, completable_block_iff (equi_isUnitDiag ρ) (equi_isUnitDiag ρ)]
  constructor
  · intro ⟨X, hX, hP⟩
    rw [eq_curlCross hX] at hP
    have q : ∀ u v : Vec 3, _ := fun u v => hP.2 (join u v)
    simp only [quadForm_block_join, bilin_curlCross, equi, quadForm_tri3] at q
    have ht : r / (1 - ρ) * (1 - ρ) = r := by grind
    generalize r / (1 - ρ) = t at ht
    have a1 := q (vec [3 * t, -(3 * t), 0]) (vec [-1, -1, 2])
    have a2 := q (vec [t, t, -(2 * t)]) (vec [1, -1, 0])
    simp [vec] at a1 a2
    have a3 : 0 ≤ (12 * (t * t) + 4) * (1 - ρ) - 24 * t * r := by grind
    have a4 := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) a3
    have a5 : (1 - ρ) * ((12 * (t * t) + 4) * (1 - ρ) - 24 * t * r) =
        12 * ((t * (1 - ρ)) * (t * (1 - ρ))) + 4 * ((1 - ρ) * (1 - ρ)) -
          24 * (t * (1 - ρ)) * r := by grind
    rw [a5, ht] at a4; grind
  · intro h
    refine ⟨_, curlCross_agrees r 0 0 0, block_isSym (tri3_isSym _ _ _) (tri3_isSym _ _ _) _,
      fun w => ?_⟩
    rw [quadForm_block, bilin_curlCross, equi, quadForm_tri3, quadForm_tri3]
    generalize w (Fin.castAdd 3 0) = a
    generalize w (Fin.castAdd 3 1) = b
    generalize w (Fin.castAdd 3 2) = c
    generalize w (Fin.natAdd 3 0) = x
    generalize w (Fin.natAdd 3 1) = y
    generalize w (Fin.natAdd 3 2) = z
    refine nonneg_of_mul_nonneg (show 0 < 9 * (1 - ρ) by grind) ?_
    have s1 := sq_nonneg ((1 - ρ) * (2 * a - b - c) + 3 * r * (y - z))
    have s2 := sq_nonneg ((1 - ρ) * (2 * b - a - c) + 3 * r * (z - x))
    have s3 := sq_nonneg ((1 - ρ) * (2 * c - a - b) + 3 * r * (x - y))
    have hd : 0 ≤ (1 - ρ) * (1 - ρ) - 3 * (r * r) := by grind
    have s4 := Rat.mul_nonneg hd (sq_nonneg (x - y))
    have s5 := Rat.mul_nonneg hd (sq_nonneg (y - z))
    have s6 := Rat.mul_nonneg hd (sq_nonneg (x - z))
    have hs := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) (show 0 ≤ 1 + 2 * ρ by grind)
    have s7 := Rat.mul_nonneg hs (sq_nonneg (a + b + c))
    have s8 := Rat.mul_nonneg hs (sq_nonneg (x + y + z))
    grind

/-- Two squares, for any `t > 0`. -/
def curlTerms (t : Rat) : List (Rat × Vec (3 + 3)) :=
  [(1 / (6 * t), join (vec [3 * t, -(3 * t), 0]) (vec [-1, -1, 2])),
   (1 / (2 * t), join (vec [t, t, -(2 * t)]) (vec [1, -1, 0]))]

theorem inv_nonneg' {c : Rat} (h : 0 < c) : 0 ≤ 1 / c := by
  apply Classical.byContradiction
  intro h1
  have := Rat.mul_pos (show 0 < -(1 / c) by grind) h
  grind

theorem curlTerms_weighted {t : Rat} (ht : 0 < t) : Weighted (curlTerms t) := by
  intro p hp
  simp only [curlTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact inv_nonneg' (by grind)
  · exact inv_nonneg' (by grind)

/-- The cross block of the certificate does not depend on `t`. -/
theorem curlTerms_cross {t : Rat} (ht : 0 < t) :
    ∀ i j, cross (sosMat (curlTerms t)) i j = curlCross (-1) 0 0 0 i j := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    (simp only [cross, curlTerms, sosMat, join_l, join_r]; simp [vec, curlCross, mat]; try grind)

theorem curlTerms_supported {t : Rat} (ht : 0 < t) :
    Supported (blockMask offMask) (sosMat (curlTerms t)) := by
  refine supported_block (sosMat_isPsd (curlTerms_weighted ht)).1 fun i j h => ?_
  rw [curlTerms_cross ht]
  revert i j
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> intro h <;>
    first | rfl | exact absurd h (by decide)

theorem curlTerms_pairing {t : Rat} (ht : 0 < t) (ρ r : Rat) :
    frobInner (sosMat (curlTerms t)) (curlPartial ρ r) =
      (6 * t + 2 / t) * (1 - ρ) - 12 * r := by
  simp only [curlTerms, frobInner_sosMat_cons, frobInner_sosMat_nil, curlPartial,
    quadForm_block_join, bilin_curlCross, equi, quadForm_tri3]
  simp [vec]; grind

/-- The polynomial behind all six deletions. The hidden cells `± r/2` make the two columns
`(u, u', u'')` and `(w, w', w'')` orthogonal with equal length. -/
theorem skew_core {ρ r u u' u'' w w' w'' x y z p s : Rat} (h1 : 0 ≤ ρ) (h2 : ρ < 1)
    (h3 : 9 * (r * r) < 4 * ((1 - ρ) * (1 - ρ)))
    (hu : u * u + u' * u' + u'' * u'' = 9 / 4) (hw : w * w + w' * w' + w'' * w'' = 9 / 4)
    (huw : u * w + u' * w' + u'' * w'' = 0) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ p ≠ 0 ∨ s ≠ 0) :
    0 < x * x + y * y + z * z + p * p + s * s + 2 * (ρ * (x * y + x * z + y * z + p * s)) +
      2 * r * (p * (u * x + u' * y + u'' * z) + s * (w * x + w' * y + w'' * z)) := by
  have hc : 0 < 1 - ρ := by grind
  have e1 := sq_nonneg ((1 - ρ) * x + r * (p * u + s * w))
  have e2 := sq_nonneg ((1 - ρ) * y + r * (p * u' + s * w'))
  have e3 := sq_nonneg ((1 - ρ) * z + r * (p * u'' + s * w''))
  have hcr := Rat.mul_nonneg (show 0 ≤ 1 - ρ by grind) h1
  have e4 := Rat.mul_nonneg hcr (sq_nonneg (x + y + z))
  have e5 := Rat.mul_nonneg hcr (sq_nonneg (p + s))
  have hg : 0 < (1 - ρ) * (1 - ρ) - 9 / 4 * (r * r) := by grind
  have hcol : (p * u + s * w) * (p * u + s * w) + (p * u' + s * w') * (p * u' + s * w') +
      (p * u'' + s * w'') * (p * u'' + s * w'') = 9 / 4 * (p * p + s * s) := by
    have : (p * u + s * w) * (p * u + s * w) + (p * u' + s * w') * (p * u' + s * w') +
      (p * u'' + s * w'') * (p * u'' + s * w'') =
        (p * p) * (u * u + u' * u' + u'' * u'') + (s * s) * (w * w + w' * w' + w'' * w'') +
          2 * (p * s) * (u * w + u' * w' + u'' * w'') := by grind
    rw [this, hu, hw, huw]; grind
  refine pos_of_mul_pos hc ?_
  have e6 : (1 - ρ) * (x * x + y * y + z * z + p * p + s * s +
      2 * (ρ * (x * y + x * z + y * z + p * s)) +
      2 * r * (p * (u * x + u' * y + u'' * z) + s * (w * x + w' * y + w'' * z))) =
      ((1 - ρ) * x + r * (p * u + s * w)) * ((1 - ρ) * x + r * (p * u + s * w)) +
      ((1 - ρ) * y + r * (p * u' + s * w')) * ((1 - ρ) * y + r * (p * u' + s * w')) +
      ((1 - ρ) * z + r * (p * u'' + s * w'')) * ((1 - ρ) * z + r * (p * u'' + s * w'')) +
      (1 - ρ) * ρ * ((x + y + z) * (x + y + z)) + (1 - ρ) * ρ * ((p + s) * (p + s)) +
      ((1 - ρ) * (1 - ρ)) * (p * p + s * s) -
      (r * r) * ((p * u + s * w) * (p * u + s * w) + (p * u' + s * w') * (p * u' + s * w') +
        (p * u'' + s * w'') * (p * u'' + s * w'')) := by grind
  rw [e6, hcol]
  by_cases hp : p = 0
  · by_cases hs : s = 0
    · subst hp hs
      have hcc := Rat.mul_pos hc hc
      have f1 := Rat.mul_nonneg (show 0 ≤ (1 - ρ) * (1 - ρ) by grind) (sq_nonneg x)
      have f2 := Rat.mul_nonneg (show 0 ≤ (1 - ρ) * (1 - ρ) by grind) (sq_nonneg y)
      have f3 := Rat.mul_nonneg (show 0 ≤ (1 - ρ) * (1 - ρ) by grind) (sq_nonneg z)
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · have := Rat.mul_pos hcc (sq_pos (show z ≠ 0 by grind)); grind
        · have := Rat.mul_pos hcc (sq_pos hy); grind
      · have := Rat.mul_pos hcc (sq_pos hx); grind
    · have f1 := Rat.mul_pos hg (sq_pos hs)
      have f2 := Rat.mul_nonneg (show 0 ≤ (1 - ρ) * (1 - ρ) - 9 / 4 * (r * r) by grind)
        (sq_nonneg p)
      grind
  · have f1 := Rat.mul_pos hg (sq_pos hp)
    have f2 := Rat.mul_nonneg (show 0 ≤ (1 - ρ) * (1 - ρ) - 9 / 4 * (r * r) by grind)
      (sq_nonneg s)
    grind

/-- The hidden cells used after deleting vertex `a`. -/
def skewFill (r : Rat) : Fin 6 → Rect 3 3
  | 0 => curlCross r 0 (-(r / 2)) (r / 2)
  | 1 => curlCross r (r / 2) 0 (-(r / 2))
  | 2 => curlCross r (-(r / 2)) (r / 2) 0
  | 3 => curlCross r 0 (r / 2) (-(r / 2))
  | 4 => curlCross r (-(r / 2)) 0 (r / 2)
  | 5 => curlCross r (r / 2) (-(r / 2)) 0

theorem vec5_ne {v : Vec 5} :
    (∃ i, v i ≠ 0) → v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0 := fun ⟨i, hi⟩ => by
  revert i
  refine fin5 ?_ ?_ ?_ ?_ ?_ <;> intro h <;> simp [h]

/-- The five vertices that remain after deleting vertex `a`. -/
def keep (a : Fin 6) : Fin 5 → Fin (3 + 3) := skip (n := 5) a

/-- Explicit entries of the six matrices of order five. -/
def skewFive (ρ r : Rat) : Fin 6 → Mat 5
  | 0 => mat [[1, ρ, -r, -(r / 2), r], [ρ, 1, r, -r, r / 2], [-r, r, 1, ρ, ρ],
      [-(r / 2), -r, ρ, 1, ρ], [r, r / 2, ρ, ρ, 1]]
  | 1 => mat [[1, ρ, r / 2, r, -r], [ρ, 1, r, -r, -(r / 2)], [r / 2, r, 1, ρ, ρ],
      [r, -r, ρ, 1, ρ], [-r, -(r / 2), ρ, ρ, 1]]
  | 2 => mat [[1, ρ, -(r / 2), r, -r], [ρ, 1, -r, r / 2, r], [-(r / 2), -r, 1, ρ, ρ],
      [r, r / 2, ρ, 1, ρ], [-r, r, ρ, ρ, 1]]
  | 3 => mat [[1, ρ, ρ, r, -r], [ρ, 1, ρ, r / 2, r], [ρ, ρ, 1, -r, -(r / 2)],
      [r, r / 2, -r, 1, ρ], [-r, r, -(r / 2), ρ, 1]]
  | 4 => mat [[1, ρ, ρ, -(r / 2), -r], [ρ, 1, ρ, -r, r], [ρ, ρ, 1, r, r / 2],
      [-(r / 2), -r, r, 1, ρ], [-r, r, r / 2, ρ, 1]]
  | 5 => mat [[1, ρ, ρ, r / 2, r], [ρ, 1, ρ, -r, -(r / 2)], [ρ, ρ, 1, r, -r],
      [r / 2, -r, r, 1, ρ], [r, -(r / 2), -r, ρ, 1]]

theorem skewFive_eq (ρ r : Rat) (a : Fin 6) :
    pick (block (equi ρ) (skewFill r a) (equi ρ)) (keep a) = skewFive ρ r a := by
  funext i j
  revert a i j
  refine fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin5 ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5 ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem skewFive_pos {ρ r : Rat} (h1 : 0 ≤ ρ) (h2 : ρ < 1)
    (h3 : 9 * (r * r) < 4 * ((1 - ρ) * (1 - ρ))) (a : Fin 6) (v : Vec 5) (hv : ∃ i, v i ≠ 0) :
    0 < quadForm (skewFive ρ r a) v := by
  have h := vec5_ne hv
  match a with
  | 0 =>
    have := skew_core (u := -1) (u' := -1 / 2) (u'' := 1) (w := 1) (w' := -1) (w'' := 1 / 2)
      (x := v 2) (y := v 3) (z := v 4) (p := v 0) (s := v 1) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind
  | 1 =>
    have := skew_core (u := 1 / 2) (u' := 1) (u'' := -1) (w := 1) (w' := -1) (w'' := -1 / 2)
      (x := v 2) (y := v 3) (z := v 4) (p := v 0) (s := v 1) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind
  | 2 =>
    have := skew_core (u := -1 / 2) (u' := 1) (u'' := -1) (w := -1) (w' := 1 / 2) (w'' := 1)
      (x := v 2) (y := v 3) (z := v 4) (p := v 0) (s := v 1) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind
  | 3 =>
    have := skew_core (u := 1) (u' := 1 / 2) (u'' := -1) (w := -1) (w' := 1) (w'' := -1 / 2)
      (x := v 0) (y := v 1) (z := v 2) (p := v 3) (s := v 4) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind
  | 4 =>
    have := skew_core (u := -1 / 2) (u' := -1) (u'' := 1) (w := -1) (w' := 1) (w'' := 1 / 2)
      (x := v 0) (y := v 1) (z := v 2) (p := v 3) (s := v 4) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind
  | 5 =>
    have := skew_core (u := 1 / 2) (u' := -1) (u'' := 1) (w := 1) (w' := -1 / 2) (w'' := -1)
      (x := v 0) (y := v 1) (z := v 2) (p := v 3) (s := v 4) h1 h2 h3
      (by grind) (by grind) (by grind) (by grind)
    simp [quadForm, fsum_five, skewFive, mat]; grind

/-- **Any five of the six variables can be completed** when `0 ≤ ρ < 1` and `|r| < 2(1-ρ)/3`. -/
theorem skew6_drop_one_completable {ρ r : Rat} (h1 : 0 ≤ ρ) (h2 : ρ < 1)
    (h3 : 9 * (r * r) < 4 * ((1 - ρ) * (1 - ρ))) (a : Fin 6) :
    StrictlyCompletable (pick (blockMask offMask) (keep a)) (pick (curlPartial ρ r) (keep a)) := by
  have hA : Agrees offMask (curlCross r 0 0 0) (skewFill r a) := by
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact curlCross_agrees _ _ _ _
  have hs : IsSym (block (equi ρ) (skewFill r a) (equi ρ)) :=
    block_isSym (tri3_isSym _ _ _) (tri3_isSym _ _ _) _
  refine ⟨pick (block (equi ρ) (skewFill r a) (equi ρ)) (keep a), ⟨pick_isSym hs _, ?_⟩,
    pick_isUnitDiag (block_isUnitDiag (equi_isUnitDiag ρ) (equi_isUnitDiag ρ) _) _,
    pick_agrees (block_agrees hA) _⟩
  rw [skewFive_eq]
  exact skewFive_pos h1 h2 h3 a

/-- **Cyclic family: every five variables can be completed, all six cannot.** The two squares
`curlTerms t` give a certificate for every `t > 0`. At `ρ = 0, r = 3/5` and at `ρ = 1/4, r = 9/20`
each of the six matrices of order five has a positive definite completion and the full matrix has
none. Shrinking the first example by `s` can only help when `s ≤ 485/504`. -/
theorem skew6_all_5x5_local_vs_6x6_global :
    (∀ t ρ r : Rat, 0 < t → IsPsd (sosMat (curlTerms t)) ∧
      Supported (blockMask offMask) (sosMat (curlTerms t)) ∧
      frobInner (sosMat (curlTerms t)) (curlPartial ρ r) =
        (6 * t + 2 / t) * (1 - ρ) - 12 * r) ∧
    ((∀ a, StrictlyCompletable (pick (blockMask offMask) (keep a))
        (pick (curlPartial 0 (3 / 5)) (keep a))) ∧
      frobInner (sosMat (curlTerms (3 / 5))) (curlPartial 0 (3 / 5)) = -4 / 15 ∧
      ¬ Completable (blockMask offMask) (curlPartial 0 (3 / 5)) ∧
      ∀ s, Completable (blockMask offMask) (curlPartial 0 (s * (3 / 5))) →
        s ≤ 26 / 27 ∧ s ≤ 485 / 504) ∧
    ((∀ a, StrictlyCompletable (pick (blockMask offMask) (keep a))
        (pick (curlPartial (1 / 4) (9 / 20)) (keep a))) ∧
      frobInner (sosMat (curlTerms (3 / 5))) (curlPartial (1 / 4) (9 / 20)) = -1 / 5 ∧
      ¬ Completable (blockMask offMask) (curlPartial (1 / 4) (9 / 20))) := by
  have hb : ∀ t : Rat, 0 < t → ∀ s, Completable (blockMask offMask) (curlPartial 0 (s * (3 / 5))) →
      0 ≤ (6 * t + 2 / t) * (1 - 0) - 12 * (s * (3 / 5)) := fun t ht s ⟨X, hX⟩ => by
    have h := frobInner_sosMat_nonneg (curlTerms_weighted ht) hX.psd
    rwa [frobInner_agrees (curlTerms_supported ht) hX.agrees, curlTerms_pairing ht] at h
  refine ⟨fun t ρ r ht => ⟨sosMat_isPsd (curlTerms_weighted ht), curlTerms_supported ht,
    curlTerms_pairing ht ρ r⟩,
    ⟨skew6_drop_one_completable (by grind) (by grind) (by grind),
      by rw [curlTerms_pairing (by grind)]; grind, fun h => ?_, fun s hs => ⟨?_, ?_⟩⟩,
    skew6_drop_one_completable (by grind) (by grind) (by grind),
    by rw [curlTerms_pairing (by grind)]; grind, fun h => ?_⟩
  · have := (skew6_completable_iff (by grind) (by grind) _).1 h; grind
  · have := hb (3 / 5) (by grind) s hs; grind
  · have := hb (4 / 7) (by grind) s hs; grind
  · have := (skew6_completable_iff (by grind) (by grind) _).1 h; grind

/-! ## Two different blocks with decaying correlations -/

/-- Correlations `1/2, 1/4` at distance one and two. -/
def toepA : Mat 3 := tri3 (1 / 2) (1 / 4) (1 / 2)
/-- Correlations `3/5, 9/25` at distance one and two. -/
def toepB : Mat 3 := tri3 (3 / 5) (9 / 25) (3 / 5)
/-- The observed cells. -/
def toepPartial (r : Rat) : Mat (3 + 3) := block toepA (curlCross r 0 0 0) toepB

/-- Two squares with weights `5/11` and `5/7`. -/
def toepTerms : List (Rat × Vec (3 + 3)) :=
  [(5 / 11, join (vec [11 / 10, 0, -11 / 10]) (vec [11 / 10, -19 / 10, 11 / 10])),
   (5 / 7, join (vec [77 / 100, -133 / 100, 77 / 100]) (vec [-1, 0, 1]))]

theorem toepTerms_weighted : Weighted toepTerms := by
  intro t ht
  simp only [toepTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only <;> grind

theorem toepTerms_pairing (r : Rat) :
    frobInner (sosMat toepTerms) (toepPartial r) = 1064277 / 308000 - 12 * r := by
  simp only [toepTerms, frobInner_sosMat_cons, frobInner_sosMat_nil, toepPartial,
    quadForm_block_join, bilin_curlCross, toepA, toepB, quadForm_tri3]
  simp [vec]; grind

/-- **A bracket for unequal blocks.** At `r = 7/25` zeros on the hidden cells give a positive
definite matrix. For every `r ≥ 29/100` there is no completion, although at `r = 29/100` all eight
cliques are positive definite. The certificate weighs cells differently: `19/20` next to the hidden
diagonal and `11/10` in the corners. Moving the observed cells at `r = 7/20` by `7/100` times these
weights gives a positive definite matrix. -/
theorem toeplitz_ar1_hetero_bracket :
    IsPd (toepPartial (7 / 25)) ∧
    ((∀ k, IsPd (pick (toepPartial (29 / 100)) (clique k))) ∧
      IsPsd (sosMat toepTerms) ∧ Supported (blockMask offMask) (sosMat toepTerms) ∧
      cross (sosMat toepTerms) 0 1 = -19 / 20 ∧ cross (sosMat toepTerms) 0 2 = 11 / 10 ∧
      frobInner (sosMat toepTerms) (toepPartial (29 / 100)) = -7563 / 308000) ∧
    (∀ r, 29 / 100 ≤ r → ¬ Completable (blockMask offMask) (toepPartial r)) ∧
    (∀ s, Completable (blockMask offMask) (toepPartial (s * (29 / 100))) → s ≤ 354759 / 357280) ∧
    IsPd (block toepA
      (fun i j => curlCross (7 / 20) 0 0 0 i j + 7 / 100 * cross (sosMat toepTerms) i j) toepB) := by
  have hs : Supported (blockMask offMask) (sosMat toepTerms) := by decide +kernel
  have hb : ∀ r, Completable (blockMask offMask) (toepPartial r) →
      0 ≤ 1064277 / 308000 - 12 * r := fun r ⟨X, hX⟩ => by
    have h := frobInner_sosMat_nonneg toepTerms_weighted hX.psd
    rwa [frobInner_agrees hs hX.agrees, toepTerms_pairing] at h
  refine ⟨by decide +kernel, ⟨by decide +kernel, sosMat_isPsd toepTerms_weighted, hs,
    by decide +kernel, by decide +kernel, by rw [toepTerms_pairing]; grind⟩,
    fun r hr h => ?_, fun s h => ?_, by decide +kernel⟩
  · have := hb r h; grind
  · have := hb _ h; grind

end PsdCorrCompletion
