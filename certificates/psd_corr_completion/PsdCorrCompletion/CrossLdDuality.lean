import PsdCorrCompletion.ExactTest

/-!
# Two known blocks and a partly observed cross block

The blocks `A` and `B` are known and the cross block is observed on a mask `W`.
-/

namespace PsdCorrCompletion

variable {m n k : Nat}

theorem quadForm_smul (A : Mat n) (c : Rat) (v : Vec n) :
    quadForm A (fun i => c * v i) = c * c * quadForm A v := by
  rw [quadForm, quadForm, ← dsum_mul_left]
  exact dsum_congr fun i j => by grind

theorem bilin_smul (X : Rect m n) (c d : Rat) (u : Vec m) (v : Vec n) :
    bilin (fun i => c * u i) X (fun j => d * v j) = c * d * bilin u X v := by
  rw [bilin, bilin, ← dsum_mul_left]
  exact dsum_congr fun i j => by grind

/-- Agreement of the cross blocks is agreement of the block matrices on the observed cells. -/
theorem block_agrees {W : RectMask m n} {A : Mat m} {B : Mat n} {M X : Rect m n}
    (h : Agrees W M X) : Agrees (blockMask W) (block A M B) (block A X B) :=
  forall_block (fun i j _ => by simp) (fun i j h1 => by simpa using h i j (by simpa using h1))
    (fun i j h1 => by simpa using h j i (by simpa using h1)) (fun i j _ => by simp)

/-- `∑ uₐᵀ X vₐ` is the pairing of `∑ uₐ vₐᵀ` with `X`. -/
theorem sum_bilin (U : Fin k → Vec m) (V : Fin k → Vec n) (X : Rect m n) :
    (∑ a, bilin (U a) X (V a)) = frobInner (fun i j => ∑ a, (U a i * V a j)) X := by
  simp only [bilin, frobInner]
  rw [fsum_comm]
  refine fsum_congr fun i => ?_
  rw [fsum_comm]
  refine fsum_congr fun j => ?_
  rw [← fsum_mul_right]
  exact fsum_congr fun a => by grind

/-- **Cross block bound without square roots.** If `∑ uₐ vₐᵀ` is zero on every hidden cell, each
positive semidefinite completion forces
`(∑ uₐᵀ M vₐ)² ≤ (∑ uₐᵀ A uₐ) (∑ vₐᵀ B vₐ)`. The left side uses observed cells only. -/
theorem cross_ld_zero_sqrt_wall {W : RectMask m n} {A : Mat m} {B : Mat n} {M X : Rect m n}
    (U : Fin k → Vec m) (V : Fin k → Vec n)
    (hS : Supported W fun i j => ∑ a, (U a i * V a j)) (hX : Agrees W M X)
    (hP : IsPsd (block A X B)) :
    (∑ a, bilin (U a) M (V a)) * (∑ a, bilin (U a) M (V a)) ≤
      (∑ a, quadForm A (U a)) * ∑ a, quadForm B (V a) := by
  have h0 : (∑ a, bilin (U a) M (V a)) = ∑ a, bilin (U a) X (V a) := by
    rw [sum_bilin, sum_bilin, frobInner_agrees hS hX]
  rw [h0]
  apply discriminant
  intro t s
  have h := fsum_nonneg fun a => hP.2 (join (fun i => t * U a i) fun j => s * V a j)
  have e : (∑ a, quadForm (block A X B) (join (fun i => t * U a i) fun j => s * V a j)) =
      t * t * (∑ a, quadForm A (U a)) + 2 * (t * s) * (∑ a, bilin (U a) X (V a)) +
        s * s * ∑ a, quadForm B (V a) := by
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_mul_left, ← fsum_add, ← fsum_add]
    refine fsum_congr fun a => ?_
    rw [quadForm_block_join, quadForm_smul, quadForm_smul, bilin_smul]; grind
  rwa [e] at h

/-- Reading the bound backwards: a violated bound rules out every completion. -/
theorem cross_ld_wall_refutes {W : RectMask m n} {A : Mat m} {B : Mat n} {M : Rect m n}
    (hA : IsUnitDiag A) (hB : IsUnitDiag B) (U : Fin k → Vec m) (V : Fin k → Vec n)
    (hS : Supported W fun i j => ∑ a, (U a i * V a j))
    (h : (∑ a, quadForm A (U a)) * (∑ a, quadForm B (V a)) <
      (∑ a, bilin (U a) M (V a)) * ∑ a, bilin (U a) M (V a)) :
    ¬ Completable (blockMask W) (block A M B) := fun hc => by
  obtain ⟨X, h1, h2⟩ := (completable_block_iff hA hB).1 hc
  have := cross_ld_zero_sqrt_wall U V hS h1 h2
  grind

/-- **The shortest repair a certificate allows.** Let `Z = ∑ w v vᵀ` with cross block `C`, zero on
hidden cells. Moving the observed cells from `M` to `M + t C` raises the pairing by `2 t ‖C‖²`. The
step `t⋆ = -⟨Z, M⟩ / (2 ‖C‖²)` makes it zero, and when `⟨Z, M⟩ < 0` no positive semidefinite matrix
with the same blocks is closer to `M` on the observed cells than that step. -/
theorem cross_ld_per_locus_descent {W : RectMask m n} {l : List (Rat × Vec (m + n))}
    (hl : Weighted l) (hS : Supported W (cross (sosMat l)))
    (hC : 0 < frobNormSq (cross (sosMat l))) (A : Mat m) (B : Mat n) (M : Rect m n) :
    let C := cross (sosMat l)
    let val := frobInner (sosMat l) (block A M B)
    let step := -val / (2 * frobNormSq C)
    (∀ t, frobInner (sosMat l) (block A (fun i j => M i j + t * C i j) B) =
        val + 2 * t * frobNormSq C) ∧
      frobInner (sosMat l) (block A (fun i j => M i j + step * C i j) B) = 0 ∧
      (val < 0 → ∀ X, IsPsd (block A X B) →
        frobNormSq (fun i j => step * C i j) ≤
          frobNormSq (onMask W fun i j => X i j - M i j)) := by
  intro C val step
  have hsym := (sosMat_isPsd hl).1
  have h1 : ∀ t, frobInner (sosMat l) (block A (fun i j => M i j + t * C i j) B) =
      val + 2 * t * frobNormSq C := fun t => by
    have : frobInner C (fun i j => M i j + t * C i j) = frobInner C M + t * frobNormSq C := by
      rw [frobInner_add_right, frobInner_smul_right]; rfl
    simp only [val]
    rw [frobInner_block _ _ _ hsym, frobInner_block _ _ _ hsym, this]; grind
  have hs : step * (2 * frobNormSq C) = -val := by simp only [step]; grind
  refine ⟨h1, by rw [h1]; grind, fun hneg X hX => ?_⟩
  have h2 := frobInner_sosMat_nonneg hl hX
  have h3 : frobInner C X = frobInner C M + frobInner C (onMask W fun i j => X i j - M i j) := by
    rw [← frobInner_add_right]
    refine frobInner_congr fun i j => ?_
    cases h : W i j with
    | true => simp only [onMask, h, ite_true]; grind
    | false => rw [show C i j = 0 from hS i j h]; grind
  have h4 : val + 2 * frobInner C (onMask W fun i j => X i j - M i j) ≥ 0 := by
    rw [frobInner_block _ _ _ hsym] at h2
    simp only [val]
    rw [frobInner_block _ _ _ hsym]; grind
  have h5 := frob_cauchy_schwarz C (onMask W fun i j => X i j - M i j)
  have h6 := sq_le_sq (x := -val) (by grind)
    (show -val ≤ 2 * frobInner C (onMask W fun i j => X i j - M i j) by grind)
  rw [frobNormSq_smul]
  generalize frobNormSq (onMask W fun i j => X i j - M i j) = d at *
  generalize frobNormSq C = c at *
  have h7 : 0 ≤ 4 * c * (d - step * step * c) := by rw [← hs] at h6; grind
  have := nonneg_of_mul_nonneg (show 0 < 4 * c by grind) h7
  grind

end PsdCorrCompletion
