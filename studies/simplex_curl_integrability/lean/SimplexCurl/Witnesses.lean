import SimplexCurl.Potential
import SimplexCurl.Mixture

/-!
# Exact examples

Every number here is a rational checked by the Lean kernel.
-/

namespace SimplexCurl

/-- A matrix from its rows. Missing entries are zero. -/
def ofRows {n : Nat} (rows : List (List Rat)) : Mat n :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-! ## Four sites on a line and on a ring -/

/-- Four sites on a line; the link halves with each unit of distance. -/
def pathKernel : Mat 4 := fun i j => 1 / 2 ^ ((i.val - j.val) + (j.val - i.val))

/-- Four sites on a ring, same rule with ring distance. -/
def ringKernel : Mat 4 := fun i j =>
  1 / 2 ^ min ((i.val - j.val) + (j.val - i.val)) (4 - ((i.val - j.val) + (j.val - i.val)))

theorem pathKernel_symm : IsSymm pathKernel := by unfold IsSymm; decide +kernel

theorem path_rowSums : rowSum pathKernel 0 = 15 / 8 ∧ rowSum pathKernel 1 = 9 / 4 ∧
    rowSum pathKernel 2 = 9 / 4 ∧ rowSum pathKernel 3 = 15 / 8 := by decide +kernel

theorem path_curl : curl (rowNormalize pathKernel) 0 1 2 = 1 / 45 := by decide +kernel

/-- The line has no potential, near any point and at any scale. -/
theorem path_no_potential (p : Vec 4) (hp : sum p = 1) (r : Rat) (hr : 0 < r) :
    ¬ ∃ F, IsPotentialNear (rowNormalize pathKernel) F p r :=
  no_potential_near _ 0 1 2 (by rw [path_curl]; decide +kernel) p hp r hr

/-- The line is still reversible, as every single kernel is. -/
theorem path_reversible : Reversible (rowNormalize pathKernel) :=
  scaleRows_isReversible _ pathKernel_symm _ (by decide +kernel)

theorem ringKernel_symm : IsSymm ringKernel := by unfold IsSymm; decide +kernel

theorem ring_zeroCurl : ZeroCurl (rowNormalize ringKernel) :=
  zeroCurl_of_constant_weight _ ringKernel_symm _ (by decide +kernel)

theorem ring_potential : ∃ F : Vec 4 → Rat, ∀ x y, sum x = 1 → sum y = 1 →
    F y - F x = work (rowNormalize ringKernel) x y :=
  (zeroCurl_iff_potential _).1 ring_zeroCurl

/-! ## A field that mixes a normalized and an unnormalized kernel -/

/-- The normalized line kernel minus the squared entries of the plain line kernel. -/
def mixedField : Mat 4 := fun i j =>
  rowNormalize pathKernel i j - pathKernel i j * pathKernel i j

theorem mixedField_curl : curl mixedField 0 1 2 = 1 / 45 := by decide +kernel

/-- Weighting by the row sums of the line kernel leaves curl `9/128`. -/
theorem mixedField_weighted_curl :
    curl (fun i j => rowSum pathKernel i * mixedField i j) 0 1 2 = 9 / 128 := by decide +kernel

/-- No positive row weights make the mixed field symmetric. -/
theorem mixedField_not_reversible : ¬ Reversible mixedField := fun h =>
  absurd (cycleGap_of_reversible _ h 0 1 2) (by decide +kernel)

/-- Other weights do remove its tangent curl, so `9/128` belongs to one choice of weights. -/
theorem mixedField_repaired :
    ZeroCurl (fun i j => ofRows (n := 4) [[55, 39, 39, 55]] 0 i * mixedField i j) := by
  unfold ZeroCurl; decide +kernel

theorem mixedField_weightedPotential : WeightedPotential mixedField :=
  ⟨ofRows (n := 4) [[55, 39, 39, 55]] 0, by decide +kernel, mixedField_repaired⟩

/-- Charging the transpose as well removes the curl without any weights. -/
theorem mixedField_transpose_repair : ZeroCurl (fun i j => mixedField i j + mixedField j i) :=
  zeroCurl_add_transpose _

/-! ## Two positive kernels whose mixtures cannot be repaired -/

def kernelP : Mat 3 := ofRows [[4, 1, 2], [1, 1, 3], [2, 3, 1]]
def kernelQ : Mat 3 := ofRows [[1, 3, 2], [3, 4, 1], [2, 1, 1]]

theorem kernelP_symm : IsSymm kernelP := by unfold IsSymm; decide +kernel
theorem kernelQ_symm : IsSymm kernelQ := by unfold IsSymm; decide +kernel
theorem kernelP_pos : ∀ i j, 0 < kernelP i j := by decide +kernel
theorem kernelQ_pos : ∀ i j, 0 < kernelQ i j := by decide +kernel

theorem kernelP_reversible : Reversible (rowNormalize kernelP) :=
  scaleRows_isReversible _ kernelP_symm _ (by decide +kernel)
theorem kernelQ_reversible : Reversible (rowNormalize kernelQ) :=
  scaleRows_isReversible _ kernelQ_symm _ (by decide +kernel)

theorem mixture_crossGaps :
    crossGap (rowNormalize kernelP) (rowNormalize kernelQ) 0 1 2 = 1 / 21 ∧
    crossGap (rowNormalize kernelQ) (rowNormalize kernelP) 0 1 2 = 31 / 420 := by decide +kernel

theorem mixture_cycleGap (u v : Rat) :
    cycleGap (mix u (rowNormalize kernelP) v (rowNormalize kernelQ)) 0 1 2 =
      u * v * (u * (1 / 21) + v * (31 / 420)) := by
  rw [cycleGap_mix_of_reversible u v _ _ kernelP_reversible kernelQ_reversible,
    mixture_crossGaps.1, mixture_crossGaps.2]

/-- Each part is reversible. No mixture with two positive shares is. -/
theorem mixture_never_reversible (u v : Rat) (hu : 0 < u) (hv : 0 < v) :
    ¬ Reversible (mix u (rowNormalize kernelP) v (rowNormalize kernelQ)) := fun h => by
  have z := cycleGap_of_reversible _ h 0 1 2
  rw [mixture_cycleGap] at z
  have := Rat.mul_pos (Rat.mul_pos hu hv)
    (show 0 < u * (1 / 21) + v * (31 / 420) by grind)
  grind

theorem mixture_curl (u v : Rat) :
    curl (mix u (rowNormalize kernelP) v (rowNormalize kernelQ)) 0 1 2 =
      19 / 210 * u + 1 / 6 * v := by
  have a : curl (rowNormalize kernelP) 0 1 2 = 19 / 210 := by decide +kernel
  have b : curl (rowNormalize kernelQ) 0 1 2 = 1 / 6 := by decide +kernel
  have : curl (mix u (rowNormalize kernelP) v (rowNormalize kernelQ)) 0 1 2 =
      u * curl (rowNormalize kernelP) 0 1 2 + v * curl (rowNormalize kernelQ) 0 1 2 := by
    unfold curl mix; grind
  rw [this, a, b]; grind

/-- No mixture with positive shares has an unweighted potential either. -/
theorem mixture_no_potential (u v : Rat) (hu : 0 < u) (hv : 0 < v) (p : Vec 3)
    (hp : sum p = 1) (r : Rat) (hr : 0 < r) :
    ¬ ∃ F, IsPotentialNear (mix u (rowNormalize kernelP) v (rowNormalize kernelQ)) F p r :=
  no_potential_near _ 0 1 2 (by rw [mixture_curl]; grind) p hp r hr

/-- At equal shares each site prefers the next, in a cycle. -/
theorem mixture_preferenceCycle :
    PreferenceCycle (mix (1 / 2) (rowNormalize kernelP) (1 / 2) (rowNormalize kernelQ)) 0 1 2 := by
  unfold PreferenceCycle; decide +kernel

/-- So at equal shares no positive row weights whatsoever give a potential. -/
theorem mixture_no_weightedPotential :
    ¬ WeightedPotential (mix (1 / 2) (rowNormalize kernelP) (1 / 2) (rowNormalize kernelQ)) :=
  no_weightedPotential_of_preferenceCycle _ 0 1 2 mixture_preferenceCycle

/-! ## Compatible kernels that are proportional in neither sense -/

def kernelR : Mat 3 := ofRows [[1, 1, 1], [1, 1, 2], [1, 2, 3]]
def kernelS : Mat 3 := ofRows [[3, 2, 1], [2, 1, 1], [1, 1, 1]]

/-- All weight ratios differ and all kernel ratios differ on the triangle. -/
theorem kernelRS_ratios :
    rowSum kernelR 0 / rowSum kernelS 0 = 1 / 2 ∧ rowSum kernelR 1 / rowSum kernelS 1 = 1 ∧
    rowSum kernelR 2 / rowSum kernelS 2 = 2 ∧ kernelS 0 1 / kernelR 0 1 = 2 ∧
    kernelS 1 2 / kernelR 1 2 = 1 / 2 ∧ kernelS 2 0 / kernelR 2 0 = 1 := by decide +kernel

/-- Yet every positive mixture stays reversible, through the third compatible case. -/
theorem kernelRS_always_reversible (u v : Rat) (hu : 0 < u) (hv : 0 < v) :
    Reversible (mix u (rowNormalize kernelR) v (rowNormalize kernelS)) := by
  refine (all_mixtures_reversible_iff kernelR kernelS (by unfold IsSymm; decide +kernel)
    (by unfold IsSymm; decide +kernel) (by decide +kernel) (by decide +kernel)
    (rowSum kernelR) (rowSum kernelS) (by decide +kernel) (by decide +kernel)).2 ?_ u v hu hv
  unfold Compatible; decide +kernel

/-! ## A zero-curl kernel that is neither regular nor rank one -/

def kernelT : Mat 3 := ofRows [[1, 5, 4], [5, 7, 3], [4, 3, 23]]

theorem kernelT_facts :
    (∀ i j, 0 < kernelT i j) ∧ IsSymm kernelT ∧
    rowSum kernelT 0 = 10 ∧ rowSum kernelT 1 = 15 ∧ rowSum kernelT 2 = 30 ∧
    kernelT 0 0 * kernelT 1 1 ≠ kernelT 0 1 * kernelT 1 0 ∧
    ZeroCurl (rowNormalize kernelT) := by unfold IsSymm ZeroCurl; decide +kernel

end SimplexCurl
