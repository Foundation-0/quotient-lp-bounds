import DeepCoarseGraining.TightCutAndBraid

/-!
# Exact rational witnesses on three and four states

Each chain comes with a proof that it is stochastic with the stated positive invariant weight.
-/

namespace DeepCoarseGraining
open Mat

/-- Partition map from a list of block labels. -/
def cls {N : Nat} (M : Nat) [NeZero M] (l : List Nat) : Fin N → Fin M :=
  fun i => Fin.ofNat M (l.getD i.val 0)

/-- Positive weights, stochastic rows, invariance, total weight one. -/
def IsChain {n : Nat} (p : Fin n → Rat) (P : Mat n n) : Prop :=
  (∀ i, 0 < p i) ∧ ((∀ i j, 0 ≤ P i j) ∧ ∀ i, fsum n (P i) = 1) ∧
    (∀ j, fsum n (fun i => p i * P i j) = p j) ∧ fsum n p = 1

theorem IsChain.stoch {n : Nat} {p : Fin n → Rat} {P : Mat n n} (h : IsChain p P) :
    Pos p ∧ Stoch P ∧ Invariant p P := ⟨h.1, ⟨h.2.1.1, h.2.1.2⟩, h.2.2.1⟩

/-- Weight of one step between `i` and `j`, in either order. -/
def cooc {n : Nat} (p : Fin n → Rat) (P : Mat n n) (i j : Fin n) : Rat :=
  p i * P i j + p j * P j i

instance {n : Nat} (p : Fin n → Rat) (P : Mat n n) : Decidable (IsChain p P) :=
  have h1 : Decidable (∀ i, 0 < p i) := Nat.decidableForallFin _
  have h2 : Decidable (∀ i, fsum n (P i) = 1) := Nat.decidableForallFin _
  have h3 : Decidable (∀ j, fsum n (fun i => p i * P i j) = p j) := Nat.decidableForallFin _
  have h4 : Decidable (∀ i j, (0 : Rat) ≤ P i j) :=
    @decAll2 n n _ fun i j => Rat.instDecidableLe 0 (P i j)
  @instDecidableAnd _ _ h1 (@instDecidableAnd _ _ (@instDecidableAnd _ _ h4 h2)
    (@instDecidableAnd _ _ h3 (instDecidableEqRat _ _)))

/-! ## A directed 4-cycle: only curl -/

/-- The cycle `0 → 2 → 1 → 3 → 0`. -/
def cycle4 : Mat 4 4 := ofRows 4 4 [[0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [1, 0, 0, 0]]
/-- Equal weights on four states. -/
def unif4 : Fin 4 → Rat := vec 4 [1/4, 1/4, 1/4, 1/4]
/-- Blocks `{0, 1}, {2}, {3}`. -/
def merge01 : Fin 4 → Fin 3 := cls 3 [0, 0, 1, 2]

theorem cycle4_witness : IsChain unif4 cycle4 ∧ hsq unif4 unif4 (leakA unif4 merge01 cycle4) = 0 ∧
    hsq unif4 unif4 (leakB unif4 merge01 cycle4) = 1 ∧
    tr (defect unif4 merge01 cycle4 2) = -1 ∧ chi2 unif4 merge01 cycle4 = 1/2 := by
  decide +kernel

/-! ## Forward lumpable, but neither part is -/

/-- Three-state chain, lumpable forward only. -/
def fwdChain : Mat 3 3 := ofRows 3 3 [[0, 1/2, 1/2], [1/2, 0, 1/2], [3/4, 1/4, 0]]
/-- Its invariant weight. -/
def fwdWt : Fin 3 → Rat := vec 3 [7/18, 5/18, 1/3]
/-- Blocks `{0, 1}, {2}`. -/
def fwdBlocks : Fin 3 → Fin 2 := cls 2 [0, 0, 1]

theorem fwd_witness : IsChain fwdWt fwdChain ∧
    leakB fwdWt fwdBlocks fwdChain = -leakA fwdWt fwdBlocks fwdChain ∧
    leakA fwdWt fwdBlocks fwdChain ≠ 0 ∧
    hsq fwdWt fwdWt (leakA fwdWt fwdBlocks fwdChain) = 3/140 ∧
    hsq fwdWt fwdWt (leakB fwdWt fwdBlocks fwdChain) = 3/140 ∧
    Lfwd fwdWt fwdBlocks fwdChain = 0 ∧
    hsq (bar fwdWt fwdBlocks) fwdWt (Lbwd fwdWt fwdBlocks fwdChain) = 3/35 ∧
    defect fwdWt fwdBlocks fwdChain 2 = 0 ∧
    defect fwdWt fwdBlocks (revPart fwdWt fwdChain) 2 ≠ 0 ∧
    tr (defect fwdWt fwdBlocks (revPart fwdWt fwdChain) 2) = 3/140 := by
  decide +kernel

theorem fwd_onto : Onto fwdBlocks := by
  intro a; revert a; decide +kernel

/-- Scaling the curl of this chain by `g` gives defect trace `(1 - g^2) 3/140`, so the defect
vanishes only at `g = 1` and `g = -1`. -/
theorem fwd_scaling (g : Rat) :
    tr (defect fwdWt fwdBlocks (curlScale fwdWt fwdChain g) 2) = (1 - g * g) * (3/140) := by
  rw [trace_curlScale fwd_witness.1.1 fwd_onto, fwd_witness.2.2.2.1, fwd_witness.2.2.2.2.1]; grind

/-- All multi-step defects of this chain vanish. -/
theorem fwd_all_times (t : Nat) (ht : 2 ≤ t) : defect fwdWt fwdBlocks fwdChain t = 0 :=
  defect_zero_of_lumpable fwd_witness.1.1 fwd_onto _ (Or.inl fwd_witness.2.2.2.2.2.1) t ht

/-! ## No two-step defect, but a three-step defect -/

/-- Doubly stochastic chain whose defect first appears at three steps. -/
def lateChain : Mat 4 4 :=
  ofRows 4 4 [[0, 1/2, 0, 1/2], [1/3, 0, 1/6, 1/2], [0, 1/2, 1/2, 0], [2/3, 0, 1/3, 0]]
/-- Blocks `{0, 1, 2}, {3}`. -/
def lateBlocks : Fin 4 → Fin 2 := cls 2 [0, 0, 0, 1]

theorem late_witness : IsChain unif4 lateChain ∧
    hsq unif4 (bar unif4 lateBlocks) (Lfwd unif4 lateBlocks lateChain) = 2/9 ∧
    hsq (bar unif4 lateBlocks) unif4 (Lbwd unif4 lateBlocks lateChain) = 8/27 ∧
    hsq unif4 unif4 (leakA unif4 lateBlocks lateChain) = 7/54 ∧
    hsq unif4 unif4 (leakB unif4 lateBlocks lateChain) = 7/54 ∧
    defect unif4 lateBlocks lateChain 2 = 0 ∧ defect unif4 lateBlocks lateChain 3 ≠ 0 := by
  decide +kernel

/-! ## The reversible part alone suggests a wrong merge -/

/-- Four-state chain whose reversible part does not distinguish states 0 and 1. -/
def blindChain : Mat 4 4 :=
  ofRows 4 4 [[0, 0, 1, 0], [0, 0, 1/3, 2/3], [1/6, 1/2, 1/3, 0], [1, 0, 0, 0]]
/-- Its invariant weight. -/
def blindWt : Fin 4 → Rat := vec 4 [3/14, 3/14, 3/7, 1/7]

instance {n : Nat} (p : Fin n → Rat) (P : Mat n n) (i j : Fin n) : Decidable (SameLaw p P i j) :=
  decidable_of_iff ((∀ k, P i k = P j k) ∧ ∀ k, adj p p P i k = adj p p P j k)
    ⟨fun h => ⟨funext h.1, funext h.2⟩, fun h => ⟨congrFun h.1, congrFun h.2⟩⟩

theorem blind_witness : IsChain blindWt blindChain ∧
    (∀ i j, merge01 i = merge01 j ↔ SameLaw blindWt (revPart blindWt blindChain) i j) ∧
    (∀ i j, SameLaw blindWt blindChain i j ↔ i = j) ∧
    leakA blindWt merge01 blindChain = 0 ∧
    hsq blindWt blindWt (leakB blindWt merge01 blindChain) = 4/9 ∧
    tr (defect blindWt merge01 blindChain 2) = -4/9 ∧
    chi2 blindWt merge01 blindChain = 3/14 := by
  decide +kernel

/-! ## The most frequent pair is the wrong pair to merge -/

/-- Four-state chain where states 0 and 1 are interchangeable. -/
def freqChain : Mat 4 4 :=
  ofRows 4 4 [[0, 0, 1, 0], [0, 0, 1, 0], [1/8, 1/8, 0, 3/4], [1/2, 1/2, 0, 0]]
/-- Its invariant weight. -/
def freqWt : Fin 4 → Rat := vec 4 [2/11, 2/11, 4/11, 3/11]
/-- Blocks `{0}, {1}, {2, 3}`. -/
def merge23 : Fin 4 → Fin 3 := cls 3 [0, 1, 2, 2]

/-- The pair `{2, 3}` is the unique most frequent neighbouring pair. Merging it is lossy. -/
theorem freq_greedy : IsChain freqWt freqChain ∧ cooc freqWt freqChain 2 3 = 3/11 ∧
    (∀ i j : Fin 4, i < j → ¬ (i = 2 ∧ j = 3) → cooc freqWt freqChain i j < 3/11) ∧
    chi2 freqWt merge23 freqChain = 63/176 ∧
    tr (defect freqWt merge23 freqChain 2) = -99/196 ∧
    hsq freqWt freqWt (leakA freqWt merge23 freqChain) = 33/3136 ∧
    hsq freqWt freqWt (leakB freqWt merge23 freqChain) = 33/64 := by
  decide +kernel

/-- The pair `{0, 1}` never occurs as neighbours. Merging it is exact. -/
theorem freq_exact : cooc freqWt freqChain 0 1 = 0 ∧
    (∀ i j, merge01 i = merge01 j ↔ SameLaw freqWt freqChain i j) ∧
    leakA freqWt merge01 freqChain = 0 ∧ leakB freqWt merge01 freqChain = 0 ∧
    chi2 freqWt merge01 freqChain = 0 := by
  decide +kernel

theorem merge01_onto : Onto merge01 := by
  intro a; revert a; decide +kernel

/-- So every multi-step defect of the exact merge vanishes. -/
theorem freq_exact_all_times (t : Nat) (ht : 2 ≤ t) : defect freqWt merge01 freqChain t = 0 :=
  defect_zero_of_lumpable freq_greedy.1.1 merge01_onto _
    (Or.inl ((leaks_zero_iff_defects freq_greedy.1.1 merge01_onto _).mp
      ⟨freq_exact.2.2.1, freq_exact.2.2.2.1⟩).1) t ht

end DeepCoarseGraining
