import DeepCoarseGraining.Contraction

/-!
# Chi-squared defect, tight cuts, and reversibility
-/

namespace DeepCoarseGraining
open Mat

section
variable {N M : Nat} {p : Fin N → Rat} {c : Fin N → Fin M}

/-- Deviation of the block law of state `i` from the law of its block. -/
def dev (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat N M :=
  fun i b => (P ⬝ lift c) i b - quot p c P (c i) b

/-- Chi-squared lumpability defect. A block transition of probability zero contributes zero, which
is correct for chains, since the deviation vanishes there (`dev_zero_of_quot_zero`). -/
def chi2 (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Rat :=
  fsum N fun i => p i * fsum M fun b => dev p c P i b * dev p c P i b / quot p c P (c i) b

/-- Absolute value. -/
def absr (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Total deviation of state `i`. -/
def l1dev (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) (i : Fin N) : Rat :=
  fsum M fun b => absr (dev p c P i b)

theorem lift_mul_apply (Y : Mat M N) (i j : Fin N) : (lift c ⬝ Y) i j = Y (c i) j := by
  refine Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i) (fun a => Y a j))
  simp only [lift, aggU]
  by_cases h : c i = a
  · subst h; simp only [ite_true]; grind
  · have h' : ¬ a = c i := fun e => h e.symm
    simp only [h, h', ite_false]; grind

/-- The deviation is the forward defect. -/
theorem dev_eq_Lfwd (P : Mat N N) : dev p c P = Lfwd p c P := by
  have h : Lfwd p c P = P ⬝ lift c - lift c ⬝ quot p c P := by
    simp only [Lfwd, projPerp, projQ, quot, sub_mul, one_mul, Mat.mul_assoc]
  rw [h]; apply Mat.ext; intro i b
  simp only [dev, sub_apply]
  congr 1
  refine Eq.symm (Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i) (fun a => quot p c P a b)))
  simp only [lift, aggU]
  by_cases h : c i = a
  · subst h; simp only [ite_true]; grind
  · have h' : ¬ a = c i := fun e => h e.symm
    simp only [h, h', ite_false]; grind

theorem lifted_nonneg {P : Mat N N} (hP : Stoch P) (i : Fin N) (b : Fin M) :
    0 ≤ (P ⬝ lift c) i b :=
  fsum_nonneg fun j => Rat.mul_nonneg (hP.nonneg i j) (by simp only [lift, aggU]; split <;> decide)

theorem quot_apply (P : Mat N N) (a : Fin M) (b : Fin M) :
    quot p c P a b = fsum N fun i => avg p c a i * (P ⬝ lift c) i b := by
  rw [quot, Mat.mul_assoc]; rfl

theorem avg_nonneg (hp : Pos p) (hc : Onto c) (a : Fin M) (i : Fin N) : 0 ≤ avg p c a i := by
  have h1 := inv_nonneg (a := bar p c a) (by have := bar_pos hp hc a; grind)
  have h2 := hp i
  simp only [avg, aggU]
  refine Rat.mul_nonneg h1 ?_
  split <;> grind

theorem lift_ones (i : Fin N) : fsum M (lift c i) = 1 := by
  refine Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i) (fun _ => 1))
  simp only [lift, aggU]
  by_cases h : c i = a
  · subst h; rfl
  · have h' : ¬ a = c i := fun e => h e.symm
    simp only [h, h', ite_false]

/-- The quotient of a chain is a chain. -/
theorem quot_stoch (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P) :
    Stoch (quot p c P) := by
  constructor
  · intro a b; rw [quot_apply]
    exact fsum_nonneg fun i => Rat.mul_nonneg (avg_nonneg hp hc a i) (lifted_nonneg hP i b)
  · intro a
    have e1 : ∀ i, fsum M (fun b => (P ⬝ lift c) i b) = 1 := by
      intro i
      simp only [mul]; rw [fsum_comm, ← hP.row i]
      exact fsum_congr fun j => by
        rw [fsum_mul_left, show fsum M (fun b => lift c j b) = 1 from lift_ones j, Rat.mul_one]
    have e2 : fsum M (quot p c P a) = fsum N (avg p c a) := by
      rw [fsum_congr (quot_apply P a), fsum_comm]
      exact fsum_congr fun i => by rw [fsum_mul_left, e1, Rat.mul_one]
    have e3 : fsum N (avg p c a) = (bar p c a)⁻¹ * bar p c a := by
      rw [bar, ← fsum_mul_left]
      exact fsum_congr fun i => by
        by_cases h : c i = a <;> simp only [avg, aggU, bar, h, ite_true, ite_false] <;> grind
    rw [e2, e3]; have := bar_pos hp hc a; grind

/-- A forbidden block transition is forbidden from every state of the block. -/
theorem dev_zero_of_quot_zero (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P) (i : Fin N)
    (b : Fin M) (h : quot p c P (c i) b = 0) : dev p c P i b = 0 := by
  have h0 := h
  rw [quot_apply] at h
  have h1 := fsum_eq_zero
    (fun k => Rat.mul_nonneg (avg_nonneg hp hc (c i) k) (lifted_nonneg hP k b)) h i
  have h2 := Rat.inv_pos.mpr (bar_pos hp hc (c i))
  have h3 := Rat.mul_pos h2 (hp i)
  have h4 : avg p c (c i) i = (bar p c (c i))⁻¹ * p i := by
    simp only [avg, aggU, ite_true]; grind
  rw [h4] at h1
  simp only [dev, h0]
  rcases Rat.mul_eq_zero.mp h1 with h | h <;> grind

theorem absr_sq (x : Rat) : absr x * absr x = x * x := by simp only [absr]; split <;> grind

/-- **Rational chi-squared bound.** The squared total deviation, averaged over states, is at most
the chi-squared defect. -/
theorem l1_sq_le_chi2 (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P) :
    fsum N (fun i => p i * (l1dev p c P i * l1dev p c P i)) ≤ chi2 p c P := by
  have hq := quot_stoch hp hc hP
  refine fsum_le fun i => Rat.mul_le_mul_of_nonneg_left ?_ (by have := hp i; grind)
  have h := weighted_cs (w := quot p c P (c i)) (a := fun b => absr (dev p c P i b))
    (b := fun _ => 1) (hq.nonneg _) (fun b hb => by
      rw [dev_zero_of_quot_zero hp hc hP i b hb]; rfl)
  simp only [Rat.mul_one, absr_sq] at h
  rw [show fsum M (fun b => quot p c P (c i) b) = 1 from hq.row (c i), Rat.mul_one] at h
  exact h

/-- The average deviation, squared, is smaller still. -/
theorem l1_avg_sq_le (hp : Pos p) (h1 : fsum N p = 1) (P : Mat N N) :
    fsum N (fun i => p i * l1dev p c P i) * fsum N (fun i => p i * l1dev p c P i) ≤
      fsum N (fun i => p i * (l1dev p c P i * l1dev p c P i)) := by
  have h := weighted_cs (w := p) (a := p) (b := l1dev p c P) (fun i => by have := hp i; grind)
    (fun _ h => h)
  have e : fsum N (fun i => p i * p i / p i) = 1 := by
    rw [← h1]; exact fsum_congr fun i => by have := hp i; grind
  rw [e, Rat.one_mul] at h
  have e2 : fsum N (fun i => p i * l1dev p c P i * l1dev p c P i) =
      fsum N (fun i => p i * (l1dev p c P i * l1dev p c P i)) := fsum_congr fun i => by grind
  rwa [e2] at h

/-- The chi-squared defect vanishes exactly on forward lumpable chains. -/
theorem chi2_zero_iff (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P) :
    chi2 p c P = 0 ↔ Lfwd p c P = 0 := by
  have hq := quot_stoch hp hc hP
  rw [← dev_eq_Lfwd]
  have hn : ∀ i b, 0 ≤ dev p c P i b * dev p c P i b / quot p c P (c i) b := fun i b => by
    rw [Rat.div_def]; exact Rat.mul_nonneg (sq_nonneg _) (inv_nonneg (hq.nonneg _ _))
  constructor
  · intro h
    apply Mat.ext; intro i b
    have h1 := fsum_eq_zero (fun i => Rat.mul_nonneg (by have := hp i; grind)
      (fsum_nonneg (hn i))) h i
    have h2 : fsum M (fun b => dev p c P i b * dev p c P i b / quot p c P (c i) b) = 0 := by
      have := hp i
      rcases Rat.mul_eq_zero.mp h1 with h | h
      · grind
      · exact h
    have h3 := fsum_eq_zero (hn i) h2 b
    by_cases hz : quot p c P (c i) b = 0
    · exact dev_zero_of_quot_zero hp hc hP i b hz
    · have h4 : dev p c P i b * dev p c P i b = 0 := by grind
      rcases Rat.mul_eq_zero.mp h4 with h | h <;> exact h
  · intro h
    refine Eq.trans (fsum_congr fun i => ?_) (fsum_zero N)
    have : fsum M (fun b => dev p c P i b * dev p c P i b / quot p c P (c i) b) = 0 :=
      Eq.trans (fsum_congr fun b => by rw [h, zero_apply]; grind) (fsum_zero M)
    rw [this]; grind

/-! ## Reversibility passes through both contractions -/

/-- **Every** quotient of a reversible chain is reversible, lumpable or not. -/
theorem quot_reversible (hp : Pos p) (hc : Onto c) {P : Mat N N} (h : Reversible p P) :
    Reversible (bar p c) (quot p c P) := by
  rw [Reversible, adj_quot hp hc, h]

/-- The adjoint of a Schur complement is the Schur complement of the adjoint blocks. -/
theorem adj_schur {b k : Nat} {p : Fin b → Rat} {q : Fin k → Rat} (hq : Pos q)
    (BB : Mat b b) (BI : Mat b k) (IB : Mat k b) (G : Mat k k) :
    adj p p (schur BB BI IB G) = schur (adj p p BB) (adj q p IB) (adj p q BI) (adj q q G) := by
  rw [schur, adj_add, adj_mul hq, adj_mul hq, schur, Mat.mul_assoc]

/-- **Every** Schur complement of a reversible chain is reversible, for any set of kept states. -/
theorem schur_reversible {b k : Nat} {p : Fin b → Rat} {q : Fin k → Rat} (hp : Pos p) (hq : Pos q)
    {BB : Mat b b} {BI : Mat b k} {IB : Mat k b} {II G : Mat k k}
    (hBB : Reversible p BB) (hBI : adj p q BI = IB) (hII : Reversible q II)
    (hG : (one k - II) ⬝ G = one k) : Reversible p (schur BB BI IB G) := by
  have hIB : adj q p IB = BI := by rw [← hBI, adj_adj hp hq]
  have h1 : adj q q G ⬝ (one k - II) = one k := by
    have := congrArg (adj q q) hG
    rwa [adj_mul hq, adj_sub, adj_one hq, hII] at this
  have h2 : adj q q G = G := by
    have : adj q q G ⬝ ((one k - II) ⬝ G) = G := by rw [← Mat.mul_assoc, h1, one_mul]
    rwa [hG, mul_one] at this
  rw [Reversible, adj_schur hq, hBB, hIB, hBI, h2]

end

/-! ## The tight-cut family -/

/-- Weights `1/4, 1/4, 1/2`. -/
def cutWt : Fin 3 → Rat := vec 3 [1/4, 1/4, 1/2]
/-- Blocks `{0, 1}` and `{2}`. -/
def cutBlocks : Fin 3 → Fin 2 := fun i => if i.val < 2 then 0 else 1
/-- Three-state reversible family. -/
def cutChain (d e : Rat) : Mat 3 3 :=
  ofRows 3 3 [[1 - d - e, 0, d + e], [0, 1 - d + e, d - e], [(d + e) / 2, (d - e) / 2, 1 - d]]

theorem cutWt_pos : Pos cutWt := by
  intro i; revert i; decide +kernel

theorem cutBlocks_onto : Onto cutBlocks := by
  intro a; revert a; decide +kernel

theorem fin3 {q : Fin 3 → Prop} (h0 : q 0) (h1 : q 1) (h2 : q 2) : ∀ i, q i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

theorem cutChain_valid {d e : Rat} (h1 : 0 ≤ d - e) (h2 : 0 ≤ d + e) (h3 : 0 ≤ 1 - d - e)
    (h4 : 0 ≤ 1 - d + e) :
    Stoch (cutChain d e) ∧ Invariant cutWt (cutChain d e) ∧ Reversible cutWt (cutChain d e) := by
  refine ⟨⟨fin3 (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_), fin3 ?_ ?_ ?_⟩, fin3 ?_ ?_ ?_,
    (reversible_iff cutWt_pos _).mpr (fin3 (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_))⟩ <;>
    simp [cutChain, cutWt, ofRows, vec, fsum] <;> grind

theorem cutChain_quot (d e : Rat) :
    quot cutWt cutBlocks (cutChain d e) 0 0 = 1 - d ∧ quot cutWt cutBlocks (cutChain d e) 0 1 = d ∧
    quot cutWt cutBlocks (cutChain d e) 1 0 = d ∧
    quot cutWt cutBlocks (cutChain d e) 1 1 = 1 - d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [quot, mul, avg, lift, aggU, bar, cutChain, cutWt, cutBlocks, ofRows, vec, fsum] <;> grind

/-- **Exact defect of the family**, for every `0 < d < 1`. -/
theorem cut_chi2 {d e : Rat} (h0 : 0 < d) (h1 : d < 1) :
    chi2 cutWt cutBlocks (cutChain d e) = e * e / (2 * d * (1 - d)) := by
  obtain ⟨q00, q01, q10, q11⟩ := cutChain_quot d e
  have c0 : cutBlocks 0 = 0 := rfl
  have c1 : cutBlocks 1 = 0 := rfl
  have c2 : cutBlocks 2 = 1 := rfl
  have l0 : (cutChain d e ⬝ lift cutBlocks) 0 0 = 1 - d - e ∧
      (cutChain d e ⬝ lift cutBlocks) 0 1 = d + e ∧
      (cutChain d e ⬝ lift cutBlocks) 1 0 = 1 - d + e ∧
      (cutChain d e ⬝ lift cutBlocks) 1 1 = d - e ∧
      (cutChain d e ⬝ lift cutBlocks) 2 0 = d ∧ (cutChain d e ⬝ lift cutBlocks) 2 1 = 1 - d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [mul, lift, aggU, cutChain, cutBlocks, ofRows, fsum] <;> grind
  obtain ⟨a, b, c', d', e', f⟩ := l0
  have s3 : ∀ g : Fin 3 → Rat, fsum 3 g = g 0 + (g 1 + (g 2 + 0)) := fun _ => rfl
  have s2 : ∀ g : Fin 2 → Rat, fsum 2 g = g 0 + (g 1 + 0) := fun _ => rfl
  have w0 : cutWt 0 = 1/4 := rfl
  have w1 : cutWt 1 = 1/4 := rfl
  have w2 : cutWt 2 = 1/2 := rfl
  simp only [chi2, s3, s2, dev, c0, c1, c2, q00, q01, q10, q11, a, b, c', d', e', f, w0, w1, w2]
  have hd : d ≠ 0 := by grind
  have hd1 : 1 - d ≠ 0 := by grind
  grind

/-- The two-step trace of the family. -/
theorem cut_trace (d e : Rat) : tr (defect cutWt cutBlocks (cutChain d e) 2) = 2 * e * e := by
  rw [defect_two cutWt_pos cutBlocks_onto]
  simp [tr, Lbwd, Lfwd, projPerp, projQ, one, sub_apply, mul, avg, lift, aggU, bar, cutChain, cutWt,
    cutBlocks, ofRows, vec, fsum]
  grind

/-- Interior point `d = 1/2`: the defect is exactly quadratic. -/
theorem cut_interior (e : Rat) : chi2 cutWt cutBlocks (cutChain (1/2) e) = 2 * e * e := by
  rw [cut_chi2 (by decide +kernel) (by decide +kernel)]; grind

/-- Tight cut `d = e`: the defect is linear, between `e / 2` and `e`. -/
theorem cut_boundary {e : Rat} (h0 : 0 < e) (h1 : e ≤ 1/2) :
    chi2 cutWt cutBlocks (cutChain e e) = e / (2 * (1 - e)) ∧
    e / 2 ≤ chi2 cutWt cutBlocks (cutChain e e) ∧ chi2 cutWt cutBlocks (cutChain e e) ≤ e := by
  have hv : chi2 cutWt cutBlocks (cutChain e e) = e / (2 * (1 - e)) := by
    rw [cut_chi2 h0 (by grind)]
    have : e ≠ 0 := by grind
    have : 1 - e ≠ 0 := by grind
    grind
  have hy : 0 < 1 - e := by grind
  have k : e / (2 * (1 - e)) * (2 * (1 - e)) = e := by grind
  have hx : 0 ≤ e / (2 * (1 - e)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (inv_nonneg (by grind))
  refine ⟨hv, ?_, ?_⟩ <;> rw [hv]
  · have := Rat.mul_nonneg hx (show 0 ≤ e by grind); grind
  · have := Rat.mul_nonneg hx (show 0 ≤ 1 - 2 * e by grind); grind

/-- Ten times smaller `e`: factor 100 in the interior, factor 11 at the tight cut. -/
theorem cut_ratios :
    chi2 cutWt cutBlocks (cutChain (1/2) (1/10)) =
      100 * chi2 cutWt cutBlocks (cutChain (1/2) (1/100)) ∧
    chi2 cutWt cutBlocks (cutChain (1/10) (1/10)) =
      11 * chi2 cutWt cutBlocks (cutChain (1/100) (1/100)) := by
  rw [cut_interior, cut_interior, (cut_boundary (by decide +kernel) (by decide +kernel)).1,
    (cut_boundary (by decide +kernel) (by decide +kernel)).1]
  decide +kernel

/-! ## The directed triangle barrier -/

/-- On three states a reversible chain has directed triangle sum at most two. -/
theorem reversible_triangle {p : Fin 3 → Rat} (hp : Pos p) {P : Mat 3 3} (hP : Stoch P)
    (hr : Reversible p P) : P 0 1 + P 1 2 + P 2 0 ≤ 2 := by
  have hd := (reversible_iff hp P).mp hr
  have key : ∀ (x y z w t : Rat), 0 < w → 0 ≤ x → 0 ≤ y → x + y ≤ 1 → 0 ≤ t →
      z = x * (w * x + w * y + t) → z ≤ w * x + t := by
    intro x y z w t hw hx hy hs ht hz
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ w by grind) hx) (show 0 ≤ 1 - (x + y) by grind)
    have h2 := Rat.mul_nonneg ht (show 0 ≤ 1 - x by grind)
    grind
  have r0 : P 0 0 + (P 0 1 + (P 0 2 + 0)) = 1 := hP.row 0
  have r1 : P 1 0 + (P 1 1 + (P 1 2 + 0)) = 1 := hP.row 1
  have r2 : P 2 0 + (P 2 1 + (P 2 2 + 0)) = 1 := hP.row 2
  have n := hP.nonneg
  have d01 := hd 0 1; have d12 := hd 1 2; have d20 := hd 2 0
  have a0 := Rat.mul_nonneg (show 0 ≤ p 0 by have := hp 0; grind) (n 0 1)
  have b0 := Rat.mul_nonneg (show 0 ≤ p 1 by have := hp 1; grind) (n 1 2)
  have c0 := Rat.mul_nonneg (show 0 ≤ p 2 by have := hp 2; grind) (n 2 0)
  have n00 := n 0 0; have n11 := n 1 1; have n22 := n 2 2
  have k0 := key (P 0 1) (P 0 2) (P 0 1 * (p 0 * P 0 1 + p 1 * P 1 2 + p 2 * P 2 0)) (p 0)
    (p 1 * P 1 2) (hp 0) (n 0 1) (n 0 2) (by grind) b0 (by rw [d20]; grind)
  have k1 := key (P 1 2) (P 1 0) (P 1 2 * (p 0 * P 0 1 + p 1 * P 1 2 + p 2 * P 2 0)) (p 1)
    (p 2 * P 2 0) (hp 1) (n 1 2) (n 1 0) (by grind) c0 (by rw [d01]; grind)
  have k2 := key (P 2 0) (P 2 1) (P 2 0 * (p 0 * P 0 1 + p 1 * P 1 2 + p 2 * P 2 0)) (p 2)
    (p 0 * P 0 1) (hp 2) (n 2 0) (n 2 1) (by grind) a0 (by rw [d12]; grind)
  by_cases hT : p 0 * P 0 1 + p 1 * P 1 2 + p 2 * P 2 0 = 0
  · have z0 : p 0 * P 0 1 = 0 := by grind
    have z1 : p 1 * P 1 2 = 0 := by grind
    have z2 : p 2 * P 2 0 = 0 := by grind
    have := hp 0; have := hp 1; have := hp 2
    have e0 : P 0 1 = 0 := by rcases Rat.mul_eq_zero.mp z0 with h | h <;> grind
    have e1 : P 1 2 = 0 := by rcases Rat.mul_eq_zero.mp z1 with h | h <;> grind
    have e2 : P 2 0 = 0 := by rcases Rat.mul_eq_zero.mp z2 with h | h <;> grind
    grind
  · have hT : 0 < p 0 * P 0 1 + p 1 * P 1 2 + p 2 * P 2 0 := by grind
    by_cases h : P 0 1 + P 1 2 + P 2 0 ≤ 2
    · exact h
    · have := Rat.mul_pos hT (show 0 < P 0 1 + P 1 2 + P 2 0 - 2 by grind)
      grind

/-- Chain on three states that mostly turns one way. -/
def G3curl : Mat 3 3 := ofRows 3 3 [[0, 4/5, 1/5], [1/5, 0, 4/5], [4/5, 1/5, 0]]

theorem G3curl_sum : G3curl 0 1 + G3curl 1 2 + G3curl 2 0 = 12/5 ∧ (12/5 : Rat) > 2 := by
  decide +kernel

/-- **Curl barrier.** `G3curl` is not a mixture of two reversible chains, even with different
invariant weights. -/
theorem G3curl_not_mixture {p q : Fin 3 → Rat} (hp : Pos p) (hq : Pos q) {P Q : Mat 3 3}
    (hP : Stoch P) (hQ : Stoch Q) (rP : Reversible p P) (rQ : Reversible q Q) {t : Rat}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • P + (1 - t) • Q ≠ G3curl := by
  intro h
  have e01 := congrFun (congrFun h 0) 1
  have e12 := congrFun (congrFun h 1) 2
  have e20 := congrFun (congrFun h 2) 0
  have s := G3curl_sum
  simp only [add_apply, smul_apply] at e01 e12 e20
  have b1 := Rat.mul_nonneg h0 (show 0 ≤ 2 - (P 0 1 + P 1 2 + P 2 0) by
    have := reversible_triangle hp hP rP; grind)
  have b2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 2 - (Q 0 1 + Q 1 2 + Q 2 0) by
    have := reversible_triangle hq hQ rQ; grind)
  grind

end DeepCoarseGraining
