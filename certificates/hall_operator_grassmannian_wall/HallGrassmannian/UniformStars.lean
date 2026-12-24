import HallGrassmannian.SignedAcceleration

/-!
# Uniform stars of every size, and a star with an irrational optimum

With equal weights and `d ≥ 3` leaves the signed optimum is `d / (d + 2)` and the nonnegative
optimum is `(d - 1) / d`. For even `d` the largest odds ratio equals the signed optimum. For odd `d`
it is strictly smaller. The last part treats row masses `(3,3,3)/9` and column masses `(1,4,4)/9`,
where the signed optimum is `(6 √3 - 2) / 13` and the nonnegative optimum is `5 / (4 √3)`.
-/

namespace HallGrassmannian

section
variable {d : Nat}

/-- Equal weights. -/
def ones (n : Nat) : Vec n := fun _ => 1

theorem starVec_one : starVec 1 1 d = ones (d + 1) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem starN_one : starN 1 1 d = d + 1 := by unfold starN; grind

/-- Number of members of a set, as a rational. -/
def size {n : Nat} (S : Sel n) : Rat := ∑ i, if S i then 1 else 0

theorem share_ones {n : Nat} (N : Rat) (S : Sel n) : share N (ones n) S = size S / N := by
  unfold share size nsq dot
  congr 1
  exact fsum_congr fun i => by simp only [res_apply, ones]; split <;> grind

theorem size_nat {n : Nat} (S : Sel n) : ∃ j : Nat, size S = j ∧ j ≤ n := by
  unfold size
  induction n with
  | zero => exact ⟨0, by simp [List.finRange_zero], Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨j, h1, h2⟩ := ih fun i => S i.succ
    rw [fsum_succ, h1]
    by_cases h : S 0 = true
    · exact ⟨j + 1, by simp only [h, ite_true]; grind, by omega⟩
    · exact ⟨j, by simp only [h]; simp [Rat.zero_add], by omega⟩

theorem size_lt {n : Nat} (S : Sel n) (h : ∃ i, S i = false) : size S < n := by
  obtain ⟨i, hi⟩ := h
  have : size S < ∑ _i : Fin n, (1 : Rat) := by
    refine fsum_lt (fun i => by split <;> decide) ⟨i, by rw [hi]; decide⟩
  rwa [fsum_const, Rat.mul_one] at this

theorem size_pos {n : Nat} (S : Sel n) (h : ∃ i, S i = true) : 0 < size S := by
  obtain ⟨i, hi⟩ := h
  have : ∑ _i : Fin n, (0 : Rat) < size S := by
    refine fsum_lt (fun i => by split <;> decide) ⟨i, by rw [hi]; decide⟩
  rwa [sum_zero] at this

/-- The first `k` leaves. -/
def firstLeaves (d k : Nat) : Sel (d + 1) := fun i => decide (i ≠ 0) && decide (i.val ≤ k)

theorem size_below {n : Nat} : ∀ (k : Nat), k ≤ n →
    ∑ i : Fin n, (if decide (i.val < k) = true then 1 else 0 : Rat) = k := by
  induction n with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simp [List.finRange_zero]
  | succ n ih =>
    intro k hk
    rw [fsum_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases h : k ≤ n
    · rw [ih k h]
      have : ¬ n < k := by omega
      simp [this]; grind
    · have : k = n + 1 := by omega
      subst this
      have e : ∑ i : Fin n, (if decide (i.val < n + 1) = true then 1 else 0 : Rat) =
          ∑ i : Fin n, (if decide (i.val < n) = true then 1 else 0 : Rat) :=
        fsum_congr fun i => by
          have h1 := i.isLt
          have h2 : i.val < n + 1 := by omega
          simp [h1, h2]
      rw [e, ih n (Nat.le_refl n)]; simp

theorem size_firstLeaves {k : Nat} (hk : k ≤ d) : size (firstLeaves d k) = k := by
  unfold size
  rw [fsum_succ, ← size_below (n := d) k hk]
  have : (if firstLeaves d k 0 = true then 1 else 0 : Rat) = 0 := by simp [firstLeaves]
  rw [this, Rat.zero_add]
  refine fsum_congr fun i => ?_
  have : firstLeaves d k i.succ = decide (i.val < k) := by
    simp [firstLeaves, Fin.succ_ne_zero, Nat.succ_le_iff]
  rw [this]

/-- A set of `j` leaves sees those leaves and the hub, a set with the hub sees everything. -/
theorem star_odds {S : Sel (d + 1)} (h1 : ∃ i, S i = true) (h2 : ∃ i, S i = false) :
    (S 0 = true ∧ oddsSq (share (d + 1) (ones _) S) (share (d + 1) (ones _) (nbhd (starMask d) S)) = 0)
    ∨ (S 0 = false ∧
      oddsSq (share (d + 1) (ones _) S) (share (d + 1) (ones _) (nbhd (starMask d) S)) =
        size S * (d - size S) / (size S * (d - size S) + (d + 1)) ∧
      0 ≤ size S * (d - size S)) := by
  have hd : (0 : Rat) ≤ d := by exact_mod_cast Nat.zero_le d
  have hN : (0 : Rat) < d + 1 := by grind
  have hs := size_lt S h2
  have hs' : size S < d + 1 := by rw [Rat.natCast_add] at hs; exact hs
  have hp := size_pos S h1
  rw [share_ones, share_ones]
  by_cases h0 : S 0 = true
  · refine .inl ⟨h0, ?_⟩
    have : size (nbhd (starMask d) S) = d + 1 := by
      have e : ∀ j, nbhd (starMask d) S j = true := fun j =>
        nbhd_iff.2 ⟨0, h0, by simp [starMask]⟩
      unfold size
      rw [fsum_congr (g := fun _ => 1) fun j => by simp [e j], fsum_const, Rat.natCast_add]; grind
    rw [this]; unfold oddsSq
    have : (d + 1 : Rat) / (d + 1) = 1 := by grind
    rw [this]; grind
  · have h0' : S 0 = false := by simpa using h0
    refine .inr ⟨h0', ?_⟩
    have hn : size (nbhd (starMask d) S) = size S + 1 := by
      unfold size
      rw [fsum_succ, fsum_succ (fun i => if S i = true then 1 else 0)]
      have e0 : nbhd (starMask d) S 0 = true := by
        obtain ⟨i, hi⟩ := h1
        exact nbhd_iff.2 ⟨i, hi, by simp [starMask]⟩
      have e1 : ∀ j : Fin d, nbhd (starMask d) S j.succ = S j.succ := fun j => by
        rw [Bool.eq_iff_iff, nbhd_iff]
        constructor
        · rintro ⟨i, hi, ho⟩
          by_cases hi0 : i = 0
          · subst hi0; exact absurd hi h0
          · have : i = j.succ := by simpa [starMask, hi0, Fin.succ_ne_zero] using ho
            exact this ▸ hi
        · intro h; exact ⟨j.succ, h, by simp [starMask]⟩
      rw [fsum_congr fun j => by rw [e1 j]]
      simp only [e0, h0, ite_true]; simp; grind
    rw [hn]
    obtain ⟨j, hj, -⟩ := size_nat S
    have hjd : size S ≤ d := by
      rw [hj] at hs' ⊢
      have : j < d + 1 := by
        have h : ((j : Nat) : Rat) < ((d + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; exact hs'
        exact_mod_cast h
      exact_mod_cast Nat.lt_succ_iff.1 this
    generalize size S = c at *
    have hP := Rat.mul_nonneg (Rat.le_of_lt hp) (b := d - c) (by grind)
    refine ⟨?_, hP⟩
    unfold oddsSq
    have hNN := Rat.mul_pos hN hN
    have e1 : c / (d + 1) * (1 - (c + 1) / (d + 1)) = c * (d - c) / ((d + 1) * (d + 1)) := by grind
    have e2 : (1 - c / (d + 1)) * ((c + 1) / (d + 1)) =
        (c * (d - c) + (d + 1)) / ((d + 1) * (d + 1)) := by grind
    rw [e1, e2]
    have e3 : c * (d - c) + (d + 1) ≠ 0 := by grind
    exact div_eq_div' (Rat.ne_of_gt (div_pos' (by grind) hNN)) e3 (by grind)

/-- **Uniform stars, every `d ≥ 3`.** The signed optimum is `d / (d + 2)`, the nonnegative optimum
is `(d - 1) / d`, and the first is strictly smaller. -/
theorem uniform_star_optima (hd : 3 ≤ d) :
    SignedOpt (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1)
      ((d / (d + 2) : Rat) * (d / (d + 2))) ∧
    NonnegOpt (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1)
      (((d - 1) / d : Rat) * ((d - 1) / d)) ∧
    (d / (d + 2) : Rat) < (d - 1) / d := by
  have hd' : (3 : Rat) ≤ d := by exact_mod_cast hd
  have e1 : starSigned 1 1 d = d / (d + 2) := by unfold starSigned; grind
  have e2 : starNonneg 1 1 d = (d - 1) / d := by unfold starNonneg; grind
  have h1 := star_signed_opt (x := 1) (y := 1) (d := d) (by decide) (by decide) (by omega)
  have h2 := star_nonneg_opt (x := 1) (y := 1) (d := d) (by decide) (by decide) (by omega) (by grind)
  have h3 := (starSigned_lt_nonneg (x := 1) (y := 1) (d := d) (by decide) (by decide) (by omega)).2
    (by grind)
  rw [starVec_one, starN_one, e1] at h1
  rw [starVec_one, starN_one, e2] at h2
  rw [e1, e2] at h3
  exact ⟨h1, h2, h3⟩

theorem ratio_le {P e a b : Rat} (hP : 0 ≤ P) (he : 0 < e) (hb : 0 < b)
    (h : P * b ≤ a * (P + e)) : P / (P + e) ≤ a / b := by
  rw [div_le_iff' (by grind)]
  have : a / b * (P + e) = a * (P + e) / b := by grind
  rw [this, le_div_iff' hb]; exact h

/-- **Even `d` saturates the odds-ratio wall.** -/
theorem uniform_star_even {k : Nat} (hk : 1 ≤ k) (hd : d = 2 * k) :
    MaxOdds (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1)
      ((d / (d + 2) : Rat) * (d / (d + 2))) := by
  have hk' : (1 : Rat) ≤ k := by exact_mod_cast hk
  have hdk : (d : Rat) = 2 * k := by subst hd; rw [Rat.natCast_mul]; rfl
  have e : (d / (d + 2) : Rat) * (d / (d + 2)) = d * d / ((d + 2) * (d + 2)) := by grind
  have hden : (0 : Rat) < (d + 2) * (d + 2) := Rat.mul_pos (by grind) (by grind)
  rw [e]
  constructor
  · have hs := size_firstLeaves (d := d) (k := k) (by omega)
    have h1 : ∃ i, firstLeaves d k i = true := ⟨⟨1, by omega⟩, by
      simp [firstLeaves, Fin.ext_iff]; omega⟩
    have h2 : ∃ i, firstLeaves d k i = false := ⟨0, by simp [firstLeaves]⟩
    refine ⟨_, h1, h2, ?_⟩
    rcases star_odds h1 h2 with ⟨h, _⟩ | ⟨_, h, h0⟩
    · simp [firstLeaves] at h
    · rw [h, hs]
      rw [hs] at h0
      exact div_eq_div' (by grind) (Rat.ne_of_gt hden) (by rw [hdk]; grind)
  · intro S h1 h2
    rcases star_odds h1 h2 with ⟨_, h⟩ | ⟨_, h, h0⟩
    · rw [h]; exact div_nonneg' (sq_nonneg' _) (Rat.le_of_lt hden)
    · rw [h]
      refine ratio_le h0 (by grind) hden ?_
      have h3 : 4 * (size S * (d - size S)) ≤ d * d := by
        have := sq_nonneg' (d - 2 * size S); grind
      have h4 := Rat.mul_nonneg (a := (d + 1 : Rat)) (by grind)
        (b := d * d - 4 * (size S * (d - size S))) (by grind)
      grind

/-- **Odd `d` leaves a gap.** The largest squared odds ratio is `(d - 1) / (d + 3)`, strictly below
the squared signed optimum. -/
theorem uniform_star_odd {k : Nat} (hk : 1 ≤ k) (hd : d = 2 * k + 1) :
    MaxOdds (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1) ((d - 1) / (d + 3)) ∧
      ((d - 1) / (d + 3) : Rat) < d / (d + 2) * (d / (d + 2)) := by
  have hk' : (1 : Rat) ≤ k := by exact_mod_cast hk
  have hdk : (d : Rat) = 2 * k + 1 := by subst hd; rw [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hden : (0 : Rat) < d + 3 := by grind
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hs := size_firstLeaves (d := d) (k := k) (by omega)
    have h1 : ∃ i, firstLeaves d k i = true := ⟨⟨1, by omega⟩, by
      simp [firstLeaves, Fin.ext_iff]; omega⟩
    have h2 : ∃ i, firstLeaves d k i = false := ⟨0, by simp [firstLeaves]⟩
    refine ⟨_, h1, h2, ?_⟩
    rcases star_odds h1 h2 with ⟨h, _⟩ | ⟨_, h, h0⟩
    · simp [firstLeaves] at h
    · rw [h, hs]
      rw [hs] at h0
      exact div_eq_div' (by grind) (Rat.ne_of_gt hden) (by rw [hdk]; grind)
  · intro S h1 h2
    rcases star_odds h1 h2 with ⟨_, h⟩ | ⟨_, h, h0⟩
    · rw [h]; exact div_nonneg' (by grind) (Rat.le_of_lt hden)
    · rw [h]
      refine ratio_le h0 (by grind) hden ?_
      obtain ⟨j, hj, -⟩ := size_nat S
      have h3 : 0 ≤ (k - size S) * (k + 1 - size S) := by
        rw [hj]
        by_cases hjk : j ≤ k
        · have : (j : Rat) ≤ k := by exact_mod_cast hjk
          exact Rat.mul_nonneg (by grind) (by grind)
        · have : ((k + 1 : Nat) : Rat) ≤ j := by exact_mod_cast (by omega : k + 1 ≤ j)
          rw [Rat.natCast_add] at this
          have := Rat.mul_nonneg (a := j - k) (b := j - (k + 1)) (by grind) (by grind)
          grind
      have h4 : 4 * (size S * (d - size S)) ≤ (d - 1) * (d + 1) := by rw [hdk]; grind
      grind
  · have e : (d / (d + 2) : Rat) * (d / (d + 2)) = d * d / ((d + 2) * (d + 2)) := by grind
    have h2 : (0 : Rat) < (d + 2) * (d + 2) := Rat.mul_pos (by grind) (by grind)
    rw [e, div_lt_iff' hden]
    have : (d : Rat) * d / ((d + 2) * (d + 2)) * (d + 3) = d * d * (d + 3) / ((d + 2) * (d + 2)) := by
      grind
    rw [this, lt_div_iff' h2]; grind

/-- For odd `d` the odds ratio, the signed optimum and the nonnegative optimum are all different. -/
theorem uniform_star_triple {k : Nat} (hk : 1 ≤ k) (hd : d = 2 * k + 1) :
    ((d - 1) / (d + 3) : Rat) < d / (d + 2) * (d / (d + 2)) ∧
      (d / (d + 2) : Rat) * (d / (d + 2)) < (d - 1) / d * ((d - 1) / d) := by
  refine ⟨(uniform_star_odd hk hd).2, ?_⟩
  have hd3 : 3 ≤ d := by omega
  have hd' : (3 : Rat) ≤ d := by exact_mod_cast hd3
  have h := (uniform_star_optima hd3).2.2
  have h0 : (0 : Rat) < d / (d + 2) := div_pos' (by grind) (by grind)
  have := Rat.mul_pos (a := (d - 1) / d - d / (d + 2)) (b := (d - 1) / d + d / (d + 2))
    (by grind) (by grind)
  grind

end

/-! ### Row masses `(3,3,3)/9`, column masses `(1,4,4)/9` -/

/-- Row and column weights before normalization. The unit vectors are `(1,1,1)/√3` and
`(1,2,2)/3`. -/
def skewV : Vec 3 := vec [1, 2, 2]

/-- `Y' = Y / √3` is a supported solution of both tangent equations, written without radicals. -/
structure SkewCert (Y' : Mat 3 3) : Prop where
  supp : Supported (starMask 2) Y'
  row : mv Y' skewV = ones 3
  col : mv (tr Y') (ones 3) = (1 / 3 : Rat) * skewV

/-- The squared residual norm of `Y = √3 Y'` is at most `s`. The residual of `Y` is `√3` times
`Y' - (1,1,1)ᵀ (1,2,2) / 9`. -/
def SkewBound (Y' : Mat 3 3) (s : Rat) : Prop :=
  0 ≤ s ∧ ∀ z, 3 * nsq (mv (Y' - (1 / 9 : Rat) * outer (ones 3) skewV) z) ≤ s * nsq z

/-- The family of certificates with hub flow `t`. -/
def skewCert (t : Rat) : Mat 3 3 :=
  mat [[3 * t, (1 - 3 * t) / 4, (1 - 3 * t) / 4], [(1 - 9 * t) / 6, (5 + 9 * t) / 12, 0],
    [(1 - 9 * t) / 6, 0, (5 + 9 * t) / 12]]

theorem skewCert_entries (t : Rat) :
    skewCert t 0 0 = 3 * t ∧ skewCert t 0 1 = (1 - 3 * t) / 4 ∧ skewCert t 0 2 = (1 - 3 * t) / 4 ∧
    skewCert t 1 0 = (1 - 9 * t) / 6 ∧ skewCert t 1 1 = (5 + 9 * t) / 12 ∧ skewCert t 1 2 = 0 ∧
    skewCert t 2 0 = (1 - 9 * t) / 6 ∧ skewCert t 2 1 = 0 ∧ skewCert t 2 2 = (5 + 9 * t) / 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem skewV_entries : skewV 0 = 1 ∧ skewV 1 = 2 ∧ skewV 2 = 2 := ⟨rfl, rfl, rfl⟩

theorem skewCert_isCert (t : Rat) : SkewCert (skewCert t) := by
  refine ⟨fun i j h => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · have key : ∀ i j : Fin 3, starMask 2 i j = false → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
    rcases key i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp only [mv, dot, fsum_three, ones]
    match i with
    | 0 | 1 | 2 => simp only [skewCert_entries, skewV_entries]; grind
  · simp only [mv, dot, fsum_three, tr, ones, smul_apply]
    match i with
    | 0 | 1 | 2 => simp only [skewCert_entries, skewV_entries]; grind

/-- The family has two modes with squared norms `(5 + 9 t)² / 48` and `(1 - 27 t)² / 16`. -/
theorem skewCert_bound {t s : Rat} (h1 : (5 + 9 * t) * (5 + 9 * t) / 48 ≤ s)
    (h2 : (1 - 27 * t) * (1 - 27 * t) / 16 ≤ s) : SkewBound (skewCert t) s := by
  refine ⟨Rat.le_trans (div_nonneg' (sq_nonneg' _) (by decide)) h1, fun z => ?_⟩
  have e : 3 * nsq (mv (skewCert t - (1 / 9 : Rat) * outer (ones 3) skewV) z) =
      (5 + 9 * t) * (5 + 9 * t) / 48 * ((z 1 - z 2) * (z 1 - z 2) / 2) +
        (1 - 27 * t) * (1 - 27 * t) / 16 *
          ((4 * z 0 - z 1 - z 2) * (4 * z 0 - z 1 - z 2) / 18) := by
    simp only [nsq, dot, mv, fsum_three, msub_apply, sub_apply, msmul_apply, smul_apply, outer,
      ones, skewCert_entries, skewV_entries]
    grind
  have en : nsq z = (z 1 - z 2) * (z 1 - z 2) / 2 +
      (4 * z 0 - z 1 - z 2) * (4 * z 0 - z 1 - z 2) / 18 +
        (z 0 + 2 * z 1 + 2 * z 2) * (z 0 + 2 * z 1 + 2 * z 2) / 9 := by
    simp only [nsq, dot, fsum_three]; grind
  have hs : 0 ≤ s := Rat.le_trans (div_nonneg' (sq_nonneg' _) (by decide)) h1
  have p1 := Rat.mul_nonneg (a := s - (5 + 9 * t) * (5 + 9 * t) / 48) (by grind)
    (div_nonneg' (sq_nonneg' (z 1 - z 2)) (b := 2) (by decide))
  have p2 := Rat.mul_nonneg (a := s - (1 - 27 * t) * (1 - 27 * t) / 16) (by grind)
    (div_nonneg' (sq_nonneg' (4 * z 0 - z 1 - z 2)) (b := 18) (by decide))
  have p3 := Rat.mul_nonneg hs
    (div_nonneg' (sq_nonneg' (z 0 + 2 * z 1 + 2 * z 2)) (b := 9) (by decide))
  rw [e, en]; grind

/-- Both tests for an arbitrary certificate, in terms of its hub flow `t = Y' 0 0 / 3`. -/
theorem skew_tests {Y' : Mat 3 3} (hY : SkewCert Y') {s : Rat} (hs : SkewBound Y' s) :
    (5 + 3 * Y' 0 0) * (5 + 3 * Y' 0 0) / 48 ≤ s ∧
      (1 - 9 * Y' 0 0) * (1 - 9 * Y' 0 0) / 16 ≤ s := by
  have hb : BoundSq (Y' - (1 / 9 : Rat) * outer (ones 3) skewV) (s / 3) :=
    ⟨div_nonneg' hs.1 (by decide), fun z => by have := hs.2 z; grind⟩
  have r0 := congrFun hY.row 0
  have r1 := congrFun hY.row 1
  have r2 := congrFun hY.row 2
  have c0 := congrFun hY.col 0
  have c1 := congrFun hY.col 1
  have c2 := congrFun hY.col 2
  have z1 := hY.supp 1 2 (by decide)
  have z2 := hY.supp 2 1 (by decide)
  simp only [mv, dot, fsum_three, ones, tr, smul_apply, skewV_entries, z1, z2] at r0 r1 r2 c0 c1 c2
  have h1 := hb.bilin (vec [0, 1, -1]) (vec [0, 1, -1])
  have h2 := hb.bilin (vec [2, -1, -1]) (vec [4, -1, -1])
  have a0 : (vec [0, 1, -1] : Vec 3) 0 = 0 := rfl
  have a1 : (vec [0, 1, -1] : Vec 3) 1 = 1 := rfl
  have a2 : (vec [0, 1, -1] : Vec 3) 2 = -1 := rfl
  have b0 : (vec [2, -1, -1] : Vec 3) 0 = 2 := rfl
  have b1 : (vec [2, -1, -1] : Vec 3) 1 = -1 := rfl
  have b2 : (vec [2, -1, -1] : Vec 3) 2 = -1 := rfl
  have d0 : (vec [4, -1, -1] : Vec 3) 0 = 4 := rfl
  have d1 : (vec [4, -1, -1] : Vec 3) 1 = -1 := rfl
  have d2 : (vec [4, -1, -1] : Vec 3) 2 = -1 := rfl
  simp only [nsq, mv, dot, fsum_three, msub_apply, sub_apply, msmul_apply, smul_apply, outer, ones,
    skewV_entries, z1, z2, a0, a1, a2, b0, b1, b2, d0, d1, d2] at h1 h2
  constructor
  · have e : Y' 1 1 + Y' 2 2 = (5 + 3 * Y' 0 0) / 6 := by grind
    have : 0 * ((Y' 0 0 - 1 / 9 * (1 * 1)) * 0 + (Y' 0 1 - 1 / 9 * (1 * 2)) * 1 +
        (Y' 0 2 - 1 / 9 * (1 * 2)) * -1) + 1 * ((Y' 1 0 - 1 / 9 * (1 * 1)) * 0 +
        (Y' 1 1 - 1 / 9 * (1 * 2)) * 1 + (0 - 1 / 9 * (1 * 2)) * -1) +
        -1 * ((Y' 2 0 - 1 / 9 * (1 * 1)) * 0 + (0 - 1 / 9 * (1 * 2)) * 1 +
        (Y' 2 2 - 1 / 9 * (1 * 2)) * -1) = (5 + 3 * Y' 0 0) / 6 := by rw [← e]; grind
    rw [this] at h1; grind
  · have : 2 * ((Y' 0 0 - 1 / 9 * (1 * 1)) * 4 + (Y' 0 1 - 1 / 9 * (1 * 2)) * -1 +
        (Y' 0 2 - 1 / 9 * (1 * 2)) * -1) + -1 * ((Y' 1 0 - 1 / 9 * (1 * 1)) * 4 +
        (Y' 1 1 - 1 / 9 * (1 * 2)) * -1 + (0 - 1 / 9 * (1 * 2)) * -1) +
        -1 * ((Y' 2 0 - 1 / 9 * (1 * 1)) * 4 + (0 - 1 / 9 * (1 * 2)) * -1 +
        (Y' 2 2 - 1 / 9 * (1 * 2)) * -1) = -(3 * (1 - 9 * Y' 0 0)) / 2 := by grind
    rw [this] at h2; grind

/-- **Signed optimum, exactly.** A rational `τ ≥ 0` is an achievable residual norm if and only if
`13 τ² + 4 τ ≥ 8`. The positive root of `13 τ² + 4 τ = 8` is `(6 √3 - 2) / 13`. -/
theorem skew_signed_iff {τ : Rat} (hτ : 0 ≤ τ) :
    (∃ Y', SkewCert Y' ∧ SkewBound Y' (τ * τ)) ↔ 8 ≤ 13 * (τ * τ) + 4 * τ := by
  constructor
  · rintro ⟨Y', hY, hs⟩
    obtain ⟨h1, h2⟩ := skew_tests hY hs
    generalize Y' 0 0 = α at *
    have h3 : 1 - 9 * α ≤ 4 * τ := abs_le_of_sq (by grind) (by grind)
    by_cases h4 : τ ≤ 4
    · have h5 := sq_le_sq (g := (16 - 4 * τ) / 3) (c := 5 + 3 * α)
        (div_nonneg' (by grind) (by decide)) (by grind)
      grind
    · have := Rat.mul_nonneg (a := τ - 4) (b := τ) (by grind) hτ; grind
  · intro h
    refine ⟨skewCert ((1 - 4 * τ) / 27), skewCert_isCert _, skewCert_bound ?_ ?_⟩
    · grind
    · grind

/-- **Nonnegative optimum, exactly.** Nonnegative certificates reach the squared norm `s` if and
only if `s ≥ 25/48`, the square of `5 / (4 √3)`. -/
theorem skew_nonneg_iff {s : Rat} :
    (∃ Y', SkewCert Y' ∧ (∀ i j, 0 ≤ Y' i j) ∧ SkewBound Y' s) ↔ 25 / 48 ≤ s := by
  constructor
  · rintro ⟨Y', hY, h0, hs⟩
    have h1 := (skew_tests hY hs).1
    have h2 := h0 0 0
    have := Rat.mul_nonneg h2 h2
    grind
  · intro h
    exact ⟨skewCert 0, skewCert_isCert _, by decide +kernel, skewCert_bound (by grind) (by grind)⟩

/-- The rational witness with hub flow `-1/17` has squared residual norm `121/289`, and no smaller
bound holds for it. -/
theorem skew_witness : SkewCert (skewCert (-1 / 17)) ∧ SkewBound (skewCert (-1 / 17)) (121 / 289) ∧
    ∀ s, SkewBound (skewCert (-1 / 17)) s → 121 / 289 ≤ s :=
  ⟨skewCert_isCert _, skewCert_bound (by decide +kernel) (by decide +kernel), fun s hs => by
    have := (skew_tests (skewCert_isCert _) hs).2
    rw [(skewCert_entries _).1] at this; grind⟩

/-- Squared odds ratio of a cut, from the row masses `1/3` and the column masses `1/9, 4/9, 4/9`. -/
def skewOdds (S : Sel 3) : Rat :=
  oddsSq (share 3 (ones 3) S) (share 9 skewV (nbhd (starMask 2) S))

/-- **Strict triple separation.** The largest squared odds ratio is `2/5`. Every signed certificate
is strictly above it, and some signed certificate is strictly below every nonnegative one. -/
theorem skew_separation :
    (∃ S : Sel 3, (∃ i, S i = true) ∧ (∃ i, S i = false) ∧ skewOdds S = 2 / 5) ∧
    (∀ S : Sel 3, (∃ i, S i = true) → (∃ i, S i = false) → skewOdds S ≤ 2 / 5) ∧
    (∀ τ : Rat, 0 ≤ τ → (∃ Y', SkewCert Y' ∧ SkewBound Y' (τ * τ)) → 2 / 5 < τ * τ) ∧
    (∃ Y', SkewCert Y' ∧ SkewBound Y' (121 / 289)) ∧
    (∀ Y' s, SkewCert Y' → (∀ i j, 0 ≤ Y' i j) → SkewBound Y' s → 25 / 48 ≤ s) ∧
    (121 / 289 : Rat) < 25 / 48 := by
  refine ⟨⟨fun i => decide (i = 1), ⟨1, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩,
    fun S h h' => ?_, fun τ h0 h => ?_, ⟨_, skew_witness.1, skew_witness.2.1⟩,
    fun Y' s h1 h2 h3 => skew_nonneg_iff.1 ⟨Y', h1, h2, h3⟩, by decide +kernel⟩
  · have := forall_sel_of_all (p := fun S : Sel 3 => !(decide (∃ i, S i = true) &&
      decide (∃ i, S i = false)) || decide (skewOdds S ≤ 2 / 5)) (by decide +kernel) S
    simpa [h, h'] using this
  · have h1 := (skew_signed_iff h0).1 h
    apply Classical.byContradiction
    intro hn
    have h2 : 7 / 10 ≤ τ := by grind
    have := sq_le_sq (g := 7 / 10) (by decide +kernel) h2
    grind

end HallGrassmannian
