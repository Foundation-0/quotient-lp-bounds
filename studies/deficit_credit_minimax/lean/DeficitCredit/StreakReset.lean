import DeficitCredit.Automaton

/-!
# The streak counter and the bait word

This controller cools down after `L` zero outcomes in a row. One positive outcome resets the
count to `0`. The word `0^(L-1) 1`, repeated for ever, never starts a cooldown.
-/

namespace DeficitCredit

open Machine

/-- The streak counter with threshold `L` and cooldown `R`. -/
def streak (W : Weights) (L R : Nat) : Machine St where
  start := .active 0
  mode := modeOf W
  next
    | .active l, a =>
      if min a W.fastWidth = 0 then (if l + 1 < L then .active (l + 1) else .cool 0)
      else .active 0
    | .cool r, _ => coolNext R r
    | .probe, a => if min a W.probeWidth = 0 then .cool 0 else .active 0

/-- The bait: `L - 1` zero outcomes, then a single `1`. -/
def bait (L : Nat) : List Nat := List.replicate (L - 1) 0 ++ [1]

variable {W : Weights} {L R : Nat} {lam : Rat}

/-- Zero outcomes below the threshold only raise the count. -/
theorem streak_zeros (n : Nat) : ∀ l, l + n < L →
    (streak W L R).run (.active l) (List.replicate n 0) = .active (l + n) ∧
    (streak W L R).ticks W.q (.active l) (List.replicate n 0) = n * (W.q + W.fast) ∧
    (streak W L R).progress (.active l) (List.replicate n 0) = n := by
  induction n with
  | zero => intro l _; simp [ticks, progress]
  | succ n ih =>
    intro l h
    have h1 : l + 1 < L := by omega
    have hn : (streak W L R).next (.active l) 0 = .active (l + 1) := by simp [streak, h1]
    obtain ⟨h2, h3, h4⟩ := ih (l + 1) (by omega)
    rw [List.replicate_succ, run_cons, ticks, progress, hn, h2, h3, h4]
    refine ⟨by congr 1; omega, ?_, ?_⟩
    · simp only [streak, modeOf, Mode.over]
      rw [Nat.succ_mul]; omega
    · simp only [streak, modeOf, Mode.gain, Nat.zero_min]; omega

/-- One bait returns to the start. It takes `L (q + fast)` ticks for `L + 1` units. -/
theorem bait_loop (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth) :
    (streak W L R).run (.active 0) (bait L) = .active 0 ∧
    (streak W L R).ticks W.q (.active 0) (bait L) = L * (W.q + W.fast) ∧
    (streak W L R).progress (.active 0) (bait L) = L + 1 := by
  obtain ⟨h1, h2, h3⟩ := streak_zeros (W := W) (R := R) (L := L) (L - 1) 0 (by omega)
  have hm : min 1 W.fastWidth = 1 := by omega
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  rw [bait, run_append, ticks_append, progress_append, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · simp only [run_cons, run_nil, streak, hm]; rfl
  · simp only [ticks, streak, modeOf, Mode.over, Nat.add_sub_cancel, Nat.succ_mul]; omega
  · simp only [progress, streak, modeOf, Mode.gain, hm, Nat.add_sub_cancel]

/-- However often the bait is repeated, the controller never leaves fast mode. The cooldown
length plays no part. -/
theorem bait_never_cools (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth) (n : Nat) :
    ∀ u v, pow (bait L) n = u ++ v → ∃ l, l < L ∧
      (streak W L R).run (streak W L R).start u = .active l := by
  have base : ∀ u v, bait L = u ++ v → ∃ l, l < L ∧
      (streak W L R).run (.active 0) u = .active l := by
    intro u v h
    rcases List.append_eq_append_iff.1 h with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · rcases t with _ | ⟨x, t⟩
      · rw [h1, List.append_nil]
        exact ⟨_, by omega, (streak_zeros (L - 1) 0 (by omega)).1⟩
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨h3, h4⟩ := h2
        have h5 : t = [] := (List.append_eq_nil_iff.1 h4.symm).1
        subst h5; subst h3
        exact ⟨0, by omega, h1 ▸ (bait_loop hL hA).1⟩
    · have h3 : u.length ≤ L - 1 := by
        have := congrArg List.length h1
        simp at this; omega
      have h4 : u = List.replicate u.length 0 := by
        refine List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩
        exact (List.mem_replicate.1 (h1 ▸ List.mem_append_left t hb)).2
      rw [h4]
      exact ⟨_, by omega, (streak_zeros u.length 0 (by omega)).1⟩
  induction n with
  | zero =>
    intro u v h
    have : u = [] := (List.append_eq_nil_iff.1 h.symm).1
    subst this
    exact ⟨0, by omega, rfl⟩
  | succ n ih =>
    intro u v h
    rcases List.append_eq_append_iff.1 h with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · obtain ⟨l, hl, h3⟩ := ih t v h2
      refine ⟨l, hl, ?_⟩
      rw [h1, run_append]
      exact (congrArg (fun s => (streak W L R).run s t) (bait_loop hL hA).1).trans h3
    · exact base u t h1

/-- Cost per unit of progress on the bait. The cooldown length does not appear. -/
def baitRatio (W : Weights) (L : Nat) : Rat :=
  ((L * (W.q + W.fast) : Nat) : Rat) / ((W.q * (L + 1) : Nat) : Rat)

/-- Excess ticks per unit of progress on the bait. -/
def baitPeak (W : Weights) (L : Nat) : Rat := ((L : Rat) * W.fast - W.q) / (L + 1)

theorem baitRatio_eq (hq : 0 < W.q) (L : Nat) : baitRatio W L = 1 + baitPeak W L / W.q := by
  have hq' : (0 : Rat) < W.q := by exact_mod_cast hq
  have hL : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have h1 : (W.q : Rat) ≠ 0 := by grind
  have h2 : (L : Rat) + 1 ≠ 0 := by grind
  simp only [baitRatio, baitPeak, Rat.natCast_mul, Rat.natCast_add]
  grind

/-- On every repetition of the bait the cost is exactly `baitRatio` times the progress. -/
theorem bait_cost (hq : 0 < W.q) (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth) (n : Nat) :
    (streak W L R).cost W.q (streak W L R).start (pow (bait L) n) =
      baitRatio W L * (streak W L R).progress (streak W L R).start (pow (bait L) n) := by
  obtain ⟨h1, h2, h3⟩ := bait_loop (W := W) (R := R) hL hA
  have hL' : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have h5 : (streak W L R).reduced W.q (baitPeak W L) (.active 0) (bait L) = 0 := by
    have h6 : (L : Rat) + 1 ≠ 0 := by grind
    simp only [reduced, h2, h3, baitPeak, Rat.natCast_mul, Rat.natCast_add]
    grind
  rw [baitRatio_eq hq]
  exact cost_eq_of_reduced_zero _ hq
    ((reduced_pow _ W.q (baitPeak W L) h1 n).trans (by rw [h5, Rat.mul_zero]))

theorem baitPeak_le (hq : 0 < W.q) (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth)
    (h : (streak W L R).Guarantees W.q (1 + lam / W.q)) : baitPeak W L ≤ lam := by
  obtain ⟨h1, h2, h3⟩ := bait_loop (W := W) (R := R) hL hA
  have h4 : (streak W L R).reduced W.q lam (.active 0) (bait L) ≤ 0 :=
    loop_nonpos _ hq h [] rfl h1
  have hL' : (0 : Rat) ≤ L := Rat.natCast_nonneg
  simp only [reduced, h2, h3, Rat.natCast_mul, Rat.natCast_add] at h4
  rw [baitPeak, div_le_iff_le_mul (by grind)]
  grind

/-- A longer cooldown never helps: for every `R`, no ratio below the bait ratio is guaranteed. -/
theorem streak_ge_bait (hq : 0 < W.q) (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth) (R : Nat) {r : Rat}
    (h : (streak W L R).Guarantees W.q r) : baitRatio W L ≤ r := by
  rw [ratio_form hq r] at h ⊢
  rw [baitRatio_eq hq]
  exact ratio_mono hq (baitPeak_le hq hL hA h)

/-- Potential of the streak counter. -/
def streakPhi (W : Weights) (L R : Nat) (lam : Rat) : St → Rat
  | .active l => l * (W.fast - lam)
  | .cool r => L * (W.fast - lam) - lam * r
  | .probe => L * (W.fast - lam) - lam * R

theorem streak_potential (hR : 1 ≤ R) (h0 : 0 ≤ lam)
    (h1 : (W.probe : Rat) ≤ lam * (R + 1))
    (h2 : (L : Rat) * W.fast - W.q ≤ lam * (L + 1)) (hL : 1 ≤ L) :
    (streak W L R).Potential W.q lam (Valid L R) (streakPhi W L R lam) := by
  have hq : (0 : Rat) ≤ W.q := Rat.natCast_nonneg
  refine ⟨fun s a hs => ?_, fun s a hs => ?_⟩
  · cases s with
    | active l =>
      simp only [streak]
      split
      · split <;> simp only [Valid] <;> omega
      · exact hL
    | cool r => simp only [streak, coolNext]; split <;> simp only [Valid]; assumption
    | probe => simp only [streak]; split <;> simp only [Valid] <;> omega
  cases s with
  | active l =>
    simp only [Valid] at hs
    simp only [stepReduced, streak, modeOf, Mode.over, Mode.gain, Rat.natCast_add]
    split
    · rename_i h
      rw [h]
      split
      · simp only [streakPhi, Rat.natCast_add]; grind
      · have : l + 1 = L := by omega
        subst this
        simp only [streakPhi, Rat.natCast_add]; grind
    · have h3 : ((1 : Nat) : Rat) ≤ (min a W.fastWidth : Nat) :=
        Rat.natCast_le_natCast.2 (by omega)
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 hq
      have h5 := Rat.mul_le_mul_of_nonneg_left h3 h0
      have h6 : ((l + 1 : Nat) : Rat) ≤ L := Rat.natCast_le_natCast.2 hs
      have hl : (0 : Rat) ≤ l := Rat.natCast_nonneg
      simp only [Rat.natCast_add] at h6
      have h7 : ((l : Rat) + 1) * (W.fast - lam) ≤ W.q + lam := by
        by_cases hf : lam ≤ W.fast
        · have := Rat.mul_le_mul_of_nonneg_right h6 (c := (W.fast : Rat) - lam) (by grind)
          grind
        · have := Rat.mul_nonneg (a := (l : Rat) + 1) (b := lam - W.fast) (by grind) (by grind)
          grind
      simp only [streakPhi]
      grind
  | cool r =>
    simp only [Valid] at hs
    simp only [stepReduced, streak, modeOf, Mode.over, Mode.gain, coolNext]
    split
    · simp only [streakPhi, Rat.natCast_add]; grind
    · have h3 : r + 1 = R := by omega
      subst h3
      simp only [streakPhi, Rat.natCast_add]; grind
  | probe =>
    simp only [stepReduced, streak, modeOf, Mode.over, Mode.gain, Rat.natCast_add]
    split
    · rename_i h
      rw [h]; simp only [streakPhi]; grind
    · have h3 : ((1 : Nat) : Rat) ≤ (min a W.probeWidth : Nat) :=
        Rat.natCast_le_natCast.2 (by omega)
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 hq
      have h5 := Rat.mul_le_mul_of_nonneg_left h3 h0
      simp only [streakPhi]
      grind

theorem streak_guarantees (hq : 0 < W.q) (hR : 1 ≤ R) (hL : 1 ≤ L) (h0 : 0 ≤ lam)
    (h1 : (W.probe : Rat) ≤ lam * (R + 1))
    (h2 : (L : Rat) * W.fast - W.q ≤ lam * (L + 1)) :
    (streak W L R).Guarantees W.q (1 + lam / W.q) := by
  refine ⟨_, (streak_potential hR h0 h1 h2 hL).cost_le hq (B := L * W.fast)
    (show Valid L R (.active 0) from hL) fun s hs => ?_⟩
  have hF : (0 : Rat) ≤ W.fast := Rat.natCast_nonneg
  have hL' : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have k := Rat.mul_nonneg hL' h0
  cases s with
  | active l =>
    have h6 := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.2 (Nat.le_of_lt (show l < L from hs))) hF
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := l)) h0
    simp only [streakPhi]; grind
  | cool r =>
    have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := r))
    simp only [streakPhi]; grind
  | probe =>
    have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := R))
    simp only [streakPhi]; grind

theorem streak_probe_le (hq : 0 < W.q) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (h : (streak W L R).Guarantees W.q (1 + lam / W.q)) :
    (W.probe : Rat) ≤ lam * (R + 1) := by
  obtain ⟨z1, -, -⟩ := streak_zeros (W := W) (R := R) (L := L) (L - 1) 0 (by omega)
  have h0 : (streak W L R).run (streak W L R).start (List.replicate (L - 1) 0 ++ [0]) =
      .cool 0 := by
    rw [run_append, show (streak W L R).start = .active 0 from rfl, z1]
    have : ¬ 0 + (L - 1) + 1 < L := by omega
    simp only [run_cons, run_nil, streak, Nat.zero_min, this, ite_true, ite_false]
  obtain ⟨h1, h2⟩ := cool_walk (M := streak W L R) (lam := lam) (fun _ => rfl) (fun _ _ => rfl)
    W.q (List.replicate R 0) 0 (by simp; omega) (by simp)
  have h3 : (streak W L R).run (.cool 0) (probeLoop R) = .cool 0 := by
    rw [probeLoop, run_append, h1]
    simp only [run_cons, run_nil, streak, Nat.zero_min, ite_true]
  have h4 := loop_nonpos _ hq h _ h0 h3
  rw [probeLoop, reduced_append, h1, h2] at h4
  simp only [reduced_cons, reduced_nil, stepReduced, streak, modeOf, Mode.over, Mode.gain,
    Nat.zero_min, Rat.natCast_add, List.length_replicate] at h4
  grind

/-- The exact worst case of the streak counter: the worse of the bait and the failed probe. -/
theorem streak_worstRatio (hq : 0 < W.q) (hR : 1 ≤ R) (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth) :
    (streak W L R).WorstRatio W.q
      (1 + max ((W.probe : Rat) / (R + 1)) (baitPeak W L) / W.q) := by
  have hR' : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have hL' : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have h0 : 0 ≤ (W.probe : Rat) / (R + 1) := by
    rw [le_div_iff_mul_le (by grind), Rat.zero_mul]; exact Rat.natCast_nonneg
  refine worstRatio_of _ hq (streak_guarantees hq hR hL (by grind) ?_ ?_) fun lam h => ?_
  · rw [← div_le_iff_le_mul (by grind)]; grind
  · rw [← div_le_iff_le_mul (by grind)]
    show baitPeak W L ≤ _
    grind
  · have h1 := (div_le_iff_le_mul (c := (R : Rat) + 1) (by grind)).2 (streak_probe_le hq hR hL h)
    have h2 := baitPeak_le hq hL hA h
    grind

/-- Once the cooldown is long enough for the bait to be the worst case, the ratio stays at the
bait ratio for every longer cooldown. -/
theorem streak_worstRatio_bait (hq : 0 < W.q) (hR : 1 ≤ R) (hL : 1 ≤ L) (hA : 1 ≤ W.fastWidth)
    (h : (W.probe : Rat) ≤ baitPeak W L * (R + 1)) :
    (streak W L R).WorstRatio W.q (baitRatio W L) := by
  have hR' : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have h1 := (div_le_iff_le_mul (c := (R : Rat) + 1) (by grind)).2 h
  have h2 : max ((W.probe : Rat) / (R + 1)) (baitPeak W L) = baitPeak W L := by grind
  rw [baitRatio_eq hq, ← h2]
  exact streak_worstRatio hq hR hL hA

/-- The controller that never cools down. -/
def alwaysFast (W : Weights) : Machine Unit where
  start := ()
  mode _ := .fast W.fast W.fastWidth
  next _ _ := ()

theorem alwaysFast_worstRatio (hq : 0 < W.q) :
    (alwaysFast W).WorstRatio W.q (1 + (W.fast : Rat) / W.q) := by
  have hF : (0 : Rat) ≤ W.fast := Rat.natCast_nonneg
  have hQ : (0 : Rat) ≤ W.q := Rat.natCast_nonneg
  refine worstRatio_of _ hq ⟨_, Potential.cost_le (Inv := fun _ => True) (phi := fun _ => 0)
    (B := 0) hq ⟨fun _ _ _ => trivial, fun _ a _ => ?_⟩ trivial (fun _ _ => Rat.le_refl)⟩
    fun lam h => ?_
  · have h1 := Rat.mul_nonneg hQ (Rat.natCast_nonneg (a := min a W.fastWidth))
    have h2 := Rat.mul_nonneg hF (Rat.natCast_nonneg (a := min a W.fastWidth))
    simp only [stepReduced, alwaysFast, Mode.over, Mode.gain, Rat.natCast_add]
    grind
  · have := loop_nonpos _ hq h [] rfl (c := [0]) rfl
    simp only [reduced_cons, reduced_nil, stepReduced, alwaysFast, Mode.over, Mode.gain,
      Nat.zero_min, Rat.natCast_add] at this
    grind

end DeficitCredit
