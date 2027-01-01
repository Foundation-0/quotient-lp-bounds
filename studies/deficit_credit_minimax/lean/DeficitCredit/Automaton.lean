import DeficitCredit.Basic

/-!
# The deficit counter: an exact potential and the exact worst-case ratio

A fast step with outcome `a` changes the deficit by `fast - q * a`. The deficit never drops
below `0`. At `D` or more the controller cools down for `R` safe steps and then probes. A failed
probe starts a new cooldown. A good probe returns to fast mode with deficit `e`.
-/

namespace DeficitCredit

/-- Step weights. `q` ticks make one unit step. A fast step takes `q + fast` ticks and can add up
to `fastWidth` extra units. A probe takes `q + probe` ticks and can add up to `probeWidth`. -/
structure Weights where
  q : Nat
  fast : Nat
  fastWidth : Nat
  probe : Nat
  probeWidth : Nat

/-- States shared by both automata. -/
inductive St where
  | active (d : Nat)
  | cool (r : Nat)
  | probe
  deriving DecidableEq

/-- The mode used in each state, for both automata. -/
def modeOf (W : Weights) : St → Mode
  | .active _ => .fast W.fast W.fastWidth
  | .cool _ => .safe
  | .probe => .fast W.probe W.probeWidth

/-- The next cooldown state, or the probe after `R` safe steps. -/
def coolNext (R r : Nat) : St := if r + 1 < R then .cool (r + 1) else .probe

/-- The deficit counter with threshold `D`, cooldown `R` and entry deficit `e`. -/
def deficit (W : Weights) (D R e : Nat) : Machine St where
  start := .active 0
  mode := modeOf W
  next
    | .active d, a =>
      if d + W.fast < D + W.q * min a W.fastWidth then
        .active (d + W.fast - W.q * min a W.fastWidth)
      else .cool 0
    | .cool r, _ => coolNext R r
    | .probe, a => if min a W.probeWidth = 0 then .cool 0 else .active e

/-- States that can occur. -/
def Valid (D R : Nat) : St → Prop
  | .active d => d < D
  | .cool r => r < R
  | .probe => True

/-- The potential. In fast mode it is the deficit. A cooldown pays it back at rate `lam`. -/
def phi (W : Weights) (D R : Nat) (lam : Rat) : St → Rat
  | .active d => d
  | .cool r => (D : Rat) - 1 + W.fast - lam - lam * r
  | .probe => (D : Rat) - 1 + W.fast - lam - lam * R

open Machine

variable {W : Weights} {D R e : Nat} {lam : Rat}

theorem valid_next (hR : 1 ≤ R) (he : e < D) (s : St) (a : Nat) (hs : Valid D R s) :
    Valid D R ((deficit W D R e).next s a) := by
  cases s with
  | active d =>
    simp only [deficit]
    split
    · simp only [Valid] at *; omega
    · exact hR
  | cool r =>
    simp only [deficit, coolNext]
    split
    · assumption
    · trivial
  | probe =>
    simp only [deficit]
    split
    · exact hR
    · exact he

theorem valid_run (hR : 1 ≤ R) (he : e < D) (u : List Nat) :
    ∀ s, Valid D R s → Valid D R ((deficit W D R e).run s u) := by
  induction u with
  | nil => exact fun _ h => h
  | cons a u ih => exact fun s h => ih _ (valid_next hR he s a h)

theorem valid_start (he : e < D) : Valid D R (deficit W D R e).start := by
  simp only [deficit, Valid]; omega

/-- The potential works for every rate `lam` that covers the failed probe and the shortest
pass through fast mode. -/
theorem deficit_potential (hR : 1 ≤ R) (he : e < D) (h0 : 0 ≤ lam)
    (h1 : (W.probe : Rat) ≤ lam * (R + 1))
    (h2 : (W.probe : Rat) + W.fast - W.q + (D - 1 - e) ≤ lam * (R + 3)) :
    (deficit W D R e).Potential W.q lam (Valid D R) (phi W D R lam) := by
  refine ⟨valid_next hR he, fun s a hs => ?_⟩
  have hq : (0 : Rat) ≤ W.q := Rat.natCast_nonneg
  cases s with
  | active d =>
    simp only [Valid] at hs
    simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, Rat.natCast_add]
    have hm : (0 : Rat) ≤ lam * (min a W.fastWidth : Nat) :=
      Rat.mul_nonneg h0 Rat.natCast_nonneg
    split
    · rename_i h
      have h3 : d + W.fast ≤ (d + W.fast - W.q * min a W.fastWidth) + W.q * min a W.fastWidth := by
        omega
      have h4 := Rat.natCast_le_natCast.2 h3
      simp only [Rat.natCast_add, Rat.natCast_mul] at h4
      simp only [phi]
      grind
    · have h4 : ((d + 1 : Nat) : Rat) ≤ D := Rat.natCast_le_natCast.2 hs
      have h5 : (0 : Rat) ≤ (W.q : Rat) * (min a W.fastWidth : Nat) :=
        Rat.mul_nonneg hq Rat.natCast_nonneg
      simp only [Rat.natCast_add] at h4
      simp only [phi]
      grind
  | cool r =>
    simp only [Valid] at hs
    simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, coolNext]
    split
    · simp only [phi, Rat.natCast_add]; grind
    · have h3 : r + 1 = R := by omega
      subst h3
      simp only [phi, Rat.natCast_add]; grind
  | probe =>
    simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, Rat.natCast_add]
    split
    · rename_i h
      rw [h]; simp only [phi]; grind
    · rename_i h
      have h3 : ((1 : Nat) : Rat) ≤ (min a W.probeWidth : Nat) :=
        Rat.natCast_le_natCast.2 (by omega)
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 hq
      have h5 := Rat.mul_le_mul_of_nonneg_left h3 h0
      simp only [phi]
      grind

theorem phi_le (h0 : 0 ≤ lam) (s : St) (hs : Valid D R s) :
    phi W D R lam s ≤ D - 1 + W.fast := by
  have hF : (0 : Rat) ≤ W.fast := Rat.natCast_nonneg
  cases s with
  | active d =>
    have h4 : ((d + 1 : Nat) : Rat) ≤ D := Rat.natCast_le_natCast.2 hs
    simp only [Rat.natCast_add] at h4
    simp only [phi]; grind
  | cool r =>
    have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := r))
    simp only [phi]; grind
  | probe =>
    have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := R))
    simp only [phi]; grind

/-- Bound for every word and every entry deficit. The constant `(D - 1 + fast) / q` does not
depend on the length of the word. -/
theorem deficit_cost_le (hq : 0 < W.q) (hR : 1 ≤ R) (he : e < D) (h0 : 0 ≤ lam)
    (h1 : (W.probe : Rat) ≤ lam * (R + 1))
    (h2 : (W.probe : Rat) + W.fast - W.q + (D - 1 - e) ≤ lam * (R + 3)) (w : List Nat) :
    (deficit W D R e).cost W.q (.active 0) w ≤
      (1 + lam / W.q) * (deficit W D R e).progress (.active 0) w + (D - 1 + W.fast) / W.q := by
  have := (deficit_potential hR he h0 h1 h2).cost_le hq (show Valid D R (.active 0) by
    simp only [Valid]; omega) (phi_le h0) w
  simpa [deficit, phi, Rat.sub_eq_add_neg, Rat.add_zero] using this

/-! ## Fast mode alone never gains excess cost -/

/-- While the controller stays in fast mode, the excess ticks are at most the rise of the
deficit. -/
theorem active_excess_le {d d' : Nat} (w : List Nat)
    (hw : ∀ u v, w = u ++ v → ∃ x, (deficit W D R e).run (.active d) u = .active x)
    (hd : (deficit W D R e).run (.active d) w = .active d') :
    (deficit W D R e).ticks W.q (.active d) w + d ≤
      W.q * (deficit W D R e).progress (.active d) w + d' := by
  induction w generalizing d with
  | nil => simp only [run_nil, St.active.injEq] at hd; simp [ticks, progress, hd]
  | cons a w ih =>
    obtain ⟨x, hx⟩ := hw [a] w rfl
    simp only [run_cons, run_nil] at hx
    rw [run_cons, hx] at hd
    have h1 := ih (d := x) (fun u v h => by
      have := hw (a :: u) v (by simp [h])
      simpa only [run_cons, hx] using this) hd
    simp only [ticks, progress, hx]
    have h2 : d + W.fast ≤ x + W.q * min a W.fastWidth := by
      simp only [deficit] at hx
      split at hx
      · simp only [St.active.injEq] at hx; omega
      · simp at hx
    simp only [deficit, modeOf, Mode.over, Mode.gain, Nat.mul_add, Nat.mul_one] at *
    omega

/-- No bait loop: a loop that stays in fast mode costs at most one unit step per unit of
progress. -/
theorem no_bait_loop {d : Nat} (w : List Nat)
    (hw : ∀ u v, w = u ++ v → ∃ x, (deficit W D R e).run (.active d) u = .active x)
    (hd : (deficit W D R e).run (.active d) w = .active d) :
    (deficit W D R e).ticks W.q (.active d) w ≤
      W.q * (deficit W D R e).progress (.active d) w := by
  have := active_excess_le w hw hd
  omega

/-! ## The two worst loops -/

/-- Outcomes are ignored during a cooldown. -/
theorem cool_walk {M : Machine St} (hm : ∀ r, M.mode (.cool r) = .safe)
    (hn : ∀ r a, M.next (.cool r) a = coolNext R r) (q : Nat) (w : List Nat) :
    ∀ r, w ≠ [] → r + w.length = R →
      M.run (.cool r) w = .probe ∧ M.reduced q lam (.cool r) w = -(lam * w.length) := by
  induction w with
  | nil => intro r h; exact absurd rfl h
  | cons a w ih =>
    intro r _ hr
    simp only [List.length_cons] at hr
    have hs : M.stepReduced q lam (.cool r) a = -lam := by
      simp only [stepReduced, hm, Mode.over, Mode.gain, Nat.add_zero]; grind
    rw [run_cons, reduced_cons, hn, hs]
    by_cases hw : w = []
    · subst hw
      simp only [List.length_nil] at hr
      have : ¬ r + 1 < R := by omega
      simp only [coolNext, this, ite_false, run_nil, reduced_nil, List.length_cons,
        List.length_nil, true_and]
      grind
    · have h1 : 0 < w.length := List.length_pos_iff.2 hw
      have : r + 1 < R := by omega
      simp only [coolNext, this, ite_true]
      obtain ⟨h2, h3⟩ := ih (r + 1) hw (by omega)
      refine ⟨h2, ?_⟩
      rw [h3, List.length_cons, Rat.natCast_add]
      grind

/-- A run of `n` zero outcomes that first reaches the threshold on its last step. -/
theorem drought (n : Nat) : ∀ d, d + n * W.fast < D → D ≤ d + (n + 1) * W.fast →
    (deficit W D R e).run (.active d) (List.replicate (n + 1) 0) = .cool 0 ∧
    (deficit W D R e).reduced W.q lam (.active d) (List.replicate (n + 1) 0) =
      (n + 1) * (W.fast - lam) := by
  induction n with
  | zero =>
    intro d h1 h2
    have h3 : ¬ d + W.fast < D := by omega
    simp only [List.replicate_succ, List.replicate_zero, run_cons, run_nil, reduced_cons,
      reduced_nil, stepReduced, deficit, modeOf, Mode.over, Mode.gain, Nat.zero_min, Nat.mul_zero,
      Nat.add_zero, h3, ite_false, true_and, Rat.natCast_add]
    grind
  | succ n ih =>
    intro d h1 h2
    have e1 : (n + 1) * W.fast = n * W.fast + W.fast := Nat.succ_mul _ _
    have e2 : (n + 1 + 1) * W.fast = n * W.fast + W.fast + W.fast := by
      rw [Nat.succ_mul, Nat.succ_mul]
    obtain ⟨h4, h5⟩ := ih (d + W.fast) (by omega) (by omega)
    have h3 : d + W.fast < D := by omega
    have hn : (deficit W D R e).next (.active d) 0 = .active (d + W.fast) := by
      simp [deficit, h3]
    rw [List.replicate_succ, run_cons, reduced_cons, hn]
    refine ⟨h4, ?_⟩
    rw [h5]
    simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, Nat.zero_min, Rat.natCast_add]
    grind

/-- Zero outcomes always end fast mode, after `(D - 1 - d) / fast + 1` steps. -/
theorem drought_length (hF : 0 < W.fast) {d : Nat} (hd : d < D) :
    d + (D - 1 - d) / W.fast * W.fast < D ∧
      D ≤ d + ((D - 1 - d) / W.fast + 1) * W.fast := by
  have h1 := Nat.div_add_mod (D - 1 - d) W.fast
  have h2 := Nat.mod_lt (D - 1 - d) hF
  rw [Nat.mul_comm] at h1
  rw [Nat.succ_mul]
  omega

theorem reaches_cool (hF : 0 < W.fast) (hD : 1 ≤ D) :
    (deficit W D R e).run (deficit W D R e).start
      (List.replicate ((D - 1 - 0) / W.fast + 1) 0) = .cool 0 :=
  (drought (lam := 0) _ 0 (drought_length hF hD).1 (drought_length hF hD).2).1

/-- `R` safe steps and a failed probe. -/
def probeLoop (R : Nat) : List Nat := List.replicate R 0 ++ [0]

/-- `R` safe steps, a good probe, and `n` zero outcomes in fast mode. -/
def reentryLoop (R n : Nat) : List Nat := List.replicate R 0 ++ 1 :: List.replicate n 0

theorem probeLoop_eq (hR : 1 ≤ R) :
    (deficit W D R e).run (.cool 0) (probeLoop R) = .cool 0 ∧
    (deficit W D R e).reduced W.q lam (.cool 0) (probeLoop R) = W.probe - lam * (R + 1) := by
  obtain ⟨h1, h2⟩ := cool_walk (M := deficit W D R e) (lam := lam) (fun _ => rfl) (fun _ _ => rfl)
    W.q (List.replicate R 0) 0 (by simp; omega) (by simp)
  rw [probeLoop, run_append, reduced_append, h1, h2]
  simp only [run_cons, run_nil, reduced_cons, reduced_nil, stepReduced, deficit, modeOf, Mode.over,
    Mode.gain, Nat.zero_min, ite_true, true_and, Rat.natCast_add, List.length_replicate]
  grind

theorem reentryLoop_eq (hR : 1 ≤ R) (hB : 1 ≤ W.probeWidth) (n : Nat)
    (h1 : e + n * W.fast < D) (h2 : D ≤ e + (n + 1) * W.fast) :
    (deficit W D R e).run (.cool 0) (reentryLoop R (n + 1)) = .cool 0 ∧
    (deficit W D R e).reduced W.q lam (.cool 0) (reentryLoop R (n + 1)) =
      W.probe - W.q + (n + 1) * W.fast - lam * (R + 3 + n) := by
  obtain ⟨h3, h4⟩ := cool_walk (M := deficit W D R e) (lam := lam) (fun _ => rfl) (fun _ _ => rfl)
    W.q (List.replicate R 0) 0 (by simp; omega) (by simp)
  obtain ⟨h5, h6⟩ := drought (W := W) (R := R) (e := e) (lam := lam) n e h1 h2
  have hm : min 1 W.probeWidth = 1 := by omega
  have hn : (deficit W D R e).next .probe 1 = .active e := by
    simp only [deficit, hm]; rfl
  have hs : (deficit W D R e).stepReduced W.q lam .probe 1 = W.probe - W.q - 2 * lam := by
    simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, hm, Rat.natCast_add]
    grind
  rw [reentryLoop, run_append, reduced_append, h3, h4, run_cons, reduced_cons, hn, hs, h5, h6]
  refine ⟨rfl, ?_⟩
  rw [List.length_replicate]
  grind

/-! ## The exact ratio -/

/-- Excess ticks per unit of progress on the worse of the two loops, for entry `D - 1`. -/
def peak (W : Weights) (R : Nat) : Rat :=
  max ((W.probe : Rat) / (R + 1)) (((W.probe : Rat) + W.fast - W.q) / (R + 3))

theorem peak_le_iff (W : Weights) (R : Nat) (lam : Rat) :
    peak W R ≤ lam ↔ (W.probe : Rat) ≤ lam * (R + 1) ∧
      (W.probe : Rat) + W.fast - W.q ≤ lam * (R + 3) := by
  have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
  rw [← div_le_iff_le_mul (by grind), ← div_le_iff_le_mul (by grind), peak]
  grind

theorem peak_nonneg (W : Weights) (R : Nat) : 0 ≤ peak W R := by
  have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have h : 0 ≤ (W.probe : Rat) / (R + 1) := by
    rw [le_div_iff_mul_le (by grind), Rat.zero_mul]; exact Rat.natCast_nonneg
  exact Rat.le_trans h ((peak_le_iff W R _).1 Rat.le_refl |>.1 |> (div_le_iff_le_mul (by grind)).2)

/-- Every entry deficit is subject to the lower bound `peak`. -/
theorem peak_le_of_guarantees (hq : 0 < W.q) (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth)
    (hR : 1 ≤ R) (he : e < D) (h : (deficit W D R e).Guarantees W.q (1 + lam / W.q)) :
    peak W R ≤ lam := by
  have h0 := reaches_cool (R := R) (e := e) hF (show 1 ≤ D by omega)
  obtain ⟨p1, p2⟩ := probeLoop_eq (W := W) (D := D) (e := e) (lam := lam) hR
  have p3 := loop_nonpos _ hq h _ h0 p1
  obtain ⟨n1, n2⟩ := drought_length (D := D) hF he
  obtain ⟨r1, r2⟩ := reentryLoop_eq (R := R) (lam := lam) hR hB _ n1 n2
  have r3 := loop_nonpos _ hq h _ h0 r1
  rw [p2] at p3
  rw [r2] at r3
  generalize (D - 1 - e) / W.fast = n at r3
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hf : (0 : Rat) ≤ W.fast := Rat.natCast_nonneg
  have hQ : (0 : Rat) ≤ W.q := Rat.natCast_nonneg
  rw [peak_le_iff]
  refine ⟨by grind, ?_⟩
  by_cases hl : lam ≤ W.fast
  · have := Rat.mul_le_mul_of_nonneg_left hl hn
    grind
  · grind

/-- The exact worst-case ratio for entry `D - 1`, for all weights and all `D, R >= 1`. -/
theorem deficit_worstRatio (hq : 0 < W.q) (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth)
    (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (deficit W D R (D - 1)).WorstRatio W.q (1 + peak W R / W.q) := by
  have he : ((D - 1 : Nat) : Rat) + 1 = D := by
    have : D - 1 + 1 = D := by omega
    exact_mod_cast congrArg (Nat.cast (R := Rat)) this
  obtain ⟨h1, h2⟩ := (peak_le_iff W R _).1 Rat.le_refl
  exact worstRatio_of _ hq
    ⟨_, deficit_cost_le hq hR (by omega) (peak_nonneg W R) h1 (by grind)⟩
    fun _ h => peak_le_of_guarantees hq hF hB hR (by omega) h

/-- Entry `D - 1` is the best choice for all weights: no entry deficit guarantees less. -/
theorem entry_pred_optimal (hq : 0 < W.q) (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth)
    (hR : 1 ≤ R) (he : e < D) {r : Rat} (hr : (deficit W D R e).Guarantees W.q r) :
    (deficit W D R (D - 1)).Guarantees W.q r := by
  rw [ratio_form hq r] at hr ⊢
  exact (deficit_worstRatio hq hF hB (by omega) hR).1.mono
    (ratio_mono hq (peak_le_of_guarantees hq hF hB hR he hr))

end DeficitCredit
