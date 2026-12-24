import DeficitCredit.Automaton

/-!
# The floor for every causal controller

Suppose every run of safe steps has length at most `R`, and every fast step costs at least `m`
extra ticks. If all outcomes are zero, each block of `R + 1` steps pays `m` extra ticks for
`R + 1` units of progress. So no such controller beats `1 + m / (q (R + 1))`.
-/

namespace DeficitCredit

open Machine

namespace Machine

variable {σ : Type u} (M : Machine σ)

/-- Every step along `w` is safe. -/
def AllSafe : σ → List Nat → Prop
  | _, [] => True
  | s, a :: w => M.mode s = .safe ∧ AllSafe (M.next s a) w

/-- After any history, at most `R` safe steps follow each other. -/
def CooldownAtMost (R : Nat) : Prop :=
  ∀ u w, M.AllSafe (M.run M.start u) w → w.length ≤ R

/-- Every fast step costs at least `m` extra ticks. -/
def OverheadAtLeast (m : Nat) : Prop := ∀ s o k, M.mode s = .fast o k → m ≤ o

/-- A safe step reveals nothing about the outcome. -/
def Blind : Prop := ∀ s a b, M.mode s = .safe → M.next s a = M.next s b

/-- After any history, on a stream whose outcomes are all `g`, a fast step is tried within
`R + 1` steps. -/
def RecoversWithin (R g : Nat) : Prop :=
  ∀ u, ¬ M.AllSafe (M.run M.start u) (List.replicate (R + 1) g)

theorem allSafe_replicate (hb : M.Blind) (g : Nat) (w : List Nat) : ∀ s n, M.AllSafe s w →
    n ≤ w.length → M.AllSafe s (List.replicate n g) := by
  induction w with
  | nil => intro s n _ hn; simp only [List.length_nil, Nat.le_zero] at hn; subst hn; trivial
  | cons a w ih =>
    intro s n h hn
    cases n with
    | zero => trivial
    | succ n =>
      refine ⟨h.1, ?_⟩
      rw [hb s g a h.1]
      exact ih _ n h.2 (by simpa using hn)

/-- Prompt recovery on good streams already limits every cooldown, on every stream. -/
theorem cooldownAtMost_of_recovers (hb : M.Blind) {R g : Nat} (h : M.RecoversWithin R g) :
    M.CooldownAtMost R := by
  intro u w hw
  apply Classical.byContradiction
  intro hn
  exact h u (M.allSafe_replicate hb g w _ _ hw (by omega))

theorem ticks_ge (q : Nat) (w : List Nat) : ∀ s, q * w.length ≤ M.ticks q s w := by
  induction w with
  | nil => intro s; simp
  | cons a w ih =>
    intro s
    have := ih (M.next s a)
    simp only [ticks, List.length_cons, Nat.mul_add]
    omega

theorem ticks_ge_of_not_allSafe (q : Nat) {m : Nat} (hm : M.OverheadAtLeast m) (w : List Nat) :
    ∀ s, ¬ M.AllSafe s w → q * w.length + m ≤ M.ticks q s w := by
  induction w with
  | nil => intro s h; exact absurd trivial h
  | cons a w ih =>
    intro s h
    simp only [ticks, List.length_cons, Nat.mul_add]
    cases hs : M.mode s with
    | safe =>
      have := ih (M.next s a) fun h' => h ⟨hs, h'⟩
      simp only [Mode.over]; omega
    | fast o k =>
      have h1 := hm s o k hs
      have h2 := M.ticks_ge q w (M.next s a)
      simp only [Mode.over]; omega

theorem progress_zeros (n : Nat) : ∀ s, M.progress s (List.replicate n 0) = n := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [List.replicate_succ, progress, ih]
    cases M.mode s <;> simp [Mode.gain] <;> omega

/-- With all outcomes zero, `k` blocks of `R + 1` steps pay at least `k m` extra ticks. -/
theorem ticks_zeros_ge (q : Nat) {m R : Nat} (hm : M.OverheadAtLeast m)
    (hc : M.CooldownAtMost R) (k : Nat) :
    q * (k * (R + 1)) + k * m ≤ M.ticks q M.start (List.replicate (k * (R + 1)) 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← List.replicate_append_replicate, ticks_append]
    have h1 := M.ticks_ge_of_not_allSafe q hm (List.replicate (R + 1) 0)
      (M.run M.start (List.replicate (k * (R + 1)) 0)) fun h => by
        have := hc _ _ h
        simp only [List.length_replicate] at this
        omega
    rw [List.length_replicate] at h1
    rw [Nat.mul_add, Nat.succ_mul]
    omega

/-- The floor `1 + m / (q (R + 1))`. -/
def floorRatio (q m R : Nat) : Rat := 1 + (m : Rat) / (R + 1) / q

/-- No causal controller in this class guarantees less than the floor. The state type is
arbitrary, and one fixed word, all zeros, defeats every controller. -/
theorem floor_le {q m R : Nat} (hq : 0 < q) (hm : M.OverheadAtLeast m) (hc : M.CooldownAtMost R)
    {r : Rat} (h : M.Guarantees q r) : floorRatio q m R ≤ r := by
  rw [ratio_form hq r] at h ⊢
  generalize (q : Rat) * (r - 1) = lam at h
  obtain ⟨C, hC⟩ := (M.guarantees_iff hq lam).1 h
  have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
  refine ratio_mono hq ((div_le_iff_le_mul (by grind)).2 ?_)
  have := nonpos_of_mul_le (x := (m : Rat) - lam * (R + 1)) (K := C) fun k => by
    have h1 := hC (List.replicate (k * (R + 1)) 0)
    have h2 := Rat.natCast_le_natCast.2 (M.ticks_zeros_ge q hm hc k)
    rw [reduced, progress_zeros] at h1
    simp only [Rat.natCast_add, Rat.natCast_mul] at h1 h2
    grind
  grind

/-- The same floor from good behaviour alone: a controller that is blind in safe mode and always
returns to a fast step within `R + 1` steps of a good stream is bound by the floor. -/
theorem floor_le_of_recovers {q m R g : Nat} (hq : 0 < q) (hm : M.OverheadAtLeast m)
    (hb : M.Blind) (hr : M.RecoversWithin R g) {r : Rat} (h : M.Guarantees q r) :
    floorRatio q m R ≤ r :=
  M.floor_le hq hm (M.cooldownAtMost_of_recovers hb hr) h

/-- Staying fast through a burst of `b` zero outcomes has a price: the additive constant of any
guarantee is at least `b (fast - lam) / q`. -/
theorem burst_price {q : Nat} (hq : 0 < q) {lam C : Rat} {f b : Nat}
    (hf : ∀ n, n < b → f ≤ (M.mode (M.run M.start (List.replicate n 0))).over)
    (h : ∀ w, M.cost q M.start w ≤ (1 + lam / q) * M.progress M.start w + C) :
    (b : Rat) * (f - lam) / q ≤ C := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have key : ∀ n, n ≤ b → n * (q + f) ≤ M.ticks q M.start (List.replicate n 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hf n (by omega)
      rw [← List.replicate_append_replicate, ticks_append, Nat.succ_mul]
      simp only [List.replicate_succ, List.replicate_zero, ticks]
      omega
  have h1 := h (List.replicate b 0)
  have h2 := Rat.natCast_le_natCast.2 (key b (Nat.le_refl _))
  have h3 := scale_ratio hq' lam (M.progress M.start (List.replicate b 0)) (C * q)
  rw [Rat.mul_div_cancel (by grind)] at h3
  rw [cost, div_le_iff_le_mul hq', h3, progress_zeros] at h1
  rw [div_le_iff_le_mul hq']
  simp only [Rat.natCast_mul, Rat.natCast_add] at h2
  grind

/-- Some limit on cooldowns is needed: the controller that is always safe guarantees ratio `1`. -/
def alwaysSafe : Machine Unit := ⟨(), fun _ => .safe, fun _ _ => ()⟩

theorem alwaysSafe_guarantees {q : Nat} (hq : 0 < q) : alwaysSafe.Guarantees q 1 := by
  have h : alwaysSafe.Guarantees q (1 + 0 / q) :=
    (alwaysSafe.guarantees_iff hq 0).2 ⟨0, fun w => by
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [reduced_cons]
        have : alwaysSafe.stepReduced q 0 alwaysSafe.start a = 0 := by
          simp only [stepReduced, alwaysSafe, Mode.over, Mode.gain, Nat.add_zero]; grind
        rw [this, Rat.zero_add]; exact ih⟩
  have e : (1 : Rat) + 0 / q = 1 := by grind
  rwa [e] at h

end Machine

/-! ## The deficit counter reaches the floor -/

variable {W : Weights} {D R e : Nat}

theorem allSafe_cool (w : List Nat) : ∀ r, r < R →
    (deficit W D R e).AllSafe (.cool r) w → r + w.length ≤ R := by
  induction w with
  | nil => intro r hr _; simp; omega
  | cons a w ih =>
    intro r hr h
    have h2 := h.2
    simp only [deficit, coolNext] at h2
    simp only [List.length_cons]
    split at h2
    · have := ih (r + 1) (by assumption) h2; omega
    · cases w with
      | nil => simp; omega
      | cons b w => exact absurd h2.1 (by simp [modeOf])

theorem deficit_cooldownAtMost (hR : 1 ≤ R) (he : e < D) :
    (deficit W D R e).CooldownAtMost R := by
  intro u w h
  have hv := valid_run (W := W) hR he u _ (valid_start (W := W) (R := R) he)
  cases w with
  | nil => simp
  | cons a w =>
    generalize (deficit W D R e).run (deficit W D R e).start u = s at h hv
    cases s with
    | cool r => have := allSafe_cool _ r hv h; omega
    | active d => exact absurd h.1 (by simp [deficit, modeOf])
    | probe => exact absurd h.1 (by simp [deficit, modeOf])

theorem deficit_overheadAtLeast {m : Nat} (h1 : m ≤ W.fast) (h2 : m ≤ W.probe) :
    (deficit W D R e).OverheadAtLeast m := by
  intro s o k h
  cases s <;> simp only [deficit, modeOf, Mode.fast.injEq, reduceCtorEq] at h <;> omega

theorem deficit_blind : (deficit W D R e).Blind := by
  intro s a b h
  cases s <;> simp only [deficit, modeOf, reduceCtorEq] at h ⊢

theorem deficit_recovers {g : Nat} (hR : 1 ≤ R) (he : e < D) :
    (deficit W D R e).RecoversWithin R g := by
  intro u h
  have := deficit_cooldownAtMost hR he u _ h
  simp only [List.length_replicate] at this
  omega

/-- Entry `D - 1` reaches the floor exactly when a fast step is not too expensive:
`fast (R + 1) <= q (R + 1) + 2 probe`. -/
theorem deficit_reaches_floor_iff (hq : 0 < W.q) (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth)
    (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (deficit W D R (D - 1)).Guarantees W.q (floorRatio W.q W.probe R) ↔
      W.fast * (R + 1) ≤ W.q * (R + 1) + 2 * W.probe := by
  have hR' : (0 : Rat) ≤ R := Rat.natCast_nonneg
  have h1 : ((R : Rat) + 1) ≠ 0 := by grind
  have key : peak W R ≤ (W.probe : Rat) / (R + 1) ↔
      W.fast * (R + 1) ≤ W.q * (R + 1) + 2 * W.probe := by
    have h2 : (W.probe : Rat) / (R + 1) * (R + 1) = W.probe := Rat.div_mul_cancel h1
    have h3 : (W.probe : Rat) / (R + 1) * (R + 3) * (R + 1) = W.probe * (R + 3) := by grind
    rw [← Rat.natCast_le_natCast, peak_le_iff, h2]
    simp only [Rat.natCast_mul, Rat.natCast_add]
    constructor
    · rintro ⟨-, h⟩
      have := Rat.mul_le_mul_of_nonneg_right h (c := (R : Rat) + 1) (by grind)
      grind
    · intro h
      refine ⟨Rat.le_refl, Rat.le_of_mul_le_mul_right (c := (R : Rat) + 1) ?_ (by grind)⟩
      grind
  rw [← key]
  constructor
  · exact fun h => peak_le_of_guarantees hq hF hB hR (by omega) h
  · exact fun h => (deficit_worstRatio hq hF hB hD hR).1.mono (ratio_mono hq h)

/-- The minimax value. The floor binds every causal controller whose cooldowns last at most `R`
steps, and the deficit counter with entry `D - 1` is such a controller and reaches it. -/
theorem minimax_value (hq : 0 < W.q) (hP : 0 < W.probe) (hPF : W.probe ≤ W.fast)
    (hB : 1 ≤ W.probeWidth) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hF : W.fast * (R + 1) ≤ W.q * (R + 1) + 2 * W.probe) :
    (∀ (σ : Type u) (M : Machine σ), M.OverheadAtLeast W.probe → M.CooldownAtMost R →
      ∀ r, M.Guarantees W.q r → floorRatio W.q W.probe R ≤ r) ∧
    (deficit W D R (D - 1)).OverheadAtLeast W.probe ∧
    (deficit W D R (D - 1)).CooldownAtMost R ∧
    (deficit W D R (D - 1)).WorstRatio W.q (floorRatio W.q W.probe R) := by
  have h1 := deficit_overheadAtLeast (W := W) (D := D) (R := R) (e := D - 1) hPF
    (Nat.le_refl W.probe)
  have h2 := deficit_cooldownAtMost (W := W) (D := D) (R := R) (e := D - 1) hR (by omega)
  exact ⟨fun _ M hm hc _ h => M.floor_le hq hm hc h, h1, h2,
    (deficit_reaches_floor_iff hq (by omega) hB hD hR).2 hF, fun _ h => floor_le _ hq h1 h2 h⟩

/-! ## Good streams and bursts -/

/-- A burst of `b` zero outcomes from the start stays in fast mode while `b * fast < D`. -/
theorem tolerates_burst (b : Nat) (h : b * W.fast < D) :
    (deficit W D R e).run (deficit W D R e).start (List.replicate b 0) =
      .active (b * W.fast) := by
  induction b with
  | zero => simp [deficit]
  | succ b ih =>
    rw [Nat.succ_mul] at h
    rw [← List.replicate_append_replicate, run_append, ih (by omega), Nat.succ_mul]
    simp only [List.replicate_succ, List.replicate_zero, run_cons, run_nil, deficit, Nat.zero_min,
      Nat.mul_zero, Nat.add_zero, Nat.sub_zero, h, ite_true]

/-- An outcome that pays for its fast step and gives a good probe. -/
def Good (W : Weights) (a : Nat) : Prop :=
  W.fast ≤ W.q * min a W.fastWidth ∧ 1 ≤ min a W.probeWidth

theorem good_stays (w : List Nat) (hw : ∀ a ∈ w, Good W a) : ∀ d, d < D →
    ∃ d', d' ≤ d ∧ (deficit W D R e).run (.active d) w = .active d' := by
  induction w with
  | nil => intro d _; exact ⟨d, Nat.le_refl _, rfl⟩
  | cons a w ih =>
    intro d hd
    have h1 := (hw a (by simp)).1
    have h2 : d + W.fast < D + W.q * min a W.fastWidth := by omega
    obtain ⟨d', h3, h4⟩ := ih (fun b hb => hw b (by simp [hb]))
      (d + W.fast - W.q * min a W.fastWidth) (by omega)
    refine ⟨d', by omega, ?_⟩
    rw [run_cons]
    simp only [deficit, h2, ite_true]
    exact h4

/-- After any history, `R + 1` good outcomes bring the controller back to fast mode, and good
outcomes keep it there. -/
theorem good_recovers (he : e < D) (w : List Nat) (hw : ∀ a ∈ w, Good W a) :
    ∀ s, Valid D R s → R < w.length → ∃ d, d < D ∧ (deficit W D R e).run s w = .active d := by
  have probe : ∀ w : List Nat, (∀ a ∈ w, Good W a) → 0 < w.length →
      ∃ d, d < D ∧ (deficit W D R e).run .probe w = .active d := by
    intro w hw hl
    cases w with
    | nil => simp at hl
    | cons a w =>
      have h1 := (hw a (by simp)).2
      have h2 : ¬ min a W.probeWidth = 0 := by omega
      obtain ⟨d', h3, h4⟩ := good_stays (W := W) (R := R) (e := e) w
        (fun b hb => hw b (by simp [hb])) e he
      refine ⟨d', by omega, ?_⟩
      rw [run_cons]
      simp only [deficit, h2, ite_false]
      exact h4
  have cool : ∀ w : List Nat, (∀ a ∈ w, Good W a) → ∀ r, r < R → R < r + w.length →
      ∃ d, d < D ∧ (deficit W D R e).run (.cool r) w = .active d := by
    intro w
    induction w with
    | nil => intro _ r _ hl; simp at hl; omega
    | cons a w ih =>
      intro hw r hr hl
      simp only [List.length_cons] at hl
      rw [run_cons]
      show ∃ d, d < D ∧ (deficit W D R e).run (coolNext R r) w = .active d
      unfold coolNext
      split
      · exact ih (fun b hb => hw b (by simp [hb])) _ (by assumption) (by omega)
      · exact probe w (fun b hb => hw b (by simp [hb])) (by omega)
  intro s hs hl
  cases s with
  | active d =>
    obtain ⟨d', h1, h2⟩ := good_stays (W := W) (R := R) (e := e) w hw d hs
    exact ⟨d', Nat.lt_of_le_of_lt h1 hs, h2⟩
  | cool r => exact cool w hw r hs (by omega)
  | probe => exact probe w hw (by omega)

end DeficitCredit
