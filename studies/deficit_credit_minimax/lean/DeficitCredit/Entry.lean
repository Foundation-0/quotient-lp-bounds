import DeficitCredit.Minimax

/-!
# Which entry deficits reach the floor

At the original weights (a fast step costs `7/4`, a probe `5/4`, a safe step `1`) entry `D - 1` is
not the only sharp choice. Entry `D - 2` always reaches the same floor. Entry `D - 3` does so
only for short cooldowns or for `D = 3`. Anything lower fails.
-/

namespace DeficitCredit

open Machine

/-- The original weights in quarter steps: fast steps cost `7/4` and add up to three units,
probes cost `5/4` and add up to one. -/
def std : Weights := ⟨4, 3, 3, 1, 1⟩

variable {D R e : Nat} {lam : Rat}

/-- Any entry within `(q - fast) + 2 lam` of `D - 1` reaches the same rate `lam`. -/
theorem slack_entry {W : Weights} (hq : 0 < W.q) (hR : 1 ≤ R) (he : e < D) (h0 : 0 ≤ lam)
    (h1 : (W.probe : Rat) ≤ lam * (R + 1))
    (h2 : (D : Rat) - 1 - e ≤ W.q - W.fast + 2 * lam) :
    (deficit W D R e).Guarantees W.q (1 + lam / W.q) :=
  ⟨_, deficit_cost_le hq hR he h0 h1 (by grind)⟩

/-- Ticks the adversary can still gain, with `j = D - d` left before the threshold. -/
def headroom (lam : Rat) (j : Nat) : Rat :=
  if j ≤ 1 then 3 - lam else if j = 2 then 3 else if j = 3 then 4 + lam else j + 1 + 3 * lam

theorem headroom_mono (h0 : 0 ≤ lam) {i j : Nat} (h : i ≤ j) :
    headroom lam i ≤ headroom lam j := by
  have h1 := Rat.natCast_le_natCast.2 h
  have h2 : 3 < j → ((4 : Nat) : Rat) ≤ j := fun h => Rat.natCast_le_natCast.2 h
  simp only [Rat.natCast_ofNat] at h2
  unfold headroom
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> first | omega | grind

/-- One zero outcome, `lam >= 1/5`. -/
theorem headroom_up (h1 : 1 ≤ 5 * lam) {j : Nat} (hj : 3 < j) :
    3 - lam + headroom lam (j - 3) ≤ headroom lam j := by
  have h2 : ((j - 3 : Nat) : Rat) + 3 = j := by
    have : j - 3 + 3 = j := by omega
    exact_mod_cast congrArg (Nat.cast (R := Rat)) this
  have h3 : ((4 : Nat) : Rat) ≤ j := Rat.natCast_le_natCast.2 hj
  simp only [Rat.natCast_ofNat] at h3
  have : j = 4 ∨ j = 5 ∨ j = 6 ∨ 6 < j := by omega
  rcases this with rfl | rfl | rfl | h4
  · simp [headroom]; grind
  · simp [headroom]; grind
  · simp [headroom]; grind
  · have a1 : ¬ j ≤ 1 := by omega
    have a2 : ¬ j = 2 := by omega
    have a3 : ¬ j = 3 := by omega
    have b1 : ¬ j - 3 ≤ 1 := by omega
    have b2 : ¬ j - 3 = 2 := by omega
    have b3 : ¬ j - 3 = 3 := by omega
    simp only [headroom, a1, a2, a3, b1, b2, b3, ite_false]; grind

/-- A positive outcome `a` moves the threshold `4 a - 3` further away. -/
theorem headroom_down (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {j a : Nat} (hj : 1 ≤ j) (ha : 1 ≤ a) :
    3 - 4 * (a : Rat) - lam * (a + 1) + headroom lam (j + (4 * a - 3)) ≤ headroom lam j := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have e1 : j + (4 * (b + 1) - 3) = j + 4 * b + 1 := by omega
  have hb : (0 : Rat) ≤ b := Rat.natCast_nonneg
  have hbl := Rat.mul_nonneg h0 hb
  rw [e1]
  have far : 3 < j + 4 * b + 1 → headroom lam (j + 4 * b + 1) = j + 4 * b + 2 + 3 * lam := by
    intro h
    have a1 : ¬ j + 4 * b + 1 ≤ 1 := by omega
    have a2 : ¬ j + 4 * b + 1 = 2 := by omega
    have a3 : ¬ j + 4 * b + 1 = 3 := by omega
    simp only [headroom, a1, a2, a3, ite_false, Rat.natCast_add, Rat.natCast_mul,
      Rat.natCast_ofNat]
    grind
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ 3 < j := by omega
  rcases this with rfl | rfl | rfl | h2
  · by_cases h3 : b = 0
    · subst h3; simp [headroom]; grind
    · have hb' : ((1 : Nat) : Rat) ≤ b := Rat.natCast_le_natCast.2 (by omega)
      have := Rat.mul_le_mul_of_nonneg_left hb' h0
      rw [far (by omega)]; simp [headroom] at *; grind
  · by_cases h3 : b = 0
    · subst h3; simp [headroom]; grind
    · have hb' : ((1 : Nat) : Rat) ≤ b := Rat.natCast_le_natCast.2 (by omega)
      have := Rat.mul_le_mul_of_nonneg_left hb' h0
      rw [far (by omega)]; simp [headroom] at *; grind
  · rw [far (by omega)]; simp [headroom]; grind
  · have a1 : ¬ j ≤ 1 := by omega
    have a2 : ¬ j = 2 := by omega
    have a3 : ¬ j = 3 := by omega
    rw [far (by omega)]; simp only [headroom, a1, a2, a3, ite_false, Rat.natCast_add]; grind

/-- A potential built from a headroom function. -/
def psi (D R : Nat) (lam : Rat) (V : Nat → Rat) : St → Rat
  | .active d => -V (D - d)
  | .cool r => -(lam * r)
  | .probe => -(lam * R)

theorem reduced_active_std (d a : Nat) : (deficit std D R e).stepReduced 4 lam (.active d) a =
    7 - (4 + lam) * ((min a 3 : Nat) + 1) := by
  show (((4 + 3 : Nat) : Rat)) - ((4 : Nat) + lam) * ((min a 3 + 1 : Nat) : Rat) = _
  simp only [Rat.natCast_add, Rat.natCast_ofNat]; grind

theorem reduced_probe_std (a : Nat) : (deficit std D R e).stepReduced 4 lam .probe a =
    5 - (4 + lam) * ((min a 1 : Nat) + 1) := by
  show (((4 + 1 : Nat) : Rat)) - ((4 : Nat) + lam) * ((min a 1 + 1 : Nat) : Rat) = _
  simp only [Rat.natCast_add, Rat.natCast_ofNat]; grind

/-- Conditions on `V` make `psi` a potential and give the rate `lam`. -/
theorem guarantees_of_headroom {V : Nat → Rat} (hR : 1 ≤ R) (he : e < D) (h0 : 0 ≤ lam)
    (hP : (1 : Rat) ≤ lam * (R + 1))
    (hpos : ∀ j, 0 ≤ V j)
    (hhit : ∀ j, 1 ≤ j → 3 - lam ≤ V j)
    (hup : ∀ j, j ≤ D → 3 < j → 3 - lam + V (j - 3) ≤ V j)
    (hdown : ∀ j a : Nat, j ≤ D → 1 ≤ j → 1 ≤ a →
      3 - 4 * (a : Rat) - lam * (a + 1) + V (min D (j + (4 * a - 3))) ≤ V j)
    (hprobe : V (D - e) ≤ 3 + 2 * lam + lam * R) :
    (deficit std D R e).Guarantees 4 (1 + lam / (4 : Nat)) := by
  have hp : (deficit std D R e).Potential 4 lam (Valid D R) (psi D R lam V) := by
    refine ⟨valid_next hR he, fun s a hs => ?_⟩
    cases s with
    | active d =>
      simp only [Valid] at hs
      have hn : (deficit std D R e).next (.active d) a =
          if d + 3 < D + 4 * min a 3 then .active (d + 3 - 4 * min a 3) else .cool 0 := rfl
      rw [hn, reduced_active_std]
      generalize min a 3 = b
      by_cases hb : b = 0
      · subst hb
        by_cases h : 3 < D - d
        · have h1 : d + 3 < D + 4 * 0 := by omega
          have h2 := hup (D - d) (by omega) h
          have h3 : D - (d + 3 - 4 * 0) = D - d - 3 := by omega
          rw [ite_eq_left h1]; simp only [psi, h3]
          grind
        · have h1 : ¬ d + 3 < D + 4 * 0 := by omega
          have h2 := hhit (D - d) (by omega)
          rw [ite_eq_right h1]; simp only [psi]
          grind
      · have h1 : d + 3 < D + 4 * b := by omega
        have h2 := hdown (D - d) b (by omega) (by omega) (by omega)
        have h3 : D - (d + 3 - 4 * b) = min D (D - d + (4 * b - 3)) := by omega
        rw [ite_eq_left h1]; simp only [psi, h3]
        grind
    | cool r =>
      simp only [Valid] at hs
      simp only [stepReduced, deficit, modeOf, Mode.over, Mode.gain, coolNext]
      split
      · simp only [psi, Rat.natCast_add]; grind
      · have h3 : r + 1 = R := by omega
        subst h3
        simp only [psi, Rat.natCast_add]; grind
    | probe =>
      have hn : (deficit std D R e).next .probe a =
          if min a 1 = 0 then .cool 0 else .active e := rfl
      rw [hn, reduced_probe_std]
      have : min a 1 = 0 ∨ min a 1 = 1 := by omega
      rcases this with h | h
      · rw [h, ite_eq_left rfl]; simp only [psi]; grind
      · rw [h, ite_eq_right (by decide)]; simp only [psi]; grind
  refine ⟨_, hp.cost_le (by omega) (B := 0) (valid_start he) fun s _ => ?_⟩
  cases s with
  | active d => have := hpos (D - d); simp only [psi]; grind
  | cool r => have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := r)); simp only [psi]; grind
  | probe => have := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := R)); simp only [psi]; grind

theorem floor_std (R : Nat) :
    floorRatio 4 1 R = 1 + (1 / ((R : Rat) + 1)) / (4 : Nat) := by simp [floorRatio]

/-- Exact list of sharp entries at the original weights. -/
theorem sharp_entry_iff (hR : 1 ≤ R) (he : e < D) :
    (deficit std D R e).Guarantees 4 (floorRatio 4 1 R) ↔
      D ≤ e + 2 ∨ (D = e + 3 ∧ (D = 3 ∨ R ≤ 4)) := by
  have hR' : ((1 : Nat) : Rat) ≤ R := Rat.natCast_le_natCast.2 hR
  simp only [Rat.natCast_ofNat] at hR'
  have hl : 1 / ((R : Rat) + 1) * (R + 1) = 1 := Rat.div_mul_cancel (by grind)
  have h0 : 0 ≤ 1 / ((R : Rat) + 1) := by rw [le_div_iff_mul_le (by grind)]; grind
  have h1 : 1 / ((R : Rat) + 1) ≤ 1 := by rw [div_le_iff_le_mul (by grind)]; grind
  rw [floor_std]
  generalize 1 / ((R : Rat) + 1) = lam at *
  constructor
  · intro h
    have hc := reaches_cool (W := std) (R := R) (e := e) (by decide) (show 1 ≤ D by omega)
    by_cases h2 : D ≤ e + 2
    · exact Or.inl h2
    refine Or.inr ?_
    by_cases h3 : D = e + 3
    · refine ⟨h3, ?_⟩
      by_cases h4 : D = 3
      · exact Or.inl h4
      refine Or.inr ?_
      -- one good outcome, then two zero outcomes
      have hw := cool_walk (M := deficit std D R e) (lam := lam) (fun _ => rfl)
        (fun _ _ => rfl) 4 (List.replicate R 0) 0 (by simp; omega) (by simp)
      have e0 : (deficit std D R e).next .probe 1 = .active e := rfl
      have e1 : (deficit std D R e).next (.active e) 1 = .active (e - 1) := by
        have : e + 3 < D + 4 * 1 := by omega
        show (if e + 3 < D + 4 * 1 then _ else _) = _
        simp only [this, ite_true]; congr 1
      have e2 : (deficit std D R e).next (.active (e - 1)) 0 = .active (e + 2) := by
        have : e - 1 + 3 < D + 4 * 0 := by omega
        show (if e - 1 + 3 < D + 4 * 0 then _ else _) = _
        simp only [this, ite_true]; congr 1; show e - 1 + 3 - 4 * 0 = _; omega
      have e3 : (deficit std D R e).next (.active (e + 2)) 0 = .cool 0 := by
        have : ¬ e + 2 + 3 < D + 4 * 0 := by omega
        show (if e + 2 + 3 < D + 4 * 0 then _ else _) = _
        simp only [this, ite_false]
      have hloop : (deficit std D R e).run (.cool 0) (List.replicate R 0 ++ [1, 1, 0, 0]) =
          .cool 0 := by
        rw [run_append, hw.1]; simp only [run_cons, run_nil, e0, e1, e2, e3]
      have h5 := loop_nonpos _ (by decide) h _ hc hloop
      rw [reduced_append, hw.1, hw.2] at h5
      simp only [reduced_cons, reduced_nil, e0, e1, e2, e3, List.length_replicate] at h5
      have g2 : 2 ≤ lam * (R + 6) := by
        simp only [reduced_active_std, reduced_probe_std] at h5
        simp at h5
        grind
      have g3 : ¬ ((5 : Nat) : Rat) ≤ R := by
        intro g
        simp only [Rat.natCast_ofNat] at g
        have := Rat.mul_le_mul_of_nonneg_left g h0
        grind
      rw [Rat.natCast_le_natCast] at g3
      omega
    · exfalso
      -- at least two zero outcomes before the threshold
      obtain ⟨n1, n2⟩ := drought_length (W := std) (D := D) (by decide) he
      obtain ⟨r1, r2⟩ := reentryLoop_eq (W := std) (lam := lam) hR (by decide) _ n1 n2
      have r3 := loop_nonpos _ (by decide) h _ hc r1
      have h6 : 1 ≤ (D - 1 - e) / std.fast := by
        show 1 ≤ (D - 1 - e) / 3
        omega
      generalize (D - 1 - e) / std.fast = n at r3 r2 h6
      have r4 := r2 ▸ r3
      have h7 := Rat.natCast_le_natCast.2 h6
      simp only [std, Rat.natCast_ofNat] at r4 h7
      have h8 := Rat.mul_le_mul_of_nonneg_left h7 h0
      have h9 := Rat.mul_le_mul_of_nonneg_right h1 (c := (n : Rat) - 1) (by grind)
      have h10 := Rat.mul_le_mul_of_nonneg_left hR' h0
      grind
  · intro h
    have hj : ∀ j : Nat, 1 ≤ j → ((1 : Nat) : Rat) ≤ j := fun j hj => Rat.natCast_le_natCast.2 hj
    by_cases h2 : D ≤ e + 2
    · have h3 := Rat.natCast_le_natCast.2 h2
      simp only [Rat.natCast_add, Rat.natCast_ofNat] at h3
      exact slack_entry (W := std) (by decide) hR he h0
        (by simp only [std]; grind) (by simp only [std]; grind)
    · obtain ⟨h3, h4⟩ := h.resolve_left h2
      by_cases h5 : D = 3
      · refine guarantees_of_headroom (V := fun _ => 3 - lam) hR he h0 (by grind)
          (fun _ => by grind) (fun _ _ => Rat.le_refl)
          (fun j _ _ => by omega) (fun j a _ _ ha => ?_) (by grind)
        have := Rat.mul_le_mul_of_nonneg_left (hj a ha) h0
        have := hj a ha
        grind
      · have h6 : ((R : Nat) : Rat) ≤ (4 : Nat) :=
          Rat.natCast_le_natCast.2 (h4.resolve_left h5)
        have h7 := Rat.mul_le_mul_of_nonneg_left h6 h0
        refine guarantees_of_headroom (V := headroom lam) hR he h0 (by grind)
          (fun j => ?_) (fun j hj => ?_)
          (fun j _ hj => headroom_up (by grind) hj) (fun j a _ hj' ha => ?_) ?_
        · have : (0 : Rat) ≤ j := Rat.natCast_nonneg
          unfold headroom; grind
        · have : (0 : Rat) ≤ j := Rat.natCast_nonneg
          unfold headroom
          split
          · grind
          · split
            · grind
            · have := Rat.natCast_le_natCast.2 (show 3 ≤ j by omega)
              simp only [Rat.natCast_ofNat] at this
              grind
        · have := headroom_down h0 h1 hj' ha
          have := headroom_mono h0 (Nat.min_le_right D (j + (4 * a - 3)))
          grind
        · have : D - e = 3 := by omega
          rw [this]; simp [headroom]; grind

end DeficitCredit
