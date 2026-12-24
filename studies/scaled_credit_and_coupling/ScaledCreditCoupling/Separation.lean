import ScaledCreditCoupling.MultiWidthCredit

/-!
# Exact worst cases of simpler rules, and two exact failures

All values are at `q = 4`, `E = 0`, `A = 1` unless stated: a step of width `k` costs `1 + k / 4`.
-/

namespace ScaledCreditCoupling

/-! ## A constant width -/

/-- Always play width `k`. -/
def constant (k : Nat) : Player Unit := ⟨(), fun _ => k, fun _ _ => ()⟩

theorem constant_worstRatio {E A q k : Nat} (hq : 0 < q) (hk : 1 ≤ k) :
    ((constant k).game E A).WorstRatio q (1 + ((E + A * k : Nat) : Rat) / q) := by
  have hm : (0 : Rat) ≤ ((E + A * k : Nat) : Rat) := Rat.natCast_nonneg
  have hq' : (0 : Rat) ≤ q := Rat.natCast_nonneg
  refine Game.worstRatio_of _ hq ?_ fun lam h => ?_
  · refine Game.Potential.guarantees (Inv := fun _ => True) (phi := fun _ => 0) hq
      ⟨fun _ _ _ _ => trivial, fun s a _ _ => ?_⟩ trivial (B := 0) fun _ _ => Rat.le_refl
    simp only [Game.stepReduced, Player.game, constant, Setup.overhead_pos hk, Rat.natCast_add a]
    have h1 : (0 : Rat) ≤ (q + ((E + A * k : Nat) : Rat)) * a :=
      Rat.mul_nonneg (by grind) Rat.natCast_nonneg
    grind
  · have := Game.loop_nonpos _ hq h (s := ()) [] trivial rfl (c := [0]) ⟨Nat.zero_le _, trivial⟩ rfl
    simp only [Game.reduced, Game.ticks, Game.gains, Player.game, constant,
      Setup.overhead_pos hk, Nat.add_zero, Rat.natCast_add q] at this
    grind

/-! ## A streak counter -/

/-- Play width `K`. After `L` outcomes `0` in a row take `R` safe steps. Any other outcome resets
the count. -/
def streak (K L R : Nat) : Player Phase where
  start := .active 0
  width s := match s with
    | .active _ => K
    | .cool _ => 0
  next s a := match s with
    | .active s => if a = 0 then (if s + 1 < L then .active (s + 1) else .cool 0) else .active 0
    | .cool r => if r + 1 < R then .cool (r + 1) else .active 0

section
variable {E A q K L R : Nat}

/-- An upper bound for the streak counter, for every rate `lam` that satisfies the two loop
conditions. -/
theorem streak_guarantees (hq : 0 < q) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R) {lam : Rat}
    (h0 : 0 ≤ lam) (hF : lam ≤ ((E + A * K : Nat) : Rat))
    (h1 : (L : Rat) * ((E + A * K : Nat) : Rat) ≤ lam * (L + R))
    (h2 : (L : Rat) * ((E + A * K : Nat) : Rat) - q ≤ lam * (L + 1)) :
    ((streak K L R).game E A).Guarantees q (1 + lam / q) := by
  have hq0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have hL0 : (0 : Rat) ≤ L := Rat.natCast_nonneg
  generalize hm : ((E + A * K : Nat) : Rat) = m at *
  have hmon : ∀ x y : Nat, x ≤ y → (x : Rat) * (m - lam) ≤ y * (m - lam) := fun x y hxy =>
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hxy) (by grind)
  refine Game.Potential.guarantees
    (Inv := fun s => match s with | .active s => s < L | .cool r => r < R)
    (phi := fun s => match s with
      | .active s => (s : Rat) * (m - lam)
      | .cool r => (L : Rat) * (m - lam) - r * lam)
    hq ⟨fun s a hs _ => ?_, fun s a hs ha => ?_⟩ hL (B := (L : Rat) * (m - lam)) fun s hs => ?_
  · cases s with
    | active s =>
      simp only [Player.game, streak] at hs ⊢
      by_cases h3 : a = 0 <;> by_cases h4 : s + 1 < L <;>
        simp only [h3, h4, ite_true, ite_false] <;> omega
    | cool r =>
      simp only [Player.game, streak] at hs ⊢
      by_cases h4 : r + 1 < R <;> simp only [h4, ite_true, ite_false] <;> omega
  · cases s with
    | active s =>
      simp only [Game.stepReduced, Player.game, streak, Setup.overhead_pos hK, hm] at hs ⊢
      by_cases h3 : a = 0
      · subst h3
        by_cases h4 : s + 1 < L
        · simp only [h4, ite_true, Rat.natCast_add]; grind
        · have h5 : L = s + 1 := by omega
          subst h5
          simp only [h4, ite_true, ite_false, Rat.natCast_add]; grind
      · have h4 := hmon (s + 1) L hs
        have h5 : (0 : Rat) ≤ ((q : Rat) + lam) * ((a - 1 : Nat) : Rat) :=
          Rat.mul_nonneg (by grind) Rat.natCast_nonneg
        have h6 : a = (a - 1) + 1 := by omega
        have h7 := congrArg (Nat.cast (R := Rat)) h6
        simp only [Rat.natCast_add] at h4 h7
        simp only [h3, ite_false, Rat.natCast_add, h7]
        grind
    | cool r =>
      have ha : a = 0 := Nat.le_zero.1 ha
      subst ha
      simp only [Game.stepReduced, Player.game, streak, overhead, ite_true] at hs ⊢
      by_cases h4 : r + 1 < R
      · simp only [h4, ite_true, Rat.natCast_add]; grind
      · have h5 : R = r + 1 := by omega
        subst h5
        simp only [h4, ite_false, Rat.natCast_add] at h1 ⊢; grind
  · cases s with
    | active s => exact hmon s L (Nat.le_of_lt hs)
    | cool r =>
      have : (0 : Rat) ≤ r * lam := Rat.mul_nonneg Rat.natCast_nonneg h0
      simp only; grind

theorem streak_fails (hK : 1 ≤ K) (n : Nat) : ∀ s, s + n < L →
    ((streak K L R).game E A).run (.active s) (List.replicate n 0) = .active (s + n) ∧
    ((streak K L R).game E A).ticks q (.active s) (List.replicate n 0) =
      n * (q + (E + A * K)) := by
  induction n with
  | zero => intro s _; exact ⟨rfl, by simp [Game.ticks]⟩
  | succ n ih =>
    intro s h
    have e : ((streak K L R).game E A).next (.active s) 0 = .active (s + 1) := by
      simp [Player.game, streak, show s + 1 < L by omega]
    obtain ⟨h1, h2⟩ := ih (s + 1) (by omega)
    rw [List.replicate_succ, Game.run_cons, Game.ticks, e, h1, h2]
    refine ⟨by congr 1; omega, ?_⟩
    have : ((streak K L R).game E A).over (.active s) 0 = E + A * K := Setup.overhead_pos hK
    rw [this, Nat.succ_mul]; omega

/-- **The bait.** The word `0^(L-1) 1` never lets the count reach `L`. No cooldown length `R`
helps: the ratio is at least `1 + (L F - q) / (q (L + 1))` with `F = E + A K`. -/
theorem streak_ge_bait (hq : 0 < q) (hK : 1 ≤ K) (hL : 1 ≤ L) {lam : Rat}
    (h : ((streak K L R).game E A).Guarantees q (1 + lam / q)) :
    (L : Rat) * ((E + A * K : Nat) : Rat) - q ≤ lam * (L + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  obtain ⟨h1, h2⟩ := streak_fails (E := E) (A := A) (q := q) (R := R) hK n 0
    (show 0 + n < n + 1 by omega)
  have h3 := Game.loop_nonpos _ hq h (s := .active 0) [] trivial rfl
    (c := List.replicate n 0 ++ [1])
    ((Game.path_append _ _ _ _).2 ⟨(streak K (n + 1) R).zeros_path E A n _,
      by rw [h1]; exact ⟨hK, trivial⟩⟩)
    (by rw [Game.run_append, h1]; rfl)
  rw [Game.reduced, Game.ticks_append, Game.gains_append, h1, h2, Player.zeros_gains] at h3
  have e1 : ((streak K (n + 1) R).game E A).ticks q (.active (0 + n)) [1] = q + (E + A * K) := by
    show q + overhead E A K + 0 = _
    rw [Setup.overhead_pos hK, Nat.add_zero]
  have e2 : ((streak K (n + 1) R).game E A).gains (.active (0 + n)) [1] = 2 := rfl
  rw [e1, e2, Rat.natCast_add _ (q + _), Rat.natCast_mul, Rat.natCast_add q,
    Rat.natCast_add n 2] at h3
  rw [Rat.natCast_add n 1]
  grind

end

/-- At `K = L = 4` the streak counter has worst case exactly `8/5`, for every `R >= 3`. -/
theorem streak_eight_fifths {R : Nat} (hR : 3 ≤ R) :
    ((streak 4 4 R).game 0 1).WorstRatio 4 (8 / 5) := by
  have hR' : (3 : Rat) ≤ R := by exact_mod_cast hR
  have e : (8 / 5 : Rat) = 1 + (12 / 5) / ((4 : Nat) : Rat) := by decide +kernel
  rw [e]
  refine Game.worstRatio_of _ (by omega) (streak_guarantees (by omega) (by omega) (by omega)
    (by omega) (by grind) (by decide +kernel) ?_ (by decide +kernel)) fun lam h => ?_
  · show ((4 : Nat) : Rat) * ((4 : Nat) : Rat) ≤ _
    simp only [show ((4 : Nat) : Rat) = 4 from rfl]; grind
  · have := streak_ge_bait (by omega) (by omega) (by omega) h
    simp only [show ((4 : Nat) : Rat) = 4 from rfl]
      at this
    grind

/-- For `R = 1` and `R = 2` the streak counter is worse than `8/5`: the loop through the cooldown
costs `9/5` and `5/3`. -/
theorem streak_short_cooldown :
    ((streak 4 4 1).game 0 1).WorstRatio 4 (9 / 5) ∧
      ((streak 4 4 2).game 0 1).WorstRatio 4 (5 / 3) := by
  have e1 : (9 / 5 : Rat) = 1 + (16 / 5) / ((4 : Nat) : Rat) := by decide +kernel
  have e2 : (5 / 3 : Rat) = 1 + (8 / 3) / ((4 : Nat) : Rat) := by decide +kernel
  rw [e1, e2]
  constructor
  · refine Game.worstRatio_of _ (by omega) (streak_guarantees (by omega) (by omega) (by omega)
      (by omega) (by grind) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      fun lam h => ?_
    have := Game.loop_nonpos _ (by omega) h (s := .active 0) [] trivial rfl
      (c := List.replicate 5 0) (Player.zeros_path _ _ _ _ _) rfl
    have t : ((streak 4 4 1).game 0 1).ticks 4 (.active 0) (List.replicate 5 0) = 36 := rfl
    rw [Game.reduced, Player.zeros_gains, t] at this
    simp only [show ((36 : Nat) : Rat) = 36 from rfl, show ((4 : Nat) : Rat) = 4 from rfl,
      show ((5 : Nat) : Rat) = 5 from rfl] at this
    grind
  · refine Game.worstRatio_of _ (by omega) (streak_guarantees (by omega) (by omega) (by omega)
      (by omega) (by grind) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      fun lam h => ?_
    have := Game.loop_nonpos _ (by omega) h (s := .active 0) [] trivial rfl
      (c := List.replicate 6 0) (Player.zeros_path _ _ _ _ _) rfl
    have t : ((streak 4 4 2).game 0 1).ticks 4 (.active 0) (List.replicate 6 0) = 40 := rfl
    rw [Game.reduced, Player.zeros_gains, t] at this
    simp only [show ((40 : Nat) : Rat) = 40 from rfl, show ((4 : Nat) : Rat) = 4 from rfl,
      show ((6 : Nat) : Rat) = 6 from rfl] at this
    grind

/-! ## Additive increase and decrease of the width -/

/-- Widths `1` to `4`. An outcome `0` lowers the width by one, or starts `R` safe steps from width
`1`. Any other outcome raises it by one, up to `4`. -/
def stepwise (R : Nat) : Player Phase where
  start := .active 1
  width s := match s with
    | .active k => k
    | .cool _ => 0
  next s a := match s with
    | .active k => if a = 0 then (if k ≤ 1 then .cool 0 else .active (k - 1))
        else .active (min 4 (k + 1))
    | .cool r => if r + 1 < R then .cool (r + 1) else .active 1

/-- Its potential on active states. -/
def stepwiseTable (k : Nat) : Int :=
  if k = 4 then 0 else if k = 3 then 3 else if k = 2 then 5 else 6

theorem stepwise_check : ∀ k : Fin 5, 1 ≤ k.val → ∀ a : Fin 5, a.val ≤ k.val →
    (4 : Int) + k.val - 5 * (a.val + 1) ≤
      (if a.val = 0 then (if k.val ≤ 1 then 6 else stepwiseTable (k.val - 1))
        else stepwiseTable (min 4 (k.val + 1))) - stepwiseTable k.val := by decide

/-- The worst case is exactly `5/4` for every `R >= 1`. The loop is width `4` with outcome `0`,
then width `3` with outcome `1`. -/
theorem stepwise_worstRatio {R : Nat} (hR : 1 ≤ R) :
    ((stepwise R).game 0 1).WorstRatio 4 (5 / 4) := by
  have e : (5 / 4 : Rat) = 1 + 1 / ((4 : Nat) : Rat) := by decide +kernel
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [e]
  refine Game.worstRatio_of _ (by omega) ?_ fun lam h => ?_
  · refine Game.Potential.guarantees
      (Inv := fun s => match s with | .active k => 1 ≤ k ∧ k ≤ 4 | .cool r => r < R)
      (phi := fun s => match s with
        | .active k => (stepwiseTable k : Rat)
        | .cool r => 6 - (r : Rat))
      (by omega) ⟨fun s a hs _ => ?_, fun s a hs ha => ?_⟩ (show 1 ≤ 1 ∧ 1 ≤ 4 by omega) (B := 6)
      fun s hs => ?_
    · cases s with
      | active k =>
        simp only [Player.game, stepwise] at hs ⊢
        by_cases h3 : a = 0 <;> by_cases h4 : k ≤ 1 <;>
          simp only [h3, h4, ite_true, ite_false] <;> omega
      | cool r =>
        simp only [Player.game, stepwise] at hs ⊢
        by_cases h4 : r + 1 < R <;> simp only [h4, ite_true, ite_false] <;> omega
    · cases s with
      | active k =>
        have hs' : 1 ≤ k ∧ k ≤ 4 := hs
        have ha' : a ≤ k := ha
        have h1 := stepwise_check ⟨k, by omega⟩ hs'.1 ⟨a, by omega⟩ ha'
        have h2 := Rat.intCast_le_intCast.2 h1
        simp only [Game.stepReduced, Player.game, stepwise, Setup.overhead_pos hs'.1]
        have h3 : (((0 + 1 * k : Nat)) : Rat) = k := by rw [Nat.zero_add, Nat.one_mul]
        have h4 : (((4 : Int) + k - 5 * (a + 1) : Int) : Rat) = 4 + (k : Rat) - 5 * (a + 1) := by
          simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
          rfl
        dsimp only at h2
        rw [h4] at h2
        rw [h3, e4, Rat.natCast_add]
        by_cases h5 : a = 0 <;> by_cases h6 : k ≤ 1 <;>
          simp only [h5, h6, ite_true, ite_false, Rat.intCast_sub] at h2 ⊢ <;>
          simp only [show ((6 : Int) : Rat) = 6 from rfl, show ((0 : Nat) : Rat) = 0 from rfl,
            show ((1 : Nat) : Rat) = 1 from rfl] at h2 ⊢ <;> grind
      | cool r =>
        have ha' : a = 0 := Nat.le_zero.1 ha
        subst ha'
        have hs' : r < R := hs
        simp only [Game.stepReduced, Player.game, stepwise, overhead, ite_true, e4]
        by_cases h4 : r + 1 < R
        · simp only [h4, ite_true, Rat.natCast_add]; grind
        · have h5 : (0 : Rat) ≤ r := Rat.natCast_nonneg
          simp only [h4, ite_false, Rat.natCast_add]
          rw [show ((stepwiseTable 1 : Int) : Rat) = 6 from rfl]
          grind
    · cases s with
      | active k =>
        have h1 : stepwiseTable k ≤ 6 := by
          unfold stepwiseTable
          split <;> (try split) <;> (try split) <;> omega
        exact Rat.intCast_le_intCast.2 h1
      | cool r =>
        have : (0 : Rat) ≤ r := Rat.natCast_nonneg
        simp only; grind
  · have h1 := Game.loop_nonpos _ (by omega) h (s := .active 4) [1, 1, 1]
      (by simp [Game.Path, Player.game, stepwise]) rfl (c := [0, 1])
      (by simp [Game.Path, Player.game, stepwise]) rfl
    have t : ((stepwise R).game 0 1).ticks 4 (.active 4) [0, 1] = 15 := rfl
    have g : ((stepwise R).game 0 1).gains (.active 4) [0, 1] = 3 := rfl
    rw [Game.reduced, t, g] at h1
    simp only [show ((15 : Nat) : Rat) = 15 from rfl, show ((3 : Nat) : Rat) = 3 from rfl, e4] at h1
    grind

/-! ## The debt counter: fixed width, envelope, and envelope exceeded by one -/

/-- `q = 4`, `E = 0`, `A = 1`, least width `1`, cooldown `R` and ceiling `D`. -/
def std (R D : Nat) : Setup := ⟨0, 1, 4, R, D, 1⟩

theorem std_ok {R D : Nat} (hR : 1 ≤ R) (hD : 1 ≤ D) : (std R D).Ok :=
  ⟨Nat.one_pos, by show 0 < 4; omega, hR, hD, Nat.le_refl _⟩

/-- The debt counter with fixed width `4` has worst case exactly `10/9`. -/
theorem fixed_four {D : Nat} (hD : 1 ≤ D) :
    ({std 8 D with low := 4}.game fun _ => 4).WorstRatio 4 (10 / 9) := by
  have h := Setup.fixed_worstRatio (std_ok (R := 8) (D := D) (by omega) hD) (k := 4) (by omega)
  have e : (std 8 D).ratioAt 4 = 10 / 9 := by
    show 1 + ((0 + 1 * 4 : Nat) : Rat) / (((4 : Nat) : Rat) * (((8 : Nat) : Rat) + 1)) = _
    decide +kernel
  rwa [e] at h

/-- Under the envelope the worst case is exactly `37/36`, for every ceiling `D` and every greatest
width. -/
theorem safe_std {D high : Nat} (hD : 1 ≤ D) (hh : 1 ≤ high) :
    ((std 8 D).game ((std 8 D).safeCap high)).WorstRatio 4 (37 / 36) := by
  have h := Setup.safe_worstRatio (std_ok (R := 8) (D := D) (by omega) hD) (high := high) hh
  have e : (std 8 D).ratioAt (std 8 D).low = 37 / 36 := by
    show 1 + ((0 + 1 * 1 : Nat) : Rat) / (((4 : Nat) : Rat) * (((8 : Nat) : Rat) + 1)) = _
    decide +kernel
  rwa [e] at h

/-- The envelope for `D = 12` and greatest width `4`, except that width `5` is allowed at debt
`8`, where the envelope allows `4`. -/
def breachCap (d : Nat) : Nat := if d = 8 then 5 else (std 8 12).safeCap 4 d

/-- Eleven times a potential for the rate `2/11`. -/
def breachTable (d : Nat) : Int :=
  [0, 9, 20, 31, 42, 51, 62, 73, 84, 93, 104, 121].getD d 0

def breachPhi : Phase → Int
  | .active d => breachTable d
  | .cool r => 137 - 2 * r

theorem breach_check_active : ∀ d : Fin 12, ∀ k : Fin 6, ∀ a : Fin 6,
    1 ≤ k.val → k.val ≤ breachCap d.val → a.val ≤ k.val →
      (44 : Int) + 11 * k.val - 46 * (a.val + 1) ≤
        breachPhi ((std 8 12).settle d.val k.val a.val) - breachTable d.val := by decide

theorem breach_check_cool : ∀ r : Fin 8,
    (-2 : Int) ≤ breachPhi ((std 8 12).coolNext r.val) - breachPhi (.cool r.val) := by decide

theorem breach_cap_le : ∀ d : Fin 12, breachCap d.val ≤ 5 := by decide

theorem breach_phi_le (s : Phase) (hs : (std 8 12).Valid s) : breachPhi s ≤ 137 := by
  have h : ∀ d : Fin 12, breachTable d.val ≤ 137 := by decide
  cases s with
  | active d => exact h ⟨d, hs⟩
  | cool r => simp only [breachPhi]; omega

/-- **One unit above the envelope at one debt level breaks the floor.** The worst case rises from
`37/36` to exactly `23/22`. -/
theorem breach_worstRatio : ((std 8 12).game breachCap).WorstRatio 4 (23 / 22) := by
  have hok := std_ok (R := 8) (D := 12) (by omega) (by omega)
  have e : (23 / 22 : Rat) = 1 + (2 / 11) / ((4 : Nat) : Rat) := by decide +kernel
  rw [e]
  refine Game.worstRatio_of _ (by omega) ?_ fun lam h => ?_
  · refine Game.Potential.guarantees (Inv := (std 8 12).Valid)
      (phi := fun s => (breachPhi s : Rat) / 11) (by omega)
      ⟨fun s m _ _ => Setup.valid_next hok s m, fun s m hs hm => ?_⟩
      (show 0 < 12 by omega) (B := 137 / 11) fun s hs => ?_
    · obtain ⟨k, a⟩ := m
      cases s with
      | active d =>
        obtain ⟨h1, h2, h3⟩ := hm
        have h1 : 1 ≤ k := h1
        have h2 : k ≤ breachCap d := h2
        have h3 : a ≤ k := h3
        have hd : d < 12 := hs
        have h4 : breachCap d ≤ 5 := breach_cap_le ⟨d, hd⟩
        have h5 := breach_check_active ⟨d, hd⟩ ⟨k, by omega⟩ ⟨a, by omega⟩ h1 h2 h3
        have h6 := Rat.intCast_le_intCast.2 h5
        have h7 : (((44 : Int) + 11 * k - 46 * (a + 1) : Int) : Rat) =
            44 + 11 * (k : Rat) - 46 * (a + 1) := by
          simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
          rfl
        dsimp only at h6
        rw [h7, Rat.intCast_sub] at h6
        have h8 : ((std 8 12).game breachCap).over (.active d) (k, a) = k := by
          show overhead 0 1 k = k
          rw [Setup.overhead_pos h1]; omega
        have h9 : ((std 8 12).game breachCap).gain (.active d) (k, a) = a + 1 := rfl
        have h10 : ((std 8 12).game breachCap).next (.active d) (k, a) =
          (std 8 12).settle d k a := rfl
        rw [Game.stepReduced, h8, h9, h10, Rat.natCast_add, show ((4 : Nat) : Rat) = 4 from rfl,
          show ((1 : Nat) : Rat) = 1 from rfl]
        simp only [show breachPhi (.active d) = breachTable d from rfl]
        grind
      | cool r =>
        cases hm
        have h5 := Rat.intCast_le_intCast.2 (breach_check_cool ⟨r, hs⟩)
        rw [Rat.intCast_sub] at h5
        have h8 : ((std 8 12).game breachCap).over (.cool r) (0, 0) = 0 := rfl
        have h9 : ((std 8 12).game breachCap).gain (.cool r) (0, 0) = 1 := rfl
        have h10 : ((std 8 12).game breachCap).next (.cool r) (0, 0) = (std 8 12).coolNext r := rfl
        rw [Game.stepReduced, h8, h9, h10]
        simp only [show ((4 : Nat) : Rat) = 4 from rfl, show ((0 : Nat) : Rat) = 0 from rfl,
          show ((1 : Nat) : Rat) = 1 from rfl, show ((-2 : Int) : Rat) = -2 from rfl] at h5 ⊢
        grind
    · have := Rat.intCast_le_intCast.2 (breach_phi_le s hs)
      rw [show ((137 : Int) : Rat) = 137 from rfl] at this
      grind
  · have h1 := Game.loop_nonpos _ (by omega) h (s := .active 11) (List.replicate 11 (1, 0))
      (by simp [Game.Path, Setup.game, Setup.next, Setup.settle, breachCap, Setup.safeCap, std,
        List.replicate_succ]) (by decide)
      (c := [(1, 1), (5, 0)] ++ List.replicate 8 (0, 0))
      (by simp [Game.Path, Setup.game, Setup.next, Setup.settle, Setup.coolNext, breachCap,
        Setup.safeCap, std, List.replicate_succ]) (by decide)
    have t : ((std 8 12).game breachCap).ticks 4 (.active 11)
      ([(1, 1), (5, 0)] ++ List.replicate 8 (0, 0)) = 46 := by decide
    have g : ((std 8 12).game breachCap).gains (.active 11)
      ([(1, 1), (5, 0)] ++ List.replicate 8 (0, 0)) = 11 := by decide
    rw [Game.reduced, t, g] at h1
    simp only [show ((46 : Nat) : Rat) = 46 from rfl, show ((11 : Nat) : Rat) = 11 from rfl,
      show ((4 : Nat) : Rat) = 4 from rfl] at h1
    grind

/-- The six exact values in order. -/
theorem separation : (37 / 36 : Rat) < 23 / 22 ∧ (23 / 22 : Rat) < 10 / 9 ∧
    (10 / 9 : Rat) < 5 / 4 ∧ (5 / 4 : Rat) < 8 / 5 ∧ (8 / 5 : Rat) < 2 := by decide +kernel

/-- Width `4` played for ever has ratio `2`. -/
theorem constant_four : ((constant 4).game 0 1).WorstRatio 4 2 := by
  have h := constant_worstRatio (E := 0) (A := 1) (q := 4) (k := 4) (by omega) (by omega)
  have e : 1 + ((0 + 1 * 4 : Nat) : Rat) / ((4 : Nat) : Rat) = 2 := by decide +kernel
  rwa [e] at h

/-! ## Steep widths: `A = 5` -/

/-- `q = 4`, `E = 0`, `A = 5`, `R = 8`, `D = 15`, least width `1`. One unit of width costs more
than a safe step. -/
def steep : Setup := ⟨0, 5, 4, 8, 15, 1⟩

theorem steep_ok : steep.Ok := by constructor <;> decide

/-- A fixed width reaches the floor of a setup only if it is the least width. -/
theorem fixed_reaches_iff {S : Setup} (h : S.Ok) {k : Nat} (hk : S.low ≤ k) :
    ({S with low := k}.game fun _ => k).Guarantees S.q (S.ratioAt S.low) ↔ k = S.low := by
  have h1 := Setup.fixed_worstRatio h (k := k) (Nat.le_trans h.low_pos hk)
  constructor
  · intro h2
    have h3 := h1.2 _ h2
    apply Classical.byContradiction
    intro hn
    have := Setup.ratioAt_lt h (j := S.low) (k := k) (by omega)
    grind
  · rintro rfl
    exact h1.1

/-- The envelope with widths `1` to `3` has worst case exactly `41/36`. Fixed width `2` gives
`23/18`, fixed width `3` gives `17/12`, and neither guarantees `41/36`. -/
theorem steep_separation :
    (steep.game (steep.safeCap 3)).WorstRatio 4 (41 / 36) ∧
    ({steep with low := 2}.game fun _ => 2).WorstRatio 4 (23 / 18) ∧
    ({steep with low := 3}.game fun _ => 3).WorstRatio 4 (17 / 12) ∧
    ¬ ({steep with low := 2}.game fun _ => 2).Guarantees 4 (41 / 36) ∧
    ¬ ({steep with low := 3}.game fun _ => 3).Guarantees 4 (41 / 36) := by
  have e1 : steep.ratioAt steep.low = 41 / 36 := by decide +kernel
  have e2 : steep.ratioAt 2 = 23 / 18 := by decide +kernel
  have e3 : steep.ratioAt 3 = 17 / 12 := by decide +kernel
  have h1 := Setup.safe_worstRatio steep_ok (high := 3) (by decide)
  have h2 := Setup.fixed_worstRatio steep_ok (k := 2) (by omega)
  have h3 := Setup.fixed_worstRatio steep_ok (k := 3) (by omega)
  have h4 := mt (fixed_reaches_iff steep_ok (k := 2) (by decide)).1 (by decide)
  have h5 := mt (fixed_reaches_iff steep_ok (k := 3) (by decide)).1 (by decide)
  rw [e1] at h1 h4 h5
  rw [e2] at h2
  rw [e3] at h3
  exact ⟨h1, h2, h3, h4, h5⟩

end ScaledCreditCoupling
