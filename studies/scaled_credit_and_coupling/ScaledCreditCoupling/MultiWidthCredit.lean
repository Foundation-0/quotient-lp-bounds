import ScaledCreditCoupling.Game

/-!
# A debt counter with a width envelope reaches the causal floor for all parameters

An active step of width `k` costs `q + E + A k` ticks and gains `a + 1` units, where the adversary
picks `a` between `0` and `k`. The debt `d` moves to `max 0 (d + E + A k - q a)`. When that value
reaches the ceiling `D`, the player takes `R` safe steps and returns with debt `D - 1`.

The envelope allows width `k` at debt `d` only if `d + A k <= D - 1 + A low`, where `low` is the
least active width. Under this rule every sequence has ratio at most
`1 + (E + A low) / (q (R + 1))`, and no causal player whose safe runs last at most `R` steps can
guarantee less.
-/

namespace ScaledCreditCoupling

/-- The parameters. `low` is the least active width. -/
structure Setup where
  E : Nat
  A : Nat
  q : Nat
  R : Nat
  D : Nat
  low : Nat

/-- The conditions used throughout. Nothing relates `E`, `A` and `q` to each other. -/
structure Setup.Ok (S : Setup) : Prop where
  A_pos : 0 < S.A
  q_pos : 0 < S.q
  R_pos : 1 ≤ S.R
  D_pos : 1 ≤ S.D
  low_pos : 1 ≤ S.low

/-- Active with debt `d`, or in safe step `r` of a cooldown. -/
inductive Phase where
  | active (d : Nat)
  | cool (r : Nat)
  deriving DecidableEq, Repr

namespace Setup

variable (S : Setup)

/-- The phase after an active step of width `k` with outcome `a`. -/
def settle (d k a : Nat) : Phase :=
  if d + S.E + S.A * k < S.D + S.q * a then .active (d + S.E + S.A * k - S.q * a) else .cool 0

/-- The phase after safe step `r`. -/
def coolNext (r : Nat) : Phase := if r + 1 < S.R then .cool (r + 1) else .active (S.D - 1)

/-- The next phase. In a cooldown the move is ignored. -/
def next : Phase → Nat × Nat → Phase
  | .active d, m => S.settle d m.1 m.2
  | .cool r, _ => S.coolNext r

/-- The game with width cap `cap d` at debt `d`. A move is a width and an outcome. The adversary
and any rule for choosing widths under the cap are both covered, since every legal sequence is. -/
def game (cap : Nat → Nat) : Game Phase (Nat × Nat) where
  start := .active 0
  legal s m := match s with
    | .active d => S.low ≤ m.1 ∧ m.1 ≤ cap d ∧ m.2 ≤ m.1
    | .cool _ => m = (0, 0)
  over _ m := overhead S.E S.A m.1
  gain _ m := m.2 + 1
  next := S.next

/-- The credit-safe envelope: `min high (low + (D - 1 - d) / A)`. -/
def safeCap (high d : Nat) : Nat := min high (S.low + (S.D - 1 - d) / S.A)

/-- The floor `1 + (E + A k) / (q (R + 1))` for least width `k`. -/
def ratioAt (k : Nat) : Rat := 1 + ((S.E + S.A * k : Nat) : Rat) / (S.q * (S.R + 1))

/-- The debt update in integers: `max 0 (d + E + A k - q a)`, or a cooldown from `D` on. -/
theorem settle_eq (d k a : Nat) :
    S.settle d k a =
      if (d + S.E + S.A * k - S.q * a : Int) < S.D then
        .active (max 0 (d + S.E + S.A * k - S.q * a : Int)).toNat
      else .cool 0 := by
  unfold settle
  have e1 : ((S.A * k : Nat) : Int) = S.A * k := by simp
  have e2 : ((S.q * a : Nat) : Int) = S.q * a := by simp
  rw [← e1, ← e2]
  generalize S.A * k = x
  generalize S.q * a = y
  split <;> split <;> first | omega | rfl | (congr 1; omega)

/-- The envelope is exactly the condition `d + A k <= D - 1 + A low`, together with `k <= high`. -/
theorem le_safeCap_iff (h : S.Ok) {high d k : Nat} (hd : d < S.D) :
    k ≤ S.safeCap high d ↔ k ≤ high ∧ d + S.A * k ≤ S.D - 1 + S.A * S.low := by
  unfold safeCap
  rw [Nat.le_min]
  refine and_congr_right fun _ => ?_
  by_cases hk : k ≤ S.low
  · have := Nat.mul_le_mul_left S.A hk
    exact ⟨fun _ => by omega, fun _ => Nat.le_trans hk (Nat.le_add_right _ _)⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hk)
    rw [Nat.add_le_add_iff_left, Nat.le_div_iff_mul_le h.A_pos, Nat.mul_add, Nat.mul_comm j]
    omega

theorem low_le_safeCap {high : Nat} (hh : S.low ≤ high) (d : Nat) : S.low ≤ S.safeCap high d :=
  Nat.le_min.2 ⟨hh, Nat.le_add_right _ _⟩

/-- With `D >= 1 + A (high - low)` the envelope allows the full width at debt `0`. -/
theorem safeCap_zero (h : S.Ok) {high : Nat} (hh : S.low ≤ high)
    (hD : 1 + S.A * (high - S.low) ≤ S.D) : S.safeCap high 0 = high := by
  have h1 : S.A * high = S.A * (high - S.low) + S.A * S.low := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 := (S.le_safeCap_iff h (high := high) (d := 0) (k := high) (by omega)).2
    ⟨Nat.le_refl _, by omega⟩
  have h3 : S.safeCap high 0 ≤ high := Nat.min_le_left _ _
  omega

/-! ## The potential -/

/-- Debts below `D` and cooldown steps below `R`. -/
def Valid : Phase → Prop
  | .active d => d < S.D
  | .cool r => r < S.R

/-- The potential: the debt itself, and `D - 1 + (R - r) lam` in safe step `r`. -/
def phi (lam : Rat) : Phase → Rat
  | .active d => d
  | .cool r => (S.D : Rat) - 1 + (S.R - r) * lam

variable {S}

theorem valid_settle (h : S.Ok) (d k a : Nat) : S.Valid (S.settle d k a) := by
  have := h.D_pos; have := h.R_pos
  unfold settle; split <;> simp only [Valid] <;> omega

theorem valid_coolNext (h : S.Ok) (r : Nat) : S.Valid (S.coolNext r) := by
  have := h.D_pos
  unfold coolNext; split <;> simp only [Valid] <;> omega

theorem valid_next (h : S.Ok) (s : Phase) (m : Nat × Nat) : S.Valid (S.next s m) := by
  cases s
  · exact valid_settle h _ _ _
  · exact valid_coolNext h _

/-- The step inequality for an active step. `slack` measures how far the width is above the
envelope. -/
theorem active_step (h : S.Ok) {lam : Rat} {slack d k a : Nat}
    (hl : lam * (S.R + 1) = ((S.E + S.A * S.low + slack : Nat) : Rat)) (h0 : 0 ≤ lam)
    (hk : d + S.A * k ≤ S.D - 1 + S.A * S.low + slack) :
    (S.q : Rat) + ((S.E + S.A * k : Nat) : Rat) - (S.q + lam) * ((a + 1 : Nat) : Rat) ≤
      S.phi lam (S.settle d k a) - d := by
  have hD := h.D_pos
  have ha : (0 : Rat) ≤ lam * a := Rat.mul_nonneg h0 Rat.natCast_nonneg
  have hqa : ((S.q * a : Nat) : Rat) = S.q * a := Rat.natCast_mul _ _
  have hqa0 : (0 : Rat) ≤ ((S.q * a : Nat) : Rat) := Rat.natCast_nonneg
  unfold settle
  split
  · have h1 : d + (S.E + S.A * k) ≤ (d + S.E + S.A * k - S.q * a) + S.q * a := by omega
    have h2 := Rat.natCast_le_natCast.2 h1
    simp only [phi]
    simp only [Rat.natCast_add] at h2 ⊢
    grind
  · have h1 : d + (S.E + S.A * k) + 1 ≤ S.D + (S.E + S.A * S.low + slack) := by omega
    have h2 := Rat.natCast_le_natCast.2 h1
    rw [Rat.natCast_add S.D, ← hl] at h2
    simp only [phi]
    simp only [Rat.natCast_add] at h2 ⊢
    grind

/-- The step inequality for a safe step, with equality. -/
theorem cool_step (h : S.Ok) (lam : Rat) {r : Nat} (hr : r < S.R) :
    S.phi lam (S.coolNext r) - S.phi lam (.cool r) = -lam := by
  have := h.D_pos
  unfold coolNext
  split
  · simp only [phi, Rat.natCast_add]; grind
  · have h1 : S.R = r + 1 := by omega
    have h2 : S.D = (S.D - 1) + 1 := by omega
    have h3 := congrArg (Nat.cast (R := Rat)) h1
    have h4 := congrArg (Nat.cast (R := Rat)) h2
    simp only [Rat.natCast_add] at h3 h4
    simp only [phi, h3]
    grind

theorem phi_le {lam : Rat} (h0 : 0 ≤ lam) {s : Phase} (hs : S.Valid s) :
    S.phi lam s ≤ (S.D : Rat) - 1 + S.R * lam := by
  cases s with
  | active d =>
    have h1 := Rat.natCast_le_natCast.2 (show d + 1 ≤ S.D from hs)
    have h2 : (0 : Rat) ≤ S.R * lam := Rat.mul_nonneg Rat.natCast_nonneg h0
    simp only [Rat.natCast_add] at h1
    simp only [phi]; grind
  | cool r =>
    have h1 : (0 : Rat) ≤ r * lam := Rat.mul_nonneg Rat.natCast_nonneg h0
    simp only [phi]; grind

theorem overhead_pos {E A k : Nat} (hk : 1 ≤ k) : overhead E A k = E + A * k := by
  unfold overhead; split <;> omega

theorem game_potential (h : S.Ok) {cap : Nat → Nat} {lam : Rat} {slack : Nat} (h0 : 0 ≤ lam)
    (hl : lam * (S.R + 1) = ((S.E + S.A * S.low + slack : Nat) : Rat))
    (hc : ∀ d k, d < S.D → S.low ≤ k → k ≤ cap d →
      d + S.A * k ≤ S.D - 1 + S.A * S.low + slack) :
    (S.game cap).Potential S.q lam S.Valid (S.phi lam) where
  closed s m _ _ := valid_next h s m
  step s m hs hm := by
    obtain ⟨k, a⟩ := m
    cases s with
    | active d =>
      obtain ⟨h1, h2, _⟩ := hm
      have h3 := active_step h (a := a) hl h0 (hc d k hs h1 h2)
      have h4 := h.low_pos
      simp only [Game.stepReduced, game, next, phi, overhead_pos (Nat.le_trans h4 h1)] at h3 ⊢
      exact h3
    | cool r =>
      have h1 := cool_step h lam hs
      cases hm
      simp only [Game.stepReduced, game, next, overhead, ite_true, Rat.natCast_add] at h1 ⊢
      rw [h1]; grind

theorem rate_nonneg (S : Setup) (m : Nat) : (0 : Rat) ≤ (m : Rat) / (S.R + 1) := by
  have h1 : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  have h2 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  rw [le_div_iff_mul_le (by grind)]; grind

theorem rate_mul (S : Setup) (m : Nat) : (m : Rat) / (S.R + 1) * (S.R + 1) = m := by
  have h1 : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  exact Rat.div_mul_cancel (by grind)

theorem ratioAt_eq (h : S.Ok) (k : Nat) :
    S.ratioAt k = 1 + ((S.E + S.A * k : Nat) : Rat) / (S.R + 1) / S.q := by
  have h1 : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  have h2 : (0 : Rat) < S.q := by exact_mod_cast h.q_pos
  have h3 : ((S.R : Rat) + 1) ≠ 0 := by grind
  have h4 : (S.q : Rat) ≠ 0 := by grind
  have h5 : (S.q : Rat) * (S.R + 1) ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.1 h with h | h <;> contradiction
  unfold ratioAt
  generalize ((S.E + S.A * k : Nat) : Rat) = m
  congr 1
  have e : m = m / (S.R + 1) / S.q * (S.q * (S.R + 1)) := by grind
  rw [e, Rat.mul_div_cancel h5, ← e]

theorem ratioAt_lt (h : S.Ok) {j k : Nat} (hjk : j < k) : S.ratioAt j < S.ratioAt k := by
  have h1 : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  have h2 : (0 : Rat) < S.q := by exact_mod_cast h.q_pos
  have h3 : (0 : Rat) < S.q * (S.R + 1) := Rat.mul_pos h2 (by grind)
  have h4 := Nat.mul_lt_mul_of_pos_left hjk h.A_pos
  have h5 : ((S.E + S.A * j : Nat) : Rat) < ((S.E + S.A * k : Nat) : Rat) :=
    Rat.natCast_lt_natCast.2 (by omega)
  unfold ratioAt
  have h6 : ((S.E + S.A * j : Nat) : Rat) / (S.q * (S.R + 1)) <
      ((S.E + S.A * k : Nat) : Rat) / (S.q * (S.R + 1)) := by
    rw [Rat.div_lt_iff h3, Rat.div_mul_cancel (by grind)]; exact h5
  grind

/-- **Upper bound for every sequence.** Under the envelope, every finite legal sequence of moves
from the start costs at most the floor ratio times the gain plus an explicit constant. -/
theorem safe_cost_le (h : S.Ok) {high : Nat} {w : List (Nat × Nat)}
    (hw : (S.game (S.safeCap high)).Path (.active 0) w) :
    (S.game (S.safeCap high)).cost S.q (.active 0) w ≤
      S.ratioAt S.low * (S.game (S.safeCap high)).gains (.active 0) w +
        ((S.D : Rat) - 1 + S.R * (((S.E + S.A * S.low : Nat) : Rat) / (S.R + 1))) / S.q := by
  have h0 := rate_nonneg S (S.E + S.A * S.low)
  have hp := game_potential (slack := 0) (cap := S.safeCap high) h h0 (rate_mul S _)
    fun d k hd _ hk => ((S.le_safeCap_iff h hd).1 hk).2
  have := hp.cost_le h.q_pos (show S.Valid (.active 0) from h.D_pos) (fun s hs => phi_le h0 hs) hw
  rw [ratioAt_eq h]
  simp only [game, phi] at this ⊢
  rw [show ((0 : Nat) : Rat) = 0 from rfl] at this
  rwa [show ∀ x : Rat, x - 0 = x by grind] at this

/-- **Upper bound for every loop**, reachable or not, simple or not. No constant is needed. -/
theorem safe_loop_le (h : S.Ok) {high : Nat} {s : Phase} (hs : S.Valid s) {c : List (Nat × Nat)}
    (hp : (S.game (S.safeCap high)).Path s c) (hc : (S.game (S.safeCap high)).run s c = s) :
    (S.game (S.safeCap high)).cost S.q s c ≤
      S.ratioAt S.low * (S.game (S.safeCap high)).gains s c := by
  have h0 := rate_nonneg S (S.E + S.A * S.low)
  rw [ratioAt_eq h]
  exact (game_potential (slack := 0) (cap := S.safeCap high) h h0 (rate_mul S _)
    fun d k hd _ hk => ((S.le_safeCap_iff h hd).1 hk).2).loop_le h.q_pos hs hp hc

/-! ## Loops that reach the bound -/

/-- From safe step `r` the cooldown runs to its end. -/
theorem cool_run (cap : Nat → Nat) : ∀ n r, r + n = S.R → r < S.R →
    (S.game cap).Path (.cool r) (List.replicate n (0, 0)) ∧
    (S.game cap).run (.cool r) (List.replicate n (0, 0)) = .active (S.D - 1) ∧
    (S.game cap).ticks S.q (.cool r) (List.replicate n (0, 0)) = S.q * n ∧
    (S.game cap).gains (.cool r) (List.replicate n (0, 0)) = n := by
  intro n
  induction n with
  | zero => intro r h1 h2; omega
  | succ n ih =>
    intro r h1 h2
    rw [List.replicate_succ]
    simp only [Game.Path, Game.run_cons, Game.ticks, Game.gains]
    have e : (S.game cap).next (.cool r) (0, 0) = S.coolNext r := rfl
    rw [e]
    by_cases h3 : r + 1 < S.R
    · have e2 : S.coolNext r = .cool (r + 1) := by simp [coolNext, h3]
      obtain ⟨i1, i2, i3, i4⟩ := ih (r + 1) (by omega) h3
      rw [e2]
      refine ⟨⟨rfl, i1⟩, i2, ?_, ?_⟩
      · rw [i3, Nat.mul_add]; simp only [game, overhead, ite_true]; omega
      · rw [i4]; simp only [game]; omega
    · have e2 : S.coolNext r = .active (S.D - 1) := by simp [coolNext, h3]
      have e3 : n = 0 := by omega
      subst e3
      rw [e2]
      exact ⟨⟨rfl, trivial⟩, rfl, by simp [game, overhead, Game.ticks], rfl⟩

/-- Zero outcomes lead from any debt to a cooldown. -/
theorem reach_cool (h : S.Ok) {cap : Nat → Nat} (hc : ∀ d, d < S.D → S.low ≤ cap d) :
    ∀ n d, d < S.D → S.D ≤ d + n →
      ∃ u, (S.game cap).Path (.active d) u ∧ (S.game cap).run (.active d) u = .cool 0 := by
  intro n
  induction n with
  | zero => intro d h1 h2; omega
  | succ n ih =>
    intro d h1 h2
    have h3 : 0 < S.A * S.low := Nat.mul_pos h.A_pos h.low_pos
    have legal : (S.game cap).legal (.active d) (S.low, 0) :=
      ⟨Nat.le_refl _, hc d h1, Nat.zero_le _⟩
    have e : (S.game cap).next (.active d) (S.low, 0) = S.settle d S.low 0 := rfl
    by_cases h4 : d + S.E + S.A * S.low < S.D
    · have e2 : S.settle d S.low 0 = .active (d + S.E + S.A * S.low) := by
        simp [settle, h4]
      obtain ⟨u, h5, h6⟩ := ih (d + S.E + S.A * S.low) h4 (by omega)
      refine ⟨(S.low, 0) :: u, ⟨legal, ?_⟩, ?_⟩
      · rw [e, e2]; exact h5
      · rw [Game.run_cons, e, e2]; exact h6
    · have e2 : S.settle d S.low 0 = .cool 0 := by simp [settle, h4]
      exact ⟨[(S.low, 0)], ⟨legal, trivial⟩, by rw [Game.run_cons, e, e2]; rfl⟩

/-- Zero outcomes lead from the start to debt `D - 1`. -/
theorem reach_entry (h : S.Ok) {cap : Nat → Nat} (hc : ∀ d, d < S.D → S.low ≤ cap d) :
    ∃ u, (S.game cap).Path (.active 0) u ∧
      (S.game cap).run (.active 0) u = .active (S.D - 1) := by
  obtain ⟨u, h1, h2⟩ := reach_cool h hc S.D 0 h.D_pos (by omega)
  obtain ⟨h3, h4, _⟩ := cool_run (S := S) cap S.R 0 (by omega) h.R_pos
  refine ⟨u ++ List.replicate S.R (0, 0), ?_, ?_⟩
  · rw [Game.path_append, h2]; exact ⟨h1, h3⟩
  · rw [Game.run_append, h2]; exact h4

/-- **Lower bound for one cap.** If the cap allows width `k` at debt `D - 1`, no ratio below
`1 + (E + A k) / (q (R + 1))` is guaranteed. The loop is one active step with outcome `0` and the
`R` safe steps that follow. -/
theorem entry_lower (h : S.Ok) {cap : Nat → Nat} (hc : ∀ d, d < S.D → S.low ≤ cap d) {k : Nat}
    (hk : S.low ≤ k) (hk' : k ≤ cap (S.D - 1)) {r : Rat} (hr : (S.game cap).Guarantees S.q r) :
    S.ratioAt k ≤ r := by
  rw [ratioAt_eq h, Game.ratio_form h.q_pos r]
  rw [Game.ratio_form h.q_pos r] at hr
  generalize (S.q : Rat) * (r - 1) = lam at hr
  have hD := h.D_pos
  have hk1 : 1 ≤ k := Nat.le_trans h.low_pos hk
  have hAk : 0 < S.A * k := Nat.mul_pos h.A_pos hk1
  obtain ⟨u, h1, h2⟩ := reach_entry h hc
  obtain ⟨h3, h4, h5, h6⟩ := cool_run (S := S) cap S.R 0 (by omega) h.R_pos
  have e : (S.game cap).next (.active (S.D - 1)) (k, 0) = .cool 0 := by
    have : ¬ S.D - 1 + S.E + S.A * k < S.D + S.q * 0 := by omega
    show S.settle (S.D - 1) k 0 = _
    simp only [settle, this, ite_false]
  have h7 := (S.game cap).loop_nonpos h.q_pos hr u h1 h2
    (c := (k, 0) :: List.replicate S.R (0, 0))
    ⟨⟨hk, hk', Nat.zero_le _⟩, by rw [e]; exact h3⟩ (by rw [Game.run_cons, e]; exact h4)
  have hR : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  refine Game.ratio_mono h.q_pos ((div_le_iff_le_mul (by grind)).2 ?_)
  simp only [Game.reduced, Game.ticks, Game.gains, e, h5, h6] at h7
  have e2 : (S.game cap).over (.active (S.D - 1)) (k, 0) = S.E + S.A * k := overhead_pos hk1
  have e3 : (S.game cap).gain (.active (S.D - 1)) (k, 0) = 1 := rfl
  rw [e2, e3] at h7
  simp only [Rat.natCast_add, Rat.natCast_mul] at h7 ⊢
  grind

/-- **The envelope is exact for all parameters.** No condition links `E`, `A`, `q` and `R`. -/
theorem safe_worstRatio (h : S.Ok) {high : Nat} (hh : S.low ≤ high) :
    (S.game (S.safeCap high)).WorstRatio S.q (S.ratioAt S.low) := by
  have h0 := rate_nonneg S (S.E + S.A * S.low)
  refine ⟨?_, fun r hr => entry_lower h (fun d _ => S.low_le_safeCap hh d) (Nat.le_refl _)
    (S.low_le_safeCap hh _) hr⟩
  rw [ratioAt_eq h]
  exact (game_potential (slack := 0) (cap := S.safeCap high) h h0 (rate_mul S _)
    fun d k hd _ hk => ((S.le_safeCap_iff h hd).1 hk).2).guarantees h.q_pos
      (show S.Valid (.active 0) from h.D_pos) fun s hs => phi_le h0 hs

/-- Any cap that reaches the floor allows only the least width at debt `D - 1`. -/
theorem entry_width_forced (h : S.Ok) {cap : Nat → Nat} (hc : ∀ d, d < S.D → S.low ≤ cap d)
    (hr : (S.game cap).Guarantees S.q (S.ratioAt S.low)) : cap (S.D - 1) = S.low := by
  have h1 := hc (S.D - 1) (by have := h.D_pos; omega)
  apply Classical.byContradiction
  intro hn
  have h2 := entry_lower h hc h1 (Nat.le_refl _) hr
  have h3 := ratioAt_lt h (j := S.low) (k := cap (S.D - 1)) (by omega)
  grind

/-- The same counter with one fixed width `k` has exact ratio `1 + (E + A k) / (q (R + 1))`. -/
theorem fixed_worstRatio (h : S.Ok) {k : Nat} (hk : 1 ≤ k) :
    ({S with low := k}.game fun _ => k).WorstRatio S.q (S.ratioAt k) := by
  have h' : {S with low := k}.Ok := ⟨h.A_pos, h.q_pos, h.R_pos, h.D_pos, hk⟩
  have h1 := safe_worstRatio h' (high := k) (Nat.le_refl _)
  have e : {S with low := k}.safeCap k = fun _ => k := by
    funext d; exact Nat.min_eq_left (Nat.le_add_right _ _)
  rw [e] at h1
  exact h1

end Setup

/-! ## The floor for every causal player -/

namespace Player

variable {σ : Type u} (P : Player σ)

/-- The next `n` steps from `s` are all safe. The only outcome of a safe step is `0`. -/
def SafeRun : σ → Nat → Prop
  | _, 0 => True
  | s, n + 1 => P.width s = 0 ∧ SafeRun (P.next s 0) n

/-- After any legal history, at most `R` safe steps follow each other. -/
def CooldownAtMost (E A R : Nat) : Prop :=
  ∀ u, (P.game E A).Path P.start u → ∀ n, P.SafeRun ((P.game E A).run P.start u) n → n ≤ R

/-- Every width is `0` or at least `low`. -/
def WidthAtLeast (low : Nat) : Prop := ∀ s, P.width s = 0 ∨ low ≤ P.width s

theorem zeros_path (E A : Nat) (n : Nat) :
    ∀ s, (P.game E A).Path s (List.replicate n 0) := by
  induction n with
  | zero => intro s; trivial
  | succ n ih => intro s; exact ⟨Nat.zero_le _, ih _⟩

theorem zeros_gains (E A : Nat) (n : Nat) :
    ∀ s, (P.game E A).gains s (List.replicate n 0) = n := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [List.replicate_succ, Game.gains, ih]
    simp only [game]; omega

theorem zeros_ticks_ge (E A q : Nat) (n : Nat) :
    ∀ s, q * n ≤ (P.game E A).ticks q s (List.replicate n 0) := by
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have := ih ((P.game E A).next s 0)
    rw [List.replicate_succ, Game.ticks, Nat.mul_succ]
    omega

/-- A stretch that is not all safe pays for at least one active step of the least width. -/
theorem zeros_ticks_ge_of_active {E A q low : Nat} (hl : P.WidthAtLeast low) (n : Nat) :
    ∀ s, ¬ P.SafeRun s n →
      q * n + (E + A * low) ≤ (P.game E A).ticks q s (List.replicate n 0) := by
  induction n with
  | zero => intro s h; exact absurd trivial h
  | succ n ih =>
    intro s h
    rw [List.replicate_succ, Game.ticks, Nat.mul_succ]
    by_cases h0 : P.width s = 0
    · have := ih (P.next s 0) fun h' => h ⟨h0, h'⟩
      show _ ≤ q + _ + (P.game E A).ticks q (P.next s 0) (List.replicate n 0)
      omega
    · have h1 := (hl s).resolve_left h0
      have h2 := P.zeros_ticks_ge E A q n (P.next s 0)
      have h3 : (P.game E A).over s 0 = E + A * P.width s := Setup.overhead_pos (by omega)
      have h4 := Nat.mul_le_mul_left A h1
      show _ ≤ q + _ + (P.game E A).ticks q (P.next s 0) (List.replicate n 0)
      omega

/-- With all outcomes `0`, each block of `R + 1` steps pays for one active step. -/
theorem zeros_blocks {E A q low R : Nat} (hl : P.WidthAtLeast low) (hc : P.CooldownAtMost E A R)
    (k : Nat) : q * (k * (R + 1)) + k * (E + A * low) ≤
      (P.game E A).ticks q P.start (List.replicate (k * (R + 1)) 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← List.replicate_append_replicate, Game.ticks_append]
    have h1 := P.zeros_ticks_ge_of_active (E := E) (A := A) (q := q) hl (R + 1)
      ((P.game E A).run P.start (List.replicate (k * (R + 1)) 0)) fun h => by
        have := hc _ (P.zeros_path E A _ _) _ h
        omega
    rw [Nat.mul_add, Nat.succ_mul]
    omega

/-- **The floor for every causal player.** The state type is arbitrary. If each active width is at
least `low` and at most `R` safe steps follow each other, no ratio below
`1 + (E + A low) / (q (R + 1))` is guaranteed. One fixed sequence, all outcomes `0`, shows it. -/
theorem floor_le {S : Setup} (h : S.Ok) (hl : P.WidthAtLeast S.low)
    (hc : P.CooldownAtMost S.E S.A S.R) {r : Rat} (hr : (P.game S.E S.A).Guarantees S.q r) :
    S.ratioAt S.low ≤ r := by
  rw [Setup.ratioAt_eq h, Game.ratio_form h.q_pos r]
  rw [Game.ratio_form h.q_pos r] at hr
  generalize (S.q : Rat) * (r - 1) = lam at hr
  obtain ⟨C, hC⟩ := ((P.game S.E S.A).guarantees_iff h.q_pos lam).1 hr
  have hR : (0 : Rat) ≤ S.R := Rat.natCast_nonneg
  refine Game.ratio_mono h.q_pos ((div_le_iff_le_mul (by grind)).2 ?_)
  have := Game.nonpos_of_mul_le (x := ((S.E + S.A * S.low : Nat) : Rat) - lam * (S.R + 1))
    (K := C) fun k => by
      have h1 := hC _ (P.zeros_path S.E S.A (k * (S.R + 1)) _)
      have h2 := Rat.natCast_le_natCast.2 (P.zeros_blocks (q := S.q) hl hc k)
      rw [Game.reduced, show (P.game S.E S.A).start = P.start from rfl, zeros_gains] at h1
      rw [Rat.natCast_add, Rat.natCast_mul S.q, Rat.natCast_mul k (S.E + S.A * S.low)] at h2
      simp only [Rat.natCast_mul k (S.R + 1), Rat.natCast_add S.R 1] at h1 h2
      grind
  grind

end Player

/-! ## Every selector under the envelope attains the floor -/

/-- The player that runs the debt counter and picks its width by any rule `sel`, which may depend
on the debt and on all earlier outcomes. -/
def Setup.player (S : Setup) (sel : Nat → List Nat → Nat) : Player (Phase × List Nat) where
  start := (.active 0, [])
  width s := match s.1 with
    | .active d => sel d s.2
    | .cool _ => 0
  next s a := match s.1 with
    | .active d => (S.settle d (sel d s.2) a, a :: s.2)
    | .cool r => (S.coolNext r, a :: s.2)

namespace Setup

variable {S : Setup} {sel : Nat → List Nat → Nat}

theorem player_width (hs : ∀ d h, S.low ≤ sel d h) : (S.player sel).WidthAtLeast S.low := by
  rintro ⟨p, h⟩
  cases p with
  | active d => exact .inr (hs d h)
  | cool r => exact .inl rfl

theorem player_valid (h : S.Ok) (w : List Nat) : ∀ s : Phase × List Nat, S.Valid s.1 →
    S.Valid (((S.player sel).game S.E S.A).run s w).1 := by
  induction w with
  | nil => intro s hs; exact hs
  | cons a w ih =>
    rintro ⟨p, t⟩ hs
    refine ih _ ?_
    cases p
    · exact valid_settle h _ _ _
    · exact valid_coolNext h _

theorem player_cooldown (h : S.Ok) (hs : ∀ d t, S.low ≤ sel d t) :
    (S.player sel).CooldownAtMost S.E S.A S.R := by
  have hl := h.low_pos
  have active : ∀ d t n, (S.player sel).SafeRun (.active d, t) n → n = 0 := by
    intro d t n hn
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : sel d t = 0 := hn.1
      have := hs d t
      omega
  have cool : ∀ n r t, r < S.R → (S.player sel).SafeRun (.cool r, t) n → r + n ≤ S.R := by
    intro n
    induction n with
    | zero => intro r t hr _; omega
    | succ n ih =>
      intro r t hr hn
      have h1 : (S.player sel).SafeRun (S.coolNext r, 0 :: t) n := hn.2
      unfold coolNext at h1
      split at h1
      · have := ih _ _ (by assumption) h1; omega
      · have := active _ _ _ h1; omega
  intro u _ n hn
  have hv := player_valid (sel := sel) h u (S.player sel).start h.D_pos
  generalize ((S.player sel).game S.E S.A).run (S.player sel).start u = s at hn hv
  obtain ⟨p, t⟩ := s
  cases p with
  | active d => have := active d t n hn; omega
  | cool r => have := cool n r t hv hn; omega

/-- With a forced cooldown of `R` steps at the ceiling, the floor binds every selector whose widths
are at least `low`, under the envelope or not. -/
theorem player_floor (h : S.Ok) (hs : ∀ d t, S.low ≤ sel d t) {r : Rat}
    (hr : ((S.player sel).game S.E S.A).Guarantees S.q r) : S.ratioAt S.low ≤ r :=
  (S.player sel).floor_le h (player_width hs) (player_cooldown h hs) hr

theorem player_guarantees (h : S.Ok) {high : Nat} (hs : ∀ d t, S.low ≤ sel d t)
    (hs' : ∀ d t, sel d t ≤ S.safeCap high d) :
    ((S.player sel).game S.E S.A).Guarantees S.q (S.ratioAt S.low) := by
  have h0 := rate_nonneg S (S.E + S.A * S.low)
  rw [ratioAt_eq h]
  refine Game.Potential.guarantees (Inv := fun s => S.Valid s.1)
    (phi := fun s => S.phi (((S.E + S.A * S.low : Nat) : Rat) / (S.R + 1)) s.1) h.q_pos
    ⟨fun s a _ _ => ?_, fun s a hv ha => ?_⟩ h.D_pos fun s hv => phi_le h0 hv
  · obtain ⟨p, t⟩ := s
    cases p
    · exact valid_settle h _ _ _
    · exact valid_coolNext h _
  · obtain ⟨p, t⟩ := s
    cases p with
    | active d =>
      have h1 := active_step (slack := 0) h (a := a) (rate_mul S _) h0
        ((S.le_safeCap_iff h hv).1 (hs' d t)).2
      have h2 := Nat.le_trans h.low_pos (hs d t)
      simp only [Game.stepReduced, Player.game, player, overhead_pos h2, phi] at h1 ⊢
      exact h1
    | cool r =>
      have h1 := cool_step h (((S.E + S.A * S.low : Nat) : Rat) / (S.R + 1)) hv
      have h2 : a = 0 := Nat.le_zero.1 ha
      subst h2
      generalize ((S.E + S.A * S.low : Nat) : Rat) / (S.R + 1) = lam at h1 ⊢
      simp only [Game.stepReduced, Player.game, player, overhead, ite_true, Rat.natCast_add]
      rw [h1]; grind

/-- **The minimax value, for all parameters.** The floor binds every causal player in the class.
Every selector that stays under the envelope is in the class and has exactly this worst case. -/
theorem minimax_value (h : S.Ok) {high : Nat} :
    (∀ (σ : Type u) (P : Player σ), P.WidthAtLeast S.low → P.CooldownAtMost S.E S.A S.R →
      ∀ r, (P.game S.E S.A).Guarantees S.q r → S.ratioAt S.low ≤ r) ∧
    ∀ sel : Nat → List Nat → Nat, (∀ d t, S.low ≤ sel d t) →
      (∀ d t, sel d t ≤ S.safeCap high d) →
      (S.player sel).WidthAtLeast S.low ∧ (S.player sel).CooldownAtMost S.E S.A S.R ∧
        ((S.player sel).game S.E S.A).WorstRatio S.q (S.ratioAt S.low) :=
  ⟨fun _ P hl hc _ hr => P.floor_le h hl hc hr, fun _ hs hs' =>
    ⟨player_width hs, player_cooldown h hs, player_guarantees h hs hs',
      fun _ hr => player_floor h hs hr⟩⟩

/-- The class is not empty: always taking the widest allowed step is such a selector. -/
theorem widest_worstRatio (h : S.Ok) {high : Nat} (hh : S.low ≤ high) :
    ((S.player fun d _ => S.safeCap high d).game S.E S.A).WorstRatio S.q (S.ratioAt S.low) :=
  ((minimax_value.{0} h).2 _ (fun d _ => S.low_le_safeCap hh d) fun _ _ => Nat.le_refl _).2.2

end Setup
end ScaledCreditCoupling
