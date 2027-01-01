/-
A budget ring: up to `L` paid steps of gain `r`, then a recovery of `R` steps of cost `d`.
A potential exists exactly when `L r ≤ R d`, over every linearly ordered abelian group.
-/
import QuotientDichotomy.Basic

namespace QuotientDichotomy

section
variable {K : Type} [LE K] [LT K] [Lean.Grind.IntModule K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- `n`-fold sum `x + ... + x`. -/
def times (x : K) : Nat → K
  | 0 => 0
  | n + 1 => times x n + x

/-- Potentials on the `(L, R)` ring. `A j` is the value after `j` consecutive gains, `B i` the
value after `i` recovery steps. `A 0 = B R` is the ready state and `B 0 = A L` the last gain
state. The inequalities are: idling at the ready state costs `d`, each gain step costs `-r`, a
run may be left early for the first recovery step, and each recovery step costs `d`. -/
def CooldownPotential (L R : Nat) (r d : K) (A B : Nat → K) : Prop :=
  A 0 = B R ∧ B 0 = A L ∧ A 0 ≤ A 0 + d ∧
  (∀ j, j < L → A (j + 1) ≤ A j - r) ∧
  (∀ j, 0 < j → j ≤ L → B 1 ≤ A j + d) ∧
  (∀ i, i < R → B (i + 1) ≤ B i + d)

theorem times_mono {r : K} (hr : 0 ≤ r) (n : Nat) : ∀ j, j ≤ n → times r j ≤ times r n := by
  induction n with
  | zero => intro j hj; have : j = 0 := by omega
            subst j; grind
  | succ n ih =>
    intro j hj
    by_cases he : j = n + 1
    · subst j; grind
    have h := ih j (by omega)
    rw [times]
    grind

/-- **Cooldown threshold.** Feasible exactly when `L r ≤ R d`. -/
theorem cooldown_iff {L R : Nat} (hR : 0 < R) {r d : K} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∃ A B, CooldownPotential L R r d A B) ↔ times r L ≤ times d R := by
  constructor
  · rintro ⟨A, B, ha, hb, _, hn, _, hp⟩
    have down (j : Nat) (hj : j ≤ L) : A j ≤ A 0 - times r j := by
      induction j with
      | zero => rw [times]; grind
      | succ j ih =>
        have := ih (by omega)
        have h := hn j hj
        rw [times]; grind
    have up (i : Nat) (hi : i ≤ R) : B i ≤ B 0 + times d i := by
      induction i with
      | zero => rw [times]; grind
      | succ i ih =>
        have := ih (by omega)
        have h := hp i hi
        rw [times]; grind
    have h := down L (by omega)
    have g := up R (by omega)
    grind
  · intro h
    refine ⟨fun j => -times r j,
      fun i => if i = R then 0 else -times r L + times d i, ?_⟩
    unfold CooldownPotential
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [times]; grind
    · simp [times, Nat.ne_of_lt hR]; grind
    · grind
    · intro j hj; rw [times]; grind
    · intro j hj hjL
      have := times_mono hr L j hjL
      split
      · subst R; simp only [times] at h; grind
      · simp only [times]; grind
    · intro i hi
      rw [ite_eq_right (Nat.ne_of_lt hi)]
      split
      · subst R; rw [times] at h; grind
      · rw [times]; grind

end

section
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem times_eq_mul (x : K) (n : Nat) : times x n = (n : K) * x := by
  induction n with
  | zero => rw [times, cast_zero]; grind
  | succ n ih => rw [times, ih, cast_succ]; grind

/-- The threshold in an ordered field, written with products. -/
theorem cooldown_iff_mul {L R : Nat} (hR : 0 < R) {r d : K} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∃ A B, CooldownPotential L R r d A B) ↔ (L : K) * r ≤ (R : K) * d := by
  rw [cooldown_iff hR hr hd, times_eq_mul, times_eq_mul]

end
end QuotientDichotomy
