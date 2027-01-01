/-
Over `Int` and `Rat` a refuting cycle defeats every uniform lower bound, so the
following are equivalent on a finite graph: a uniform bound for all `L`-bounded
walks, a solution of the `L`-step program, and the absence of a refuting cycle.
-/
import ExcursionDeficit.Dichotomy

namespace ExcursionDeficit

section
variable {V K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- `x` added to itself `k` times. -/
def timesNat : Nat → K → K
  | 0, _ => 0
  | k + 1, x => x + timesNat k x

/-- Repeating a negative amount passes below any given value. -/
def NegArchimedean (K : Type) [LT K] [Lean.Grind.IntModule K] : Prop :=
  ∀ x β : K, x < 0 → ∃ k, timesNat k x < β

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem weight_rep (k : Nat) (c : List (Edge V K)) :
    weight (rep k c) = timesNat k (weight c) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep, weight_append, timesNat, ih]

/-- `β` is a lower bound for the weight of every `L`-bounded walk, of any length. -/
def UniformBound (L : Nat) (E : Edge V K → Prop) (β : K) : Prop :=
  ∀ a es b, IsWalk E a es b → ExcursionBounded L es → β ≤ weight es

omit [LE K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
/-- A refuting cycle defeats every proposed uniform bound. -/
theorem refutingCycle_defeats_bound (hK : NegArchimedean K) {L : Nat}
    {E : Edge V K → Prop} {u : V} {c : List (Edge V K)} (h : RefutingCycle L E u c)
    (β : K) : ∃ es, IsWalk E u es u ∧ ExcursionBounded L es ∧ weight es < β := by
  obtain ⟨k, hk⟩ := hK (weight c) β h.2.2.1
  exact ⟨rep k c, isWalk_rep h.1 k, h.2.2.2 k, by rw [weight_rep]; exact hk⟩

/-- **Three equivalent statements**, first half: a uniform bound exists exactly
when the `L`-step program has a solution. -/
theorem uniformBound_iff_potential (hK : NegArchimedean K) (L : Nat)
    {E : List (Edge V K)} {vs : List V} (hE : EndsIn (· ∈ E) vs) :
    (∃ β, UniformBound L (· ∈ E) β) ↔
      ∃ φ : V × Nat → K, IsExcursionPotential L (· ∈ E) φ := by
  constructor
  · rintro ⟨β, hβ⟩
    rcases excursion_dichotomy L hE with h | ⟨u, c, h, _⟩
    · exact h
    · obtain ⟨es, h1, h2, h3⟩ := refutingCycle_defeats_bound hK h β
      have := hβ u es u h1 h2
      grind
  · rintro ⟨φ, hφ⟩
    by_cases hex : ∃ (a : V) (es : List (Edge V K)) (b : V), True ∧
        IsWalk (· ∈ E) a es b ∧ ExcursionBounded L es
    · obtain ⟨a, es, b, _, _, _, _, h⟩ :=
        excursion_bound_attained L hE hφ (fun _ _ => True) hex
      exact ⟨weight es, fun a' es' b' h1 h2 => h a' es' b' trivial h1 h2⟩
    · exact ⟨0, fun a es b h1 h2 => absurd ⟨a, es, b, trivial, h1, h2⟩ hex⟩

/-- Second half: a uniform bound fails to exist exactly when there is a refuting
cycle with at most `(L + 1) * |V|` edges. -/
theorem no_uniformBound_iff_refutingCycle (hK : NegArchimedean K) (L : Nat)
    {E : List (Edge V K)} {vs : List V} (hE : EndsIn (· ∈ E) vs) :
    (¬ ∃ β, UniformBound L (· ∈ E) β) ↔
      ∃ u c, RefutingCycle L (· ∈ E) u c ∧ c.length ≤ (L + 1) * vs.length := by
  rw [uniformBound_iff_potential hK L hE]
  exact infeasible_iff_short_refutingCycle L hE

end

theorem timesNat_int (k : Nat) (x : Int) : timesNat k x = k * x := by
  induction k with
  | zero => simp [timesNat]
  | succ k ih =>
    simp only [timesNat, ih, Int.natCast_add, Int.add_mul]
    omega

theorem negArchimedean_int : NegArchimedean Int := by
  intro x β hx
  refine ⟨β.natAbs + 1, ?_⟩
  rw [timesNat_int]
  have h1 : ((β.natAbs + 1 : Nat) : Int) * x ≤ ((β.natAbs + 1 : Nat) : Int) * (-1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem timesNat_rat (k : Nat) (x : Rat) : timesNat k x = k * x := by
  induction k with
  | zero => simp [timesNat]
  | succ k ih =>
    simp only [timesNat, ih, Rat.natCast_add, Rat.add_mul]
    grind

theorem negArchimedean_rat : NegArchimedean Rat := by
  intro x β hx
  have hne : x ≠ 0 := by grind
  refine ⟨((β / x).ceil + 1).toNat, ?_⟩
  rw [timesNat_rat]
  have h1 : β / x < ((((β / x).ceil + 1).toNat : Nat) : Rat) := by
    have h2 : (β / x) ≤ ((β / x).ceil : Rat) := Rat.le_ceil
    have h3 : ((β / x).ceil + 1) ≤ (((β / x).ceil + 1).toNat : Int) := Int.self_le_toNat _
    have h4 := Rat.intCast_le_intCast.mpr h3
    rw [Rat.intCast_add, Rat.intCast_natCast] at h4
    have h5 : ((1 : Int) : Rat) = 1 := rfl
    rw [h5] at h4
    grind
  have h6 : β / x * x = β := Rat.div_mul_cancel hne
  have h7 := Rat.mul_lt_mul_of_pos_right h1 (show (0 : Rat) < -x by grind)
  grind

end ExcursionDeficit
