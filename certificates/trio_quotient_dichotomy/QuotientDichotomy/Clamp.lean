/-
Clamping returns does not remove a rewarding cycle.

One rollout walks a prefix of return `P` and then `m` laps of gain `g`. The other `n ≥ 1` rollouts
of the batch have returns at most `M`. The advantage is the return minus the batch mean, with
positive advantages of nonpositive returns clamped to 0. The clamped advantage of the looping
rollout is positive for every such batch exactly when `P + m g` exceeds both 0 and `M`.
-/
import QuotientDichotomy.Basic
import QuotientDichotomy.Transversal

namespace QuotientDichotomy
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- Total of a prefix followed by `m` laps. -/
theorem laps_return {V : Type} (p c : List (Arc V K)) (m : Nat) :
    weight (p ++ rep m c) = weight p + (m : K) * weight c := by
  have h : weight (rep m c) = (m : K) * weight c := by
    induction m with
    | zero => rw [cast_zero]; simp only [rep, weight]; grind
    | succ m ih => rw [rep, weight_append, ih, cast_succ]; grind
  rw [weight_append, h]

/-- Return of the first rollout minus the mean over the whole batch. -/
def advantage {n : Nat} (x : K) (R : Fin n → K) : K := x - (x + fsum R) / (n + 1)

open Classical in
/-- Clamped advantage: a rollout with nonpositive return never gets a positive advantage. -/
noncomputable def clamped {n : Nat} (x : K) (R : Fin n → K) : K :=
  if 0 < x then advantage x R else if 0 < advantage x R then 0 else advantage x R

theorem advantage_eq {n : Nat} (x : K) (R : Fin n → K) :
    ((n : K) + 1) * advantage x R = n * x - fsum R := by
  have hp : (0 : K) < n + 1 := by have := cast_nn (K := K) n; grind [one_pos (K := K)]
  unfold advantage; grind

/-- **Persistence.** Any operator that is positive on a strict maximum of positive return stays
positive on the looping rollout once `P + m g` exceeds both 0 and `M`. -/
theorem clamp_persistence {n : Nat} {Φ : K → (Fin n → K) → K}
    (hΦ : ∀ x R, 0 < x → (∀ j, R j < x) → 0 < Φ x R) {P g M : K} {m : Nat}
    (h0 : 0 < P + (m : K) * g) (hM : M < P + (m : K) * g) {R : Fin n → K} (hR : ∀ j, R j ≤ M) :
    0 < Φ (P + (m : K) * g) R :=
  hΦ _ _ h0 fun j => by have := hR j; grind

/-- **Exact threshold.** For batches with at least one other rollout, the clamped advantage is
positive against all returns bounded by `M` exactly when `P + m g > max(0, M)`. -/
theorem clamp_threshold {n : Nat} (hn : 0 < n) (P g M : K) (m : Nat) :
    (∀ R : Fin n → K, (∀ j, R j ≤ M) → 0 < clamped (P + (m : K) * g) R) ↔
      0 < P + (m : K) * g ∧ M < P + (m : K) * g := by
  have hnp : (0 : K) < n := cast_pos hn
  have hp : (0 : K) < n + 1 := by grind [one_pos (K := K)]
  generalize P + (m : K) * g = x
  constructor
  · intro h
    have h1 := h (fun _ => M) fun _ => by grind
    have h2 := advantage_eq x fun _ : Fin n => M
    rw [fsum_const] at h2
    have hx : 0 < x := by
      apply Classical.byContradiction
      intro hx
      unfold clamped at h1
      rw [ite_eq_right hx] at h1
      split at h1 <;> grind
    refine ⟨hx, ?_⟩
    unfold clamped at h1
    rw [ite_eq_left hx] at h1
    have h3 := mul_pos' hp h1
    apply Classical.byContradiction
    intro hM
    have := mul_le_mul_l (Std.le_of_lt hnp) (show x ≤ M by grind)
    grind
  · rintro ⟨hx, hM⟩ R hR
    unfold clamped
    rw [ite_eq_left hx]
    have h1 := fsum_mono hR
    rw [fsum_const] at h1
    have h2 := advantage_eq x R
    have h3 := mul_pos' hnp (show 0 < x - M by grind)
    apply Classical.byContradiction
    intro hneg
    have := mul_le_mul_l (Std.le_of_lt hp) (show advantage x R ≤ 0 by grind)
    grind

/-- Above the threshold the advantage grows by `n g / (n + 1)` with every further lap. -/
theorem clamp_growth {n : Nat} {P g : K} {m : Nat} (hg : 0 < g) (h0 : 0 < P + (m : K) * g)
    (R : Fin n → K) :
    ((n : K) + 1) * (clamped (P + ((m + 1 : Nat) : K) * g) R - clamped (P + (m : K) * g) R)
      = n * g := by
  have h1 : 0 < P + ((m + 1 : Nat) : K) * g := by rw [cast_succ]; grind
  have h2 := advantage_eq (P + ((m + 1 : Nat) : K) * g) R
  have h3 := advantage_eq (P + (m : K) * g) R
  unfold clamped
  rw [ite_eq_left h0, ite_eq_left h1]
  rw [cast_succ] at h2 ⊢
  grind

/-- The weaker condition `m g > max(0, M - P)` is not enough: with `P = M = -2`, `g = 1`, one lap
and one other rollout of return `-2`, the clamped advantage is 0. -/
theorem old_threshold_fails :
    (0 : K) < 1 * 1 ∧ (-2 : K) - (-2) < 1 * 1 ∧
      clamped ((-2 : K) + ((1 : Nat) : K) * 1) (fun _ : Fin 1 => -2) = 0 := by
  have h1 := one_pos (K := K)
  have e1 : ((1 : Nat) : K) = 1 := by
    rw [show (1 : Nat) = 0 + 1 from rfl, cast_succ, cast_zero]; grind
  refine ⟨by grind, by grind, ?_⟩
  have h2 := advantage_eq ((-2 : K) + ((1 : Nat) : K) * 1) fun _ : Fin 1 => -2
  rw [fsum_const, e1] at h2
  unfold clamped
  rw [e1, ite_eq_right (by grind), ite_eq_left (by grind)]

end
end QuotientDichotomy
