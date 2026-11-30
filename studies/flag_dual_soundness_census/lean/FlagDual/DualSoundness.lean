/-
Theorem 3: Exact Sum-of-Squares Dual-Bound Certificate Soundness
(SOS Dual-Bound Closure) & RAMSEY_DUAL_V1 Farkas Infeasibility (pure Init, Int).
-/

namespace FlagDual.DualSoundness

/-- Finite sum over indices 0 .. n-1. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- sumTo of non-negative terms is non-negative. -/
theorem sumTo_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumTo]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Theorem 3a (Law-5 Dual-Bound Soundness):
    If obj = C - sum_b psd_b - sum_r (s_r * g_r) with psd_b >= 0, s_r >= 0, g_r >= 0,
    then obj <= C unconditionally. -/
theorem theorem3_sos_dual_bound (nBlocks nSlack : Nat)
    (C obj : Int) (psd : Nat → Int) (s g : Nat → Int)
    (hid : obj = C - sumTo nBlocks psd - sumTo nSlack (fun r => s r * g r))
    (hpsd : ∀ b, b < nBlocks → 0 ≤ psd b)
    (hs : ∀ r, r < nSlack → 0 ≤ s r)
    (hg : ∀ r, r < nSlack → 0 ≤ g r) :
    obj ≤ C := by
  have h1 : 0 ≤ sumTo nBlocks psd := sumTo_nonneg nBlocks psd hpsd
  have h2 : 0 ≤ sumTo nSlack (fun r => s r * g r) := by
    apply sumTo_nonneg
    intro r hr
    exact Int.mul_nonneg (hs r hr) (hg r hr)
  omega

/-- Theorem 3b (RAMSEY_DUAL_V1 Farkas Infeasibility):
    If a^T x >= rhs (from dual multipliers + PSD blocks) and a^T x <= upper (from box bounds)
    with upper < rhs, then no primal vector x can exist. -/
theorem theorem3_farkas_infeasible (ax rhs upper : Int)
    (hlower : rhs ≤ ax) (hupper : ax ≤ upper) (hgap : upper < rhs) : False := by
  omega

/-- Theorem 3c (Negative-Slack Non-Soundness Obstruction):
    If even a single slack multiplier s_0 < 0 with g_0 > 0, the dual identity
    obj = C - s_0 * g_0 can strictly exceed C (obj > C). -/
theorem theorem3_negative_slack_obstruction (C s0 g0 : Int)
    (hs : s0 < 0) (hg : 0 < g0) :
    C < C - s0 * g0 := by
  have hneg : s0 * g0 < 0 := Int.mul_neg_of_neg_of_pos hs hg
  omega

def witnessPsd (b : Nat) : Int := if b = 0 then 3 else 5
def witnessS (r : Nat) : Int := if r = 0 then 2 else 1
def witnessG (r : Nat) : Int := if r = 0 then 4 else 2

/-- Non-vacuity witness for Theorem 3 (dual bound, Farkas infeasibility, negative-slack obstruction). -/
theorem nonvacuity_theorem3_dual :
    ((100 - sumTo 2 witnessPsd - sumTo 2 (fun r => witnessS r * witnessG r) ≤ (100 : Int)) ∧
     (∀ b, b < 2 → 0 ≤ witnessPsd b) ∧
     (∀ r, r < 2 → 0 ≤ witnessS r ∧ 0 ≤ witnessG r)) ∧
    ((7 : Int) < (10 : Int)) ∧
    ((-3 : Int) < 0 ∧ (0 : Int) < 4 ∧ (100 : Int) < 100 - (-3) * 4) := by
  decide

end FlagDual.DualSoundness
