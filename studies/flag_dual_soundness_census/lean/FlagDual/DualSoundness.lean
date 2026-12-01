/-
Theorem 3: Abstract integer-arithmetic lemmas modelling the SOS dual-bound
argument (pure Init, Int). These are basic logic/arithmetic facts about Int
(sum closure, transitivity, sign rules); they are NOT formally linked to the
RAMSEY_DUAL certificate format or to the Python verifier, and they do not by
themselves establish soundness of any concrete Ramsey dual certificate.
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

/-- Theorem 3a (abstract dual-bound closure, integer arithmetic only):
    If obj = C - sum_b psd_b - sum_r (s_r * g_r) with psd_b >= 0, s_r >= 0, g_r >= 0,
    then obj <= C. This models the shape of an SOS dual-bound argument over Int;
    it does not reference any certificate format or concrete Ramsey instance. -/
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

/-- Theorem 3b (abstract Farkas-infeasibility step, `omega` on three integers):
    If rhs <= ax and ax <= upper with upper < rhs, then False. This is the
    transitivity contradiction used by a Farkas argument, stated for arbitrary
    integers; it carries no formal connection to RAMSEY_DUAL certificates. -/
theorem theorem3_farkas_infeasible (ax rhs upper : Int)
    (hlower : rhs ≤ ax) (hupper : ax ≤ upper) (hgap : upper < rhs) : False := by
  omega

/-- Theorem 3c (negative-slack sign obstruction, integer arithmetic only):
    If s_0 < 0 and g_0 > 0, then C < C - s_0 * g_0. A single negative slack
    multiplier breaks the dual-bound closure shape; arithmetic fact only. -/
theorem theorem3_negative_slack_obstruction (C s0 g0 : Int)
    (hs : s0 < 0) (hg : 0 < g0) :
    C < C - s0 * g0 := by
  have hneg : s0 * g0 < 0 := Int.mul_neg_of_neg_of_pos hs hg
  omega

def witnessPsd (b : Nat) : Int := if b = 0 then 3 else 5
def witnessS (r : Nat) : Int := if r = 0 then 2 else 1
def witnessG (r : Nat) : Int := if r = 0 then 4 else 2

/-- Non-vacuity witness for Theorem 3: the dual-bound conjunct is obtained by
    instantiating `theorem3_sos_dual_bound` at `nBlocks = nSlack = 2`, `C = 100`,
    `psd = witnessPsd`, `s = witnessS`, `g = witnessG` (identity hypothesis `rfl`),
    and the negative-slack conjunct by instantiating
    `theorem3_negative_slack_obstruction` at `C = 100`, `s0 = -3`, `g0 = 4`.
    Only the side conditions and the bare numeric comparisons are `decide`d. -/
theorem nonvacuity_theorem3_dual :
    ((100 - sumTo 2 witnessPsd - sumTo 2 (fun r => witnessS r * witnessG r) ≤ (100 : Int)) ∧
     (∀ b, b < 2 → 0 ≤ witnessPsd b) ∧
     (∀ r, r < 2 → 0 ≤ witnessS r ∧ 0 ≤ witnessG r)) ∧
    ((7 : Int) < (10 : Int)) ∧
    ((-3 : Int) < 0 ∧ (0 : Int) < 4 ∧ (100 : Int) < 100 - (-3) * 4) := by
  have hpsd : ∀ b, b < 2 → 0 ≤ witnessPsd b := by
    intro b hb
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl <;> decide
  have hs : ∀ r, r < 2 → 0 ≤ witnessS r := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> decide
  have hg : ∀ r, r < 2 → 0 ≤ witnessG r := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;> decide
  have hbound :
      100 - sumTo 2 witnessPsd - sumTo 2 (fun r => witnessS r * witnessG r) ≤ (100 : Int) :=
    theorem3_sos_dual_bound 2 2 (100 : Int)
      (100 - sumTo 2 witnessPsd - sumTo 2 (fun r => witnessS r * witnessG r))
      witnessPsd witnessS witnessG rfl hpsd hs hg
  have hneg : (100 : Int) < 100 - (-3) * 4 :=
    theorem3_negative_slack_obstruction 100 (-3) 4 (by decide) (by decide)
  exact ⟨⟨hbound, hpsd, fun r hr => ⟨hs r hr, hg r hr⟩⟩, by decide,
    ⟨by decide, by decide, hneg⟩⟩

end FlagDual.DualSoundness
