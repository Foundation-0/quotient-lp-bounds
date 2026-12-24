import Lean
import QuotientDichotomy

/-!
Axiom audit. Run with `lake env lean Audit.lean`.
It walks every declaration of the `QuotientDichotomy` namespace and fails if one of them is an
axiom or depends on anything besides `propext`, `Classical.choice` and `Quot.sound`. A `sorry`
anywhere shows up as the axiom `sorryAx` and is rejected.
-/

open Lean Elab Command

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut theorems := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    if (`QuotientDichotomy).isPrefixOf name then
      if info matches .axiomInfo _ then throwError "axiom declared: {name}"
      let axs ← liftCoreM (collectAxioms name)
      for a in axs do
        unless allowed.contains a do throwError "{name} depends on {a}"
        used := used.insert a
      if (info matches .thmInfo _) && !name.isInternalDetail then theorems := theorems + 1
  if theorems == 0 then throwError "nothing was audited"
  logInfo m!"audited {theorems} theorems, axioms used: {used.toList}"

namespace QuotientDichotomy

/-! The results hold in every linearly ordered field. These instances confirm that `Rat` is one. -/

example {p q : Nat} {E : Fin p → Fin q → Prop} {F : Fin p → Fin q → Rat} {a : Fin p → Rat}
    {b : Fin q → Rat} (T : Transport E F a b) := growth_trichotomy T
example {m : Nat} (hm : 2 ≤ m) := chain_modulus (K := Rat) hm
example (C : Nat) := quotient_diameter_fails Rat C
example := triangular_degree_two (K := Rat)
example {L R : Nat} (hR : 0 < R) {r d : Rat} (hr : 0 ≤ r) (hd : 0 ≤ d) := cooldown_iff_mul (L := L) hR hr hd
example {L R : Nat} (hR : 0 < R) {r d : Int} (hr : 0 ≤ r) (hd : 0 ≤ d) := cooldown_iff (L := L) hR hr hd
example (L : Nat) (D : Nat → Bool) (E : List (Arc Nat Rat)) (vs : List Nat) := capped_deletion L D E vs
example {n : Nat} (hn : 0 < n) (P g M : Rat) (m : Nat) := clamp_threshold hn P g M m

end QuotientDichotomy

#print axioms QuotientDichotomy.two_loops_defeat_minimum
#print axioms QuotientDichotomy.signed_pull
#print axioms QuotientDichotomy.signed_quotient_need_not_reflect
#print axioms QuotientDichotomy.gauge_iff
#print axioms QuotientDichotomy.finite_fiber_descent
#print axioms QuotientDichotomy.ray_defeats_descent
#print axioms QuotientDichotomy.capped_ray_defeats_descent
#print axioms QuotientDichotomy.cooldown_iff
#print axioms QuotientDichotomy.path_bound
#print axioms QuotientDichotomy.path_bound_matrix
#print axioms QuotientDichotomy.quadratic_growth
#print axioms QuotientDichotomy.linear_bound
#print axioms QuotientDichotomy.strong_iff_no_tight_cut
#print axioms QuotientDichotomy.tight_ray
#print axioms QuotientDichotomy.flat_family
#print axioms QuotientDichotomy.growth_trichotomy
#print axioms QuotientDichotomy.chain_lower
#print axioms QuotientDichotomy.chain_family
#print axioms QuotientDichotomy.chain_modulus
#print axioms QuotientDichotomy.quotient_diameter_fails
#print axioms QuotientDichotomy.triangular_degree_two
#print axioms QuotientDichotomy.deletion_iff_hits_simple
#print axioms QuotientDichotomy.capped_deletion
#print axioms QuotientDichotomy.zeroing_leaves_bad_cycle
#print axioms QuotientDichotomy.zeroing_creates_bad_cycle
#print axioms QuotientDichotomy.capped_zeroing_creates
#print axioms QuotientDichotomy.base_simple_cycles_miss
#print axioms QuotientDichotomy.clamp_threshold
#print axioms QuotientDichotomy.old_threshold_fails
#print axioms QuotientDichotomy.strong_lump_loses_entropy
#print axioms QuotientDichotomy.deterministic_merge_loses_entropy
#print axioms QuotientDichotomy.split_forecasts
#print axioms QuotientDichotomy.split_entropy
#print axioms QuotientDichotomy.order_two_sufficient
