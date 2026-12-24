import Lean
import ScaledCreditCoupling

/-!
Fails unless every declaration of the library uses only the three standard axioms, and unless the
library itself declares no axiom. The list is read from the compiled library, so a new theorem
cannot be missed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut declarations : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`ScaledCreditCoupling).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    declarations := declarations + 1
    if let .axiomInfo _ := info then bad := bad.push m!"{name} is an axiom"
    let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    if let .thmInfo _ := info then
      if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
        theorems := theorems + 1
  if theorems == 0 then throwError "no theorem found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{theorems} theorems, {declarations} declarations, axioms within {allowed}"

#print axioms ScaledCreditCoupling.Setup.safe_cost_le
#print axioms ScaledCreditCoupling.Setup.safe_loop_le
#print axioms ScaledCreditCoupling.Setup.safe_worstRatio
#print axioms ScaledCreditCoupling.Player.floor_le
#print axioms ScaledCreditCoupling.Setup.minimax_value
#print axioms ScaledCreditCoupling.streak_eight_fifths
#print axioms ScaledCreditCoupling.stepwise_worstRatio
#print axioms ScaledCreditCoupling.breach_worstRatio
#print axioms ScaledCreditCoupling.steep_separation
#print axioms ScaledCreditCoupling.two_point_eq_iff
#print axioms ScaledCreditCoupling.two_sided_range
#print axioms ScaledCreditCoupling.one_sided_range
#print axioms ScaledCreditCoupling.coupling_identity
#print axioms ScaledCreditCoupling.lead_stable
#print axioms ScaledCreditCoupling.Renewal.unimodal
#print axioms ScaledCreditCoupling.Renewal.jump_values
#print axioms ScaledCreditCoupling.Renewal.ratio_of_means
#print axioms ScaledCreditCoupling.trace_error_eq_iff
#print axioms ScaledCreditCoupling.ThreeBlocks.nested
#print axioms ScaledCreditCoupling.ThreeBlocks.monotone
#print axioms ScaledCreditCoupling.SchurExample.rank_one_ge
#print axioms ScaledCreditCoupling.cayley_exists
#print axioms ScaledCreditCoupling.effect_ratio
