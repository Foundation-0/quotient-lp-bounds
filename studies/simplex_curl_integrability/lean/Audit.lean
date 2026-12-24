import Lean
import SimplexCurl

/-!
Fails unless every declaration of the library uses only the three standard axioms.
The list is read from the compiled library, so a new theorem cannot be missed.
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
    unless (`SimplexCurl).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    declarations := declarations + 1
    let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    if let .thmInfo _ := info then
      if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
        theorems := theorems + 1
  if theorems == 0 then throwError "no theorem found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{theorems} theorems, {declarations} declarations, axioms within {allowed}"

#print axioms SimplexCurl.zeroCurl_equivalences
#print axioms SimplexCurl.zeroCurl_iff_potential
#print axioms SimplexCurl.no_potential_near
#print axioms SimplexCurl.zeroCurl_twoValued_iff
#print axioms SimplexCurl.reversible_iff_cycleGap
#print axioms SimplexCurl.all_mixtures_reversible_iff
#print axioms SimplexCurl.mixture_never_reversible
#print axioms SimplexCurl.mixture_no_weightedPotential
#print axioms SimplexCurl.weightedPotential_three_iff
#print axioms SimplexCurl.act_skewHalf_sq
#print axioms SimplexCurl.step_grows_iff
#print axioms SimplexCurl.no_fixed_direction
