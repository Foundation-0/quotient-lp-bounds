import Lean
import DeficitCredit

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
    unless (`DeficitCredit).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    declarations := declarations + 1
    let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    if let .thmInfo _ := info then
      if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
        theorems := theorems + 1
  if theorems == 0 then throwError "no theorem found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{theorems} theorems, {declarations} declarations, axioms within {allowed}"

#print axioms DeficitCredit.bait_never_cools
#print axioms DeficitCredit.streak_ge_bait
#print axioms DeficitCredit.streak_worstRatio
#print axioms DeficitCredit.deficit_cost_le
#print axioms DeficitCredit.no_bait_loop
#print axioms DeficitCredit.deficit_worstRatio
#print axioms DeficitCredit.entry_pred_optimal
#print axioms DeficitCredit.sharp_entry_iff
#print axioms DeficitCredit.Machine.floor_le
#print axioms DeficitCredit.Machine.floor_le_of_recovers
#print axioms DeficitCredit.deficit_reaches_floor_iff
#print axioms DeficitCredit.minimax_value
#print axioms DeficitCredit.minimax_std
#print axioms DeficitCredit.Machine.duality
#print axioms DeficitCredit.Machine.lipschitz_lift
#print axioms DeficitCredit.deficit_primal_dual
#print axioms DeficitCredit.deficit_worst_word
