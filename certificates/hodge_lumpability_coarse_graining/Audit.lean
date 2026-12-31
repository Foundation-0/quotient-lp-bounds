import Lean
import DeepCoarseGraining

/-!
# Axiom audit

Run with `lake env lean Audit.lean`. The list of declarations is read from the compiled
library, so a new theorem cannot be missed. The audit fails if any declaration depends on anything
besides `propext`, `Classical.choice` and `Quot.sound`. It then plants three faults in a scratch
environment, checks that each one is caught, and discards them.
-/

open Lean Elab Command

/-- The axioms a declaration uses beyond the three standard ones. -/
def extraAxioms (name : Name) : CommandElabM (List Name) := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  return (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)

run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut declarations : Nat := 0
  let mut modules : NameSet := {}
  let mut bad : Array MessageData := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless (`DeepCoarseGraining).isPrefixOf module do continue
    declarations := declarations + 1
    modules := modules.insert module
    let extra ← extraAxioms name
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
      match info with
      | ConstantInfo.thmInfo _ => theorems := theorems + 1
      | ConstantInfo.defnInfo _ | ConstantInfo.inductInfo _ => definitions := definitions + 1
      | _ => pure ()
  if theorems == 0 then throwError "no theorem found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{theorems} theorems, {definitions} definitions, {declarations} declarations in {modules.size} modules; no axioms beyond propext, Classical.choice, Quot.sound"

/-! ## Planted faults -/

/-- Elaborates planted commands, reports what the audit sees in `name`, and restores the state. -/
def plantedExtras (cmds : List (TSyntax `command)) (name : Name) : CommandElabM (List Name) := do
  let saved ← get
  for c in cmds do elabCommand c
  unless (← getEnv).contains name do throwError "the fault {name} was not planted"
  let extra ← extraAxioms name
  set saved
  return extra

run_cmd do
  let s ← plantedExtras [← `(theorem $(mkIdent `plantedSorry) : (1 : Nat) = 2 := sorry)] `plantedSorry
  let a ← plantedExtras [← `(axiom $(mkIdent `plantedAxiom) : (1 : Nat) = 2),
    ← `(theorem $(mkIdent `plantedUse) : (1 : Nat) = 2 := $(mkIdent `plantedAxiom))] `plantedUse
  let n ← plantedExtras [← `(theorem $(mkIdent `plantedNative) : (3 : Nat) * 7 = 21 := by
    native_decide)] `plantedNative
  let ok ← plantedExtras [← `(theorem $(mkIdent `plantedHonest) : (3 : Nat) * 7 = 21 := by
    decide)] `plantedHonest
  if s.isEmpty then throwError "a planted sorry was not caught"
  if a.isEmpty then throwError "a planted axiom was not caught"
  if n.isEmpty then throwError "a planted native_decide was not caught"
  unless ok.isEmpty do throwError "an honest proof was rejected"
  logInfo m!"planted faults caught: sorry {s}, axiom {a}, native_decide {n}"

/-! ## Main theorems -/

open DeepCoarseGraining Chain

#print axioms hodge_split
#print axioms hodge_unique
#print axioms hodge_orthogonal
#print axioms hodge_pythagoras
#print axioms jensen_contraction
#print axioms weighted_cs
#print axioms hs_cs
#print axioms hsq_mul_le
#print axioms projQ_idem
#print axioms projQ_selfAdjoint
#print axioms adj_quot
#print axioms defect_two
#print axioms hodge_block
#print axioms hodge_block_parts
#print axioms trace_law
#print axioms parallelogram_law
#print axioms asymmetry_law
#print axioms product_bound
#print axioms leaks_zero_iff_defects
#print axioms commute_iff_leaks_zero
#print axioms Lfwd_zero_iff
#print axioms trace_curlScale
#print axioms curl_cancellation
#print axioms renewal_identity
#print axioms rollout_bound_mixing
#print axioms rollout_bound
#print axioms defect_zero_of_lumpable
#print axioms lossless
#print axioms sameLaw_leaks_zero
#print axioms S1_idempotent
#print axioms nilpotent_inverse
#print axioms schur_eq_follow
#print axioms schur_none
#print axioms schur_row
#print axioms subdivision_power
#print axioms Tdet_fixed_iff
#print axioms star_idempotent
#print axioms Tdet_not_idempotent
#print axioms S1_forward_not_idempotent
#print axioms varG2_T
#print axioms varG2_S
#print axioms varG2_TS
#print axioms varG2_TST
#print axioms strict_separation
#print axioms l1_sq_le_chi2
#print axioms l1_avg_sq_le
#print axioms chi2_zero_iff
#print axioms quot_reversible
#print axioms schur_reversible
#print axioms cutChain_valid
#print axioms cut_chi2
#print axioms cut_trace
#print axioms cut_interior
#print axioms cut_boundary
#print axioms cut_ratios
#print axioms reversible_triangle
#print axioms G3curl_sum
#print axioms G3curl_not_mixture
#print axioms cycle4_witness
#print axioms fwd_witness
#print axioms fwd_scaling
#print axioms fwd_all_times
#print axioms late_witness
#print axioms blind_witness
#print axioms freq_greedy
#print axioms freq_exact
#print axioms freq_exact_all_times
#print axioms bracket_entropies
#print axioms bracket_rate
#print axioms bracket_cut_open
#print axioms bracket_cut_close
#print axioms bracket_excess
#print axioms bracket_quotient
