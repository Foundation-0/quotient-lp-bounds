import Lean
import GrandBraid

/-!
# Axiom audit

Run with `lake env lean GrandBraid/Audit.lean`. The list of declarations is read from the compiled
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
    unless (`GrandBraid).isPrefixOf module do continue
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

namespace GrandBraid

#print axioms gap_eq_hinges
#print axioms inverse_zero_gauge
#print axioms multiplicative_inverse
#print axioms gap_zero_tails
#print axioms trapezoids_eq_area
#print axioms area_eq_signed_sum
#print axioms gap_all_iff_perm
#print axioms linProd_all_iff_perm
#print axioms tests_suffice
#print axioms flips_lt_length
#print axioms overlap_sandwich
#print axioms cycle_sandwich
#print axioms sparse_all_iff_offset_zero_perm
#print axioms tropical_iff_ordinary
#print axioms dense_pref_lift
#print axioms sparse_pref_lift
#print axioms sparse_tie
#print axioms separate_normalization_reverses
#print axioms sharp_threshold
#print axioms sandwich_optimal
#print axioms base_two_fails
#print axioms least_base_triangle
#print axioms HasDim.unique
#print axioms compatible_iff_union
#print axioms stratum_dim
#print axioms strata_count
#print axioms strata_345
#print axioms orbit_counts
#print axioms triangle_four_cases
#print axioms joint_dim
#print axioms maximal_iff
#print axioms joint_distinct
#print axioms diamond_census
#print axioms domino_census
#print axioms simultaneous_balance_iff
#print axioms different_matchings_coexist
#print axioms realize_cycle
#print axioms triangle_exactly_one
#print axioms triangle_flip_support
#print axioms triangle_dense
#print axioms cofinite_obstruction
#print axioms square_exactly_two
#print axioms pentagon_exactly_three
#print axioms two_kernel_max_flips
#print axioms stochastic_max_flips
#print axioms path_flips_le
#print axioms affine_exactly_three
#print axioms quadratic_exactly_six
#print axioms tropical_two_kernel
#print axioms max_pair_iff_step
#print axioms fiberMax_eq
#print axioms fiberMax_adjusted_symm
#print axioms quotient_loses_potential
#print axioms free_rank_le_two
#print axioms nonneg_two_iff_symmetric_support
#print axioms convex_two_margin_le_half
#print axioms convex_rank_three_3
#print axioms convex_rank_three_4
#print axioms free_two_convex_three
#print axioms offdiag_interpolate
#print axioms two_kernels_realize_orders
#print axioms four_simultaneous_triangles
#print axioms five_cycle
#print axioms one_to_two

end GrandBraid
