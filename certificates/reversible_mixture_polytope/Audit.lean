import Lean
import RevPolytope

/-!
# Audit

Run with `lake env lean Audit.lean` after `lake build`. The audit reads the declarations from the
compiled library, so a new theorem cannot be missed. It fails if

* any declaration depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (this rejects `sorry`, `native_decide` and custom axioms),
* the library declares an axiom,
* the numbers of theorems, definitions, declarations or modules differ from the recorded ones, or
* one of the main statements written out below no longer matches the library.

It also plants three faults in a scratch environment, checks that each is caught, and discards them.
-/

open Lean Elab Command

/-- The axioms a declaration uses beyond the three standard ones. -/
def extraAxioms (name : Name) : CommandElabM (List Name) := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  return (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)

/-- Recorded numbers: written theorems, written definitions and structures, all compiled
declarations (including generated ones), modules. -/
def expected : Nat × Nat × Nat × Nat := (353, 90, 1841, 13)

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
    unless (`RevPolytope).isPrefixOf module do continue
    declarations := declarations + 1
    modules := modules.insert module
    if info matches .axiomInfo _ then bad := bad.push m!"{name} is an axiom"
    let extra ← extraAxioms name
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    let generated := name.isInternalDetail || env.isProjectionFn name || isAuxRecursor env name ||
      isNoConfusion env name || info.type.isConstOf ``Lean.ParserDescr
    if !generated && (← liftCoreM (findDeclarationRanges? name)).isSome then
      match info with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ | .inductInfo _ => definitions := definitions + 1
      | _ => pure ()
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  let found := (theorems, definitions, declarations, modules.size)
  unless found == expected do throwError "counts changed: found {found}, recorded {expected}"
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

/-! ## Main statements, written out -/

namespace RevPolytope

-- the barrier for one matrix, and its strict form for mixtures
example {N : Nat} {S P : Mat N} (h : Presents S P) {E : Rel N} {U : VSet N} (hE : Oriented E)
    (hU : ∃ i, U i = true) : score E U P ≤ (card U : Rat) - 1 := reversible_score_le h hE hU
example {N : Nat} {P : Mat N} (h : Conv Reversible P) {E : Rel N} {U : VSet N} (hE : Oriented E)
    (h3 : 3 ≤ card U) (hs : Strong E U) : score E U P < (card U : Rat) - 1 := conv_strong_lt h hE h3 hs
example {N : Nat} {P : Mat N} (h : Conv Reversible P) {k : Nat} (hk : 3 ≤ k) {c : Fin k → Fin N}
    (hc : ∀ a b, c a = c b → a = b) : ∑ a, P (c a) (c (nxt a)) < (k : Rat) - 1 := conv_cycle_lt h hk hc

-- strictly positive witnesses close to every forestal map
example {N : Nat} {f : Fin N → Fin N} (hf : Forestal f) {K : Rat} (hK : 1 ≤ K) :
    ∃ S P : Mat N, Presents S P ∧ (∀ i j, 0 < S i j) ∧
      ∀ i j, det f i j - P i j ≤ N / K ∧ P i j - det f i j ≤ N / K := height_witness hf hK

-- the polytope theorem for every `N`, its vertices, and the comparison with directed cycles
example (N : Nat) (P : Mat N) : (FN P ↔ Cl (Conv Reversible) P) ∧ (Cl (Conv Reversible) P ↔ TN P) :=
  reversible_mixture_polytope N P
example (N : Nat) : (vertices N).Nodup ∧ ∀ V, V ∈ vertices N ↔ IsVertex V := vertices_spec N
example : (vertices 2).length = 4 ∧ (vertices 3).length = 25 ∧ (vertices 4).length = 218 ∧
    (vertices 5).length = 2451 := ⟨vertices_two, vertices_three, vertices_four, vertices_five⟩
example (n : Nat) : score (gapRel (n + 4)) (gapSet (n + 4)) (gapMat (n + 4)) = 15 / 4 := gap_score n
example {N : Nat} (hN : 4 ≤ N) : (∀ P : Mat N, TN P → CN P) ∧ ∃ P : Mat N, CN P ∧ ¬ TN P :=
  TN_ssubset_CN hN
example {N : Nat} : (∀ P : Mat N, CN P ↔ TN P) ↔ N ≤ 3 := CN_eq_TN_iff

-- the triangle
example {a : Rat} : Realizable 3 1 a ↔ a = 1 / 2 := triangle_one
example {a : Rat} (h : Realizable 3 2 a) : 7 * a ^ 2 - 2 * a - 1 < 0 := triangle_two_terms h
example {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable 3 2 a ∧ b < a) ↔ 7 * b ^ 2 - 2 * b - 1 < 0 := triangle_two_terms_iff hb hb1
example : ∃ a, Realizable 3 2 a ∧ (204 : Rat) / 373 < a := ⟨_, triangle_witness⟩
example {m : Nat} (hm : 3 ≤ m) : IsUnattainedSup 3 m (2 / 3) := triangle_saturated hm

-- length four
example {a : Rat} : Realizable 4 1 a ↔ a = 1 / 2 := four_one
example : IsUnattainedSup 4 2 (4 / 7) := four_two
example : IsUnattainedSup 4 3 (2 / 3) := four_three
example {m : Nat} (hm : 4 ≤ m) : IsUnattainedSup 4 m (3 / 4) := four_saturated hm

-- length five
example {a : Rat} : Realizable 5 1 a ↔ a = 1 / 2 := five_one
example {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) : (∃ a, Realizable 5 2 a ∧ b < a) ↔
    2021 * b ^ 4 - 2964 * b ^ 3 + 1374 * b ^ 2 - 148 * b - 27 < 0 := five_two_iff hb hb1
example {b : Rat} : (∃ a, Realizable 5 3 a ∧ b < a) ↔ ∃ s : Rat, 0 < s ∧ s ≤ 1 ∧
    s ^ 6 + 3 * s ^ 3 + 3 * s ≤ 1 ∧ b < 1 - 1 / (3 + s ^ 2 * (1 + 2 * s ^ 3) / 3) := five_three_iff
example : IsUnattainedSup 5 4 (3 / 4) := five_four
example {m : Nat} (hm : 5 ≤ m) : IsUnattainedSup 5 m (4 / 5) := five_saturated hm

-- every length
example {k : Nat} (hk : 3 ≤ k) {s : Rat} (hs : 0 < s)
    (hp : 1 ≤ ((k - 1 : Nat) : Rat) * s ^ (k - 1 - 1) + (((k - 1 : Nat) : Rat) - 1) * s ^ (k - 1))
    {a : Rat} (h : Realizable k 2 a) :
    a < 1 - 1 / (2 + ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat)) := two_term_upper hk hs hp h
example {k : Nat} (hk : 3 ≤ k) {b : Rat} (hb : 1 / 2 < b) (hb1 : b < 1) :
    (∃ a, Realizable k 2 a ∧ b < a) ↔
      ((k - 1 : Nat) : Rat) ^ (k - 1) * b * (2 * b - 1) ^ (k - 2) <
        (((k - 1 : Nat) : Rat) - 1) ^ (k - 2) * (1 - b) ^ (k - 1) := two_term_closed hk hb hb1
example {k m : Nat} (hk : 3 ≤ k) (h2 : k + 2 ≤ 2 * m) (hmk : m ≤ k) :
    IsUnattainedSup k m (1 - 1 / (m : Rat)) := linear_range hk h2 hmk
example {k m : Nat} (hk : 3 ≤ k) (hkm : k ≤ m) : IsUnattainedSup k m (1 - 1 / (k : Rat)) :=
  saturated_range hk hkm
example {k m : Nat} (hk : 3 ≤ k) (hmk : m < k) :
    ∃ θ, θ < 1 - 1 / (k : Rat) ∧ ∀ a, Realizable k m a → a < θ := gap_of_few_terms hk hmk
example {k m : Nat} (hk : 3 ≤ k) :
    (∀ b, b < 1 - 1 / (k : Rat) → ∃ a, Realizable k m a ∧ b < a) ↔ k ≤ m := approach_iff hk

end RevPolytope

#print axioms RevPolytope.reversible_score_le
#print axioms RevPolytope.conv_strong_lt
#print axioms RevPolytope.height_witness
#print axioms RevPolytope.reversible_mixture_polytope
#print axioms RevPolytope.extreme_iff
#print axioms RevPolytope.vertices_five
#print axioms RevPolytope.eleven_facets
#print axioms RevPolytope.halfTri_pairs
#print axioms RevPolytope.TN_ssubset_CN
#print axioms RevPolytope.triangle_two_terms_iff
#print axioms RevPolytope.triangle_direct
#print axioms RevPolytope.triangle_witness
#print axioms RevPolytope.upper_law
#print axioms RevPolytope.lower_law
#print axioms RevPolytope.two_term_closed
#print axioms RevPolytope.linear_range
#print axioms RevPolytope.saturated_range
#print axioms RevPolytope.four_two
#print axioms RevPolytope.five_three_iff
#print axioms RevPolytope.approach_iff
