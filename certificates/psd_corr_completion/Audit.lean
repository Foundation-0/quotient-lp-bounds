import Lean
import PsdCorrCompletion

/-!
# Audit

Run with `lake env lean Audit.lean` after `lake build`. The audit reads the declarations from the
compiled library, so a new theorem cannot be missed. It prints the axioms of every written theorem
and fails if

* any declaration depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (this rejects `sorry`, `native_decide` and custom axioms),
* the library declares an axiom, or an `unsafe`, `partial`, `opaque` or `implemented_by` definition,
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
def expected : Nat × Nat × Nat × Nat := (166, 78, 877, 7)

run_cmd do
  let env ← getEnv
  let mut theorems : Array Name := #[]
  let mut definitions : Nat := 0
  let mut declarations : Nat := 0
  let mut modules : NameSet := {}
  let mut bad : Array MessageData := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless (`PsdCorrCompletion).isPrefixOf module do continue
    declarations := declarations + 1
    modules := modules.insert module
    if info matches .axiomInfo _ then bad := bad.push m!"{name} is an axiom"
    if info matches .opaqueInfo _ then bad := bad.push m!"{name} is opaque"
    -- the compiler adds one `_unsafe_rec` helper per recursive definition; no proof can use it
    let helper := name matches .str _ "_unsafe_rec"
    if !helper && (info.isUnsafe || info.isPartial) then bad := bad.push m!"{name} is unsafe or partial"
    if (Compiler.getImplementedBy? env name).isSome then bad := bad.push m!"{name} is replaced"
    let extra ← extraAxioms name
    unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
    let generated := name.isInternalDetail || env.isProjectionFn name || isAuxRecursor env name ||
      isNoConfusion env name || info.type.isConstOf ``Lean.ParserDescr
    if !generated && (← liftCoreM (findDeclarationRanges? name)).isSome then
      match info with
      | .thmInfo _ => theorems := theorems.push name
      | .defnInfo _ | .inductInfo _ => definitions := definitions + 1
      | _ => pure ()
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  for name in theorems.qsort Name.lt do
    elabCommand (← `(#print axioms $(mkIdent name)))
  let found := (theorems.size, definitions, declarations, modules.size)
  unless found == expected do throwError "counts changed: found {found}, recorded {expected}"
  logInfo m!"{theorems.size} theorems, {definitions} definitions, {declarations} declarations in {modules.size} modules; no axioms beyond propext, Classical.choice, Quot.sound"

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

namespace PsdCorrCompletion

section
variable {m n k : Nat}

-- the definitions behind every statement
example (A : Mat n) : IsPsd A ↔
    (∀ i j, A i j = A j i) ∧ ∀ v : Fin n → Rat, 0 ≤ ∑ i, ∑ j, (v i * A i j * v j) := Iff.rfl
example (E : Mask n) (M : Mat n) : Completable E M ↔
    ∃ X, IsPsd X ∧ (∀ i, X i i = 1) ∧ ∀ i j, E i j = true → X i j = M i j :=
  ⟨fun ⟨X, h⟩ => ⟨X, h.psd, h.diag, h.agrees⟩, fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3⟩⟩

-- certificates and what they bound
example {E : Mask n} {l : List (Rat × Vec n)} (hl : ∀ t, t ∈ l → 0 ≤ t.1)
    (hZ : Supported E (sosMat l)) {M : Mat n} (hneg : frobInner (sosMat l) M < 0) {X : Mat n}
    (hX : Agrees E M X) : ¬ IsPsd X := sos_dual_infeasibility hl hZ hneg hX
example {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l) (hZ : Supported E (sosMat l))
    {M : Mat n} (hM : IsUnitDiag M) (hneg : frobInner (sosMat l) M < 0) (s : Rat)
    (hs : Completable E (shrink s M)) :
    s * (trace (sosMat l) - frobInner (sosMat l) M) ≤ trace (sosMat l) :=
  (dual_frob_and_shrinkage_bounds hl hZ hM hneg).2 s hs
example {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l) (hZ : Supported E (sosMat l))
    {M : Mat n} (hM : IsUnitDiag M) (hneg : frobInner (sosMat l) M < 0) (X : Mat n)
    (h1 : IsPsd X) (h2 : IsUnitDiag X) :
    frobInner (sosMat l) M * frobInner (sosMat l) M ≤ frobNormSq (offDiag (sosMat l)) *
      frobNormSq (onMask E (offDiag fun i j => X i j - M i j)) :=
  (dual_frob_and_shrinkage_bounds hl hZ hM hneg).1 X h1 h2
example (A : Mat n) : IsPsd A ↔ IsSym A ∧ psdTest A = true := isPsd_iff A
example (A : Mat n) : IsPd A ↔ IsSym A ∧ pdTest A = true := isPd_iff A

-- cycles
example (a b c d : Rat) : (a * b - c * d) * (a * b - c * d) - (1 - a * a) * (1 - b * b) -
    (1 - c * c) * (1 - d * d) = -(2 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)) :=
  c4_poly_identity a b c d
example (a b c d : Rat) : Completable c4Mask (c4Partial a b c d) ↔
    (a * a ≤ 1 ∧ b * b ≤ 1 ∧ c * c ≤ 1 ∧ d * d ≤ 1) ∧
      (0 ≤ c4Phi a b c d ∨ 0 ≤ c4Delta a b c d) := c4_completable_iff a b c d
example {a b c d x : Rat} (hx : x * x < 1)
    (h1 : 0 ≤ 1 + 2 * a * b * x - a * a - b * b - x * x)
    (h2 : 0 ≤ 1 + 2 * c * d * x - c * c - d * d - x * x) :
    IsPsd (mat [[1, a, x, d], [a, 1, b, (a * d + b * c - (a * c + b * d) * x) / (1 - x * x)],
      [x, b, 1, c], [d, (a * d + b * c - (a * c + b * d) * x) / (1 - x * x), c, 1]] : Mat 4) :=
  (c4_primal_cond_indep_psd hx h1 h2).psd
example (s : Rat) (h : Completable c4Mask (shrink s
    (c4Partial (3 / 4) (3 / 4) (3 / 4) (-(3 / 4))))) : s ≤ 17 / 18 ∧ s ≤ 33 / 35 :=
  c4_frustrated_dual_family.2.2.2 s h
example (r : Rat) (hr : 1 / 2 ≤ r) : frobInner (sosMat (c5Terms r)) (c5Partial r) =
    -4 * r * (r + 1) * (4 * (r * r) - 2 * r - 1) := (c5_chebyshev_sos_refutation.1 r hr).2.2.1
example : ¬ Completable c5Mask (c5Partial (5 / 6)) := c5_chebyshev_sos_refutation.2.2.1
example (a : Fin 5) : StrictlyCompletable (pick c5Mask (skip a))
    (pick (c5Partial (5 / 6)) (skip a)) := c5_chebyshev_sos_refutation.2.2.2.1 a
example : Completable c5Mask (c5Partial (4 / 5)) := c5_chebyshev_sos_refutation.2.2.2.2

-- cross blocks
example {W : RectMask m n} {A : Mat m} {B : Mat n} {M X : Rect m n} (U : Fin k → Vec m)
    (V : Fin k → Vec n) (hS : Supported W fun i j => ∑ a, (U a i * V a j)) (hX : Agrees W M X)
    (hP : IsPsd (block A X B)) :
    (∑ a, bilin (U a) M (V a)) * (∑ a, bilin (U a) M (V a)) ≤
      (∑ a, quadForm A (U a)) * ∑ a, quadForm B (V a) := cross_ld_zero_sqrt_wall U V hS hX hP
example {W : RectMask m n} {l : List (Rat × Vec (m + n))} (hl : Weighted l)
    (hS : Supported W (cross (sosMat l))) (hC : 0 < frobNormSq (cross (sosMat l)))
    (A : Mat m) (B : Mat n) (M : Rect m n) (t : Rat) :
    frobInner (sosMat l) (block A (fun i j => M i j + t * cross (sosMat l) i j) B) =
      frobInner (sosMat l) (block A M B) + 2 * t * frobNormSq (cross (sosMat l)) :=
  (cross_ld_per_locus_descent hl hS hC A B M).1 t

-- the two families of order six and the unequal blocks
example {ρ : Rat} (h1 : -1 / 2 < ρ) (h2 : ρ < 1) (r : Rat) :
    Completable (blockMask offMask) (symPartial ρ r) ↔ -(2 + ρ) ≤ 3 * r ∧ 3 * r ≤ 2 + ρ :=
  sym6_completable_iff h1 h2 r
example : (∀ k, IsPd (pick (symPartial 0 (7 / 10)) (clique k))) ∧
    ¬ Completable (blockMask offMask) (symPartial 0 (7 / 10)) := sym6_cross_ld_exact_gap.2.2.1
example : (∀ k, IsPd (pick (symPartial (1 / 4) (39 / 50)) (clique k))) ∧
    ¬ Completable (blockMask offMask) (symPartial (1 / 4) (39 / 50)) :=
  sym6_cross_ld_exact_gap.2.2.2
example {ρ : Rat} (h1 : -1 / 2 ≤ ρ) (h2 : ρ < 1) (r : Rat) :
    Completable (blockMask offMask) (curlPartial ρ r) ↔ 3 * (r * r) ≤ (1 - ρ) * (1 - ρ) :=
  skew6_completable_iff h1 h2 r
example : (∀ a, StrictlyCompletable (pick (blockMask offMask) (keep a))
      (pick (curlPartial 0 (3 / 5)) (keep a))) ∧
    ¬ Completable (blockMask offMask) (curlPartial 0 (3 / 5)) :=
  ⟨skew6_all_5x5_local_vs_6x6_global.2.1.1, skew6_all_5x5_local_vs_6x6_global.2.1.2.2.1⟩
example : (∀ a, StrictlyCompletable (pick (blockMask offMask) (keep a))
      (pick (curlPartial (1 / 4) (9 / 20)) (keep a))) ∧
    ¬ Completable (blockMask offMask) (curlPartial (1 / 4) (9 / 20)) :=
  ⟨skew6_all_5x5_local_vs_6x6_global.2.2.1, skew6_all_5x5_local_vs_6x6_global.2.2.2.2⟩
example (s : Rat) (h : Completable (blockMask offMask) (curlPartial 0 (s * (3 / 5)))) :
    s ≤ 485 / 504 := (skew6_all_5x5_local_vs_6x6_global.2.1.2.2.2 s h).2
example : IsPd (toepPartial (7 / 25)) ∧ (∀ k, IsPd (pick (toepPartial (29 / 100)) (clique k))) ∧
    ¬ Completable (blockMask offMask) (toepPartial (29 / 100)) :=
  ⟨toeplitz_ar1_hetero_bracket.1, toeplitz_ar1_hetero_bracket.2.1.1,
    toeplitz_ar1_hetero_bracket.2.2.1 _ (by decide +kernel)⟩

-- hidden correlations that must be negative
example {r : Rat} (h1 : -1 < r) (h2 : r < 1) (e y : Rat) : IsPsd (band r e y) ↔
    (r + e) * (r + e) ≤ (1 + y) * (1 + r) ∧ (r - e) * (r - e) ≤ (1 - y) * (1 - r) :=
  band_psd_iff h1 h2 e y
example (X : Mat 4) (h1 : IsPsd X) (h2 : Agrees endMask4 (band (2 / 3) (1 / 24) 0) X) :
    X 0 3 ≤ -11 / 64 := mandatory_negativity_sharp_dim4.2.2.2.2.1.2.2 X h1 h2
example (X : Rect 3 3) (h1 : Agrees offMask (symCross (3 / 5) 0 0 0) X)
    (h2 : IsPsd (block (equi 0) X (equi 0))) : (X 0 0 + X 1 1 + X 2 2) / 3 ≤ -1 / 5 :=
  mandatory_negativity_sharp_dim4.2.2.2.2.2.2 X h1 h2

end

end PsdCorrCompletion
