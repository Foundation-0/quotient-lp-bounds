import Lean
import HallGrassmannian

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
def expected : Nat × Nat × Nat × Nat := (472, 172, 2000, 17)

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
    unless (`HallGrassmannian).isPrefixOf module do continue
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

namespace HallGrassmannian

section
variable {m n r k : Nat}

-- rank one: the wall, the exact step at a tight cut, equivalence and unique recovery
example {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N) (hu : nsq u = N)
    (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) (S : Sel m) :
    nsq (cutVec N u S) = N * (share N u S * (1 - share N u S)) ∧
      nsq (cutVec N v (nbhd Ω S)) =
        N * (share N v (nbhd Ω S) * (1 - share N v (nbhd Ω S))) ∧
      dot (cutVec N u S) (mv (resid u v N Y) (cutVec N v (nbhd Ω S))) =
        N * (share N u S * (1 - share N v (nbhd Ω S))) := cut_test_vectors hN hu hv hY S
example {p q t a : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha0 : 0 < a) (ha1 : a < 1)
    (htr : p * p + q * q = 1 - 2 * t * (a * (1 - a)) + t * t * (a * (1 - a)))
    (hdet : p * q * (p * q) = t * t * ((a * (1 - a)) * ((1 - a) * a))) (ht : t < 0) :
    (p + q) * (p + q) - 1 = a * (1 - a) * (t * t - 4 * t) :=
  (tight_step hp hq ha0 ha1 htr hdet).2.1 ht
example {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N) :
    (WeakHall Ω (sqv u) (sqv v) ↔ ∃ Z, Routing Ω (sqv u) (sqv v) Z) ∧
      (WeakHall Ω (sqv u) (sqv v) ↔ ∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1) ∧
      (WeakHall Ω (sqv u) (sqv v) ↔ ∀ X, Agrees Ω u v X → ¬ NucLt X N) :=
  hall_operator_equivalence hp
example {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N) :
    (∀ X, Agrees Ω u v X → NucLe X N → X = outer u v) ↔
      Connected Ω ∧ WeakHall Ω (sqv u) (sqv v) := unique_iff_connected_hall hp

-- signs: stars and the skew example
example : SignedOpt (starMask 2) (starVec (1 / 3) (2 / 3) 2) (starVec (1 / 3) (2 / 3) 2) 1
      (4 / 5 * (4 / 5)) ∧
    NonnegOpt (starMask 2) (starVec (1 / 3) (2 / 3) 2) (starVec (1 / 3) (2 / 3) 2) 1
      (7 / 8 * (7 / 8)) := ⟨star_one_ninth.1, star_one_ninth.2.1⟩
example {d : Nat} (hd : 3 ≤ d) :
    SignedOpt (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1)
        ((d / (d + 2) : Rat) * (d / (d + 2))) ∧
      NonnegOpt (starMask d) (ones (d + 1)) (ones (d + 1)) (d + 1)
        (((d - 1) / d : Rat) * ((d - 1) / d)) ∧ (d / (d + 2) : Rat) < (d - 1) / d :=
  uniform_star_optima hd
example {τ : Rat} (hτ : 0 ≤ τ) : (∃ Y', SkewCert Y' ∧ SkewBound Y' (τ * τ)) ↔
    8 ≤ 13 * (τ * τ) + 4 * τ := skew_signed_iff hτ
example {s : Rat} : (∃ Y', SkewCert Y' ∧ (∀ i j, 0 ≤ Y' i j) ∧ SkewBound Y' s) ↔ 25 / 48 ≤ s :=
  skew_nonneg_iff

-- block designs
example {v k lam : Nat} {Ω : Mask v v} (h : IsBibd Ω k lam) (i j : Fin v) :
    mm (inc Ω) (tr (inc Ω)) i j = (k - lam) * one i j + lam := h.2 i j
example {v k : Nat} {Ω : Mask v v} (hk : 0 < k) (hkv : k < v) (h : Regular Ω k) :
    (∃ Y, IsCert Ω (ones v) (ones v) Y ∧
      BoundSq (resid (ones v) (ones v) v Y) (((v : Rat) - k) / ((v - 1) * k))) ↔
        ∃ lam, IsBibd Ω k lam := wall_attained_iff_bibd hk hkv h
example : SignedOpt cycleEight (ones 4) (ones 4) 4 (1 / 2) := cycleEight_gap.1

-- every rank: the matrix wall, the descent identity, necessity of the Loewner condition
example {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : mm (tr U) U = one)
    (hV : mm (tr V) V = one) {Y : Mat m n} (hY : FrameCert Ω U V Y) (S : Sel m) (c d : Vec r) :
    nsq (frameCut U S c) = dot c (mv (mm (compress U S) (one - compress U S)) c) ∧
      nsq (frameCut V (nbhd Ω S) d) =
        dot d (mv (mm (compress V (nbhd Ω S)) (one - compress V (nbhd Ω S))) d) ∧
      dot (frameCut U S c) (mv (frameResid U V Y) (frameCut V (nbhd Ω S) d)) =
        dot c (mv (mm (compress U S) (one - compress V (nbhd Ω S))) d) :=
  grassmannian_wall hU hV hY S c d
example {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) (S : Sel m) (T : Sel n)
    (z : Vec r) :
    2 * dot (res S (mv U z)) (mv (mm U (tr V)) (res (compl T) (mv V z))) -
        nsq (normalPart U (res S (mv U z))) - nsq (normalPart V (res (compl T) (mv V z))) =
      dot z (mv (compress U S - compress V T) z) + nsq (mv (compress U S - compress V T) z) :=
  descent_identity hU hV S T z
example {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) (S : Sel m)
    (z : Vec r) (hz : 0 < dot z (mv (compress U S - compress V (nbhd Ω S)) z)) :
    ∃ X, FrameAgrees Ω U V X ∧ NucLt X r := violating_vector_descent hU hV S z hz
example {A B OA OB : Mat r r} (hA : IsOdds A OA) (hB : IsOdds B OB) :
    mm (mm (one - B) (OB - OA)) (one - A) = B - A := resolvent_identity hA hB
example {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (hW : BoundSq (frameResid U V Y) 1) (S : Sel m) :
    LoewnerLE (compress U S) (compress V (nbhd Ω S)) := weak_matrix_hall hU hV hY hW S

-- rank two: the cut test holds strictly and recovery fails
example : (∀ i j, rectMask i j = false ↔ (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1)) ∧
    ((List.finRange 3).map fun i => ((List.finRange 4).filter (rectMask i)).length).sum = 10 :=
  ⟨by decide, rect_observed⟩
example (S : Sel 3) (x : Vec 3) (y : Vec 4) :
    dot (res S x) (mv (mm rectU (tr rectV)) (res (compl (nbhd rectMask S)) y)) *
        dot (res S x) (mv (mm rectU (tr rectV)) (res (compl (nbhd rectMask S)) y)) ≤
      3 / 4 * (3 / 4) * (nsq (normalPart rectU (res S x)) *
        nsq (normalPart rectV (res (compl (nbhd rectMask S)) y))) := rect_cut_wall S x y
example (S : Sel 3) (h : ∃ i j, S i = true ∧ nbhd rectMask S j = false) :
    LoewnerLT (compress rectU S) (compress rectV (nbhd rectMask S)) := rect_strict_hall S h
example : (∃ Y, FrameCert rectMask rectU rectV Y ∧ BoundSq (frameResid rectU rectV Y) (9 / 8)) ∧
    ∀ Y t, FrameCert rectMask rectU rectV Y → BoundSq (frameResid rectU rectV Y) t → 9 / 8 ≤ t :=
  rect_optimum
example : FrameAgrees rectMask rectU rectV (mm rectL (tr rectR)) ∧
    (fsq rectL + fsq rectR) / 2 = 307147 / 153600 ∧ (307147 / 153600 : Rat) < 2 ∧
      ¬ NucLt (mm rectU (tr rectV)) 2 :=
  ⟨rect_cheaper.1, rect_cheaper.2.2.1, rect_cheaper.2.2.2, rect_not_minimizer.1.2⟩
example : MinResidSq splitMask splitU rectV (9 / 8) := split_obstruction.2.2.2.1
example : (∃ Y, FrameCert (offDiag 4) diagU diagV Y ∧
      BoundSq (frameResid diagU diagV Y) (31 / 25 * (31 / 25))) ∧
    ∀ Y t, FrameCert (offDiag 4) diagU diagV Y → BoundSq (frameResid diagU diagV Y) t →
      31 / 25 * (31 / 25) ≤ t := diag_optimum
example : CutWallLe (offDiag 4) diagU diagV (4 / 5 * (4 / 5)) ∧
    StrictMatrixHall (offDiag 4) diagU diagV ∧
      ∃ X, FrameAgrees (offDiag 4) diagU diagV X ∧ NucLt X 2 := diag_obstruction.2.2.2
example {Y : Mat 6 6} {s : Rat} (hY : FrameCert circMask circU circV Y)
    (hs : BoundSq (frameResid circU circV Y) s) :
    (169474583496739644 / 135395056062845371 : Rat) *
        (169474583496739644 / 135395056062845371) ≤ s ∧
      (5 / 4 : Rat) < 169474583496739644 / 135395056062845371 := circ_lower hY hs
example : StrictMatrixHall circMask circU circV := circ_strict_hall

-- negative entries
example (Y : Mat 3 4) (hY : FrameCert rectMask rectU rectV Y) : ¬ ∀ i j, 0 ≤ Y i j :=
  examples_need_negative_entries.1 Y hY
example {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (hn : ∀ i j, 0 ≤ Y i j) {c : Vec r} (hu : ∀ i, 0 < mv U c i)
    (hv : ∀ j, 0 < mv V c j) (hc : Connected (supportMask Y)) : r ≤ 1 :=
  nonneg_connected_rank_one hU hV hY hn hu hv hc
example {Ω : Mask m n} {U : Mat m r} {V : Mat n r} (hU : Frame U) (hV : Frame V) {Y : Mat m n}
    (hY : FrameCert Ω U V Y) (hn : ∀ i j, 0 ≤ Y i j) {c d : Vec r} (hu : ∀ i, 0 < mv U c i)
    (hv : ∀ j, 0 < mv V c j) (p : Fin k → Fin n) (hk : r < k)
    (hp : ∀ a b, mv V d (p a) / mv V c (p a) = mv V d (p b) / mv V c (p b) → a = b) {s : Rat}
    (hs : BoundSq (frameResid U V Y) s) : 1 ≤ s := nonneg_many_ratios hU hV hY hn hu hv p hk hp hs

end

end HallGrassmannian

#print axioms HallGrassmannian.cut_test_vectors
#print axioms HallGrassmannian.hall_operator_equivalence
#print axioms HallGrassmannian.primal_descent
#print axioms HallGrassmannian.connected_unique
#print axioms HallGrassmannian.unique_iff_connected_hall
#print axioms HallGrassmannian.tight_join_meet
#print axioms HallGrassmannian.tight_saturation
#print axioms HallGrassmannian.tight_crossing_iff_cycle
#print axioms HallGrassmannian.weighted_crossing_three
#print axioms HallGrassmannian.uniform_crossing_four
#print axioms HallGrassmannian.star_one_ninth
#print axioms HallGrassmannian.uniform_star_optima
#print axioms HallGrassmannian.skew_separation
#print axioms HallGrassmannian.wall_forces_bibd
#print axioms HallGrassmannian.wall_attained_iff_bibd
#print axioms HallGrassmannian.cycleEight_gap
#print axioms HallGrassmannian.grassmannian_wall
#print axioms HallGrassmannian.grassmannian_rayleigh
#print axioms HallGrassmannian.resolvent_identity
#print axioms HallGrassmannian.descent_identity
#print axioms HallGrassmannian.violating_vector_descent
#print axioms HallGrassmannian.weak_matrix_hall
#print axioms HallGrassmannian.strict_matrix_hall
#print axioms HallGrassmannian.hole_lower_bound
#print axioms HallGrassmannian.hole_descent
#print axioms HallGrassmannian.rect_cut_wall
#print axioms HallGrassmannian.rect_strict_hall
#print axioms HallGrassmannian.rect_optimum
#print axioms HallGrassmannian.rect_cheaper
#print axioms HallGrassmannian.rect_not_minimizer
#print axioms HallGrassmannian.split_obstruction
#print axioms HallGrassmannian.diag_optimum
#print axioms HallGrassmannian.diag_obstruction
#print axioms HallGrassmannian.circ_lower
#print axioms HallGrassmannian.circ_obstruction
#print axioms HallGrassmannian.examples_need_negative_entries
#print axioms HallGrassmannian.nonneg_connected_rank_one
#print axioms HallGrassmannian.nonneg_many_ratios
