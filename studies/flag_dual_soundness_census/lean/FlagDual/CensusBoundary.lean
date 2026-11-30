/-
Theorem 4: Exact Census-Coverage Boundary Obstruction
(Scope for Ramsey-6-6-result: Certified Algebraic Dual Bound on F
vs Unconditional Ramsey Bound R(s,t) <= N) (pure Init).
-/

namespace FlagDual.CensusBoundary

/-- Abstract graph space on N vertices with an admissibility predicate (e.g. (K_s, I_t)-free)
    and a finite audited census family F. -/
theorem theorem4_conditional_ramsey_bound
    (Graph : Type) (Admissible : Graph → Prop) (InCensus : Graph → Prop)
    (hdual : ∀ G : Graph, InCensus G → Admissible G → False)
    (hcomplete : ∀ G : Graph, Admissible G → InCensus G) :
    ∀ G : Graph, Admissible G → False := by
  intro G hadm
  exact hdual G (hcomplete G hadm) hadm

/-- Concrete countermodel showing that DualSoundness on a census F does NOT imply
    unconditional non-existence if CompleteCensus fails (an admissible graph G_out
    lies outside F). -/
inductive ToyGraph : Type
  | inside0 : ToyGraph
  | inside1 : ToyGraph
  | outside : ToyGraph

def toyInCensus : ToyGraph → Prop
  | ToyGraph.inside0 => True
  | ToyGraph.inside1 => True
  | ToyGraph.outside => False

def toyAdmissible : ToyGraph → Prop
  | ToyGraph.inside0 => False
  | ToyGraph.inside1 => False
  | ToyGraph.outside => True

/-- Theorem 4b (Census-Coverage Boundary Obstruction):
    There exists a finite census `toyInCensus` on which all admissible graphs are refuted
    by the dual certificate, yet an admissible graph `ToyGraph.outside` exists outside
    the census. Hence `DualCertified F` alone cannot prove `¬ ∃ G, Admissible G`. -/
theorem theorem4_census_boundary_obstruction :
    (∀ G : ToyGraph, toyInCensus G → toyAdmissible G → False) ∧
    (∃ G : ToyGraph, ¬ toyInCensus G ∧ toyAdmissible G) := by
  refine ⟨?_, ⟨ToyGraph.outside, ?_, trivial⟩⟩
  · intro G hmem hadm
    cases G with
    | inside0 => exact hadm
    | inside1 => exact hadm
    | outside => exact hmem
  · intro hmem
    exact hmem

/-- Non-vacuity witness for Theorem 4 (conditional bound + explicit outside graph). -/
theorem nonvacuity_theorem4_census :
    (∀ G : ToyGraph, toyInCensus G → toyAdmissible G → False) ∧
    (¬ toyInCensus ToyGraph.outside ∧ toyAdmissible ToyGraph.outside) := by
  refine ⟨theorem4_census_boundary_obstruction.1, ?_, trivial⟩
  intro hmem
  exact hmem

end FlagDual.CensusBoundary
