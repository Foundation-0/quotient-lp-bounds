/-
Theorem 4: Abstract census-coverage boundary (pure Init, Prop-level logic).
`theorem4_conditional_ramsey_bound` is modus ponens over abstract predicates;
the countermodel is a 3-constructor toy type. These lemmas describe the LOGICAL
boundary between a dual certificate on an audited census and an unconditional
Ramsey bound. They are not formally linked to any external Ramsey-6-6-result
certificate, census file, or the Python verifier.
-/

namespace FlagDual.CensusBoundary

/-- Abstract conditional-bound lemma (modus ponens): if every census member is
    refuted and the census is complete for admissible graphs, then no admissible
    graph exists. Pure propositional reasoning over abstract predicates; no
    concrete graph, census, or Ramsey instance is formalized here. -/
theorem theorem4_conditional_ramsey_bound
    (Graph : Type) (Admissible : Graph → Prop) (InCensus : Graph → Prop)
    (hdual : ∀ G : Graph, InCensus G → Admissible G → False)
    (hcomplete : ∀ G : Graph, Admissible G → InCensus G) :
    ∀ G : Graph, Admissible G → False := by
  intro G hadm
  exact hdual G (hcomplete G hadm) hadm

/-- Toy 3-constructor countermodel showing that refuting every census member does
    NOT imply unconditional non-existence when completeness fails (an admissible
    element lies outside the census). Abstract logic only, not a graph census. -/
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

/-- Theorem 4b (toy census-boundary obstruction): on the 3-element `ToyGraph`
    type, all admissible elements inside `toyInCensus` are refuted, yet the
    admissible element `ToyGraph.outside` lies outside the census. Hence census
    refutation alone cannot prove `¬ ∃ G, Admissible G`. Toy model only. -/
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
