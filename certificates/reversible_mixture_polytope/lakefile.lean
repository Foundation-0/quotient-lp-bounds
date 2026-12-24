import Lake
open Lake DSL

package reversible_mixture_polytope where
  version := v!"0.1.0"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib RevPolytope
