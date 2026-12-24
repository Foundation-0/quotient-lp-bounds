import Lake
open Lake DSL

package hall_operator_grassmannian_wall where
  version := v!"0.1.0"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib HallGrassmannian
