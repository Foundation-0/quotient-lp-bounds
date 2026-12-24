import Lake
open Lake DSL

package scaled_credit_coupling where
  version := v!"0.1.0"

@[default_target]
lean_lib ScaledCreditCoupling where
  globs := #[.andSubmodules `ScaledCreditCoupling]
