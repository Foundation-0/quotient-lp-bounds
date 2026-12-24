import Lake
open Lake DSL

package psd_corr_completion where
  version := v!"0.1.0"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib PsdCorrCompletion
