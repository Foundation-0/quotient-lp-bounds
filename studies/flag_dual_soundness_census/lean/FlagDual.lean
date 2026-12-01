import FlagDual.DualSoundness
import FlagDual.CensusBoundary

/-
FlagDual root module (pure Init).
Submodules (`FlagDual.DualSoundness`, `FlagDual.CensusBoundary`) contain
abstract integer-arithmetic and propositional lemmas modelling the SOS
dual-bound argument, Farkas infeasibility, negative-slack obstructions, and
the census-coverage boundary. They are not formally linked to any certificate
format, external census, or the Python verifier.
-/

namespace FlagDual

def moduleVersion : String := "1.0.0"

end FlagDual
