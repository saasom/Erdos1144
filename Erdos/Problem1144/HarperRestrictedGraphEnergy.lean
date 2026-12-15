module

public import Erdos.Problem1144.RestrictedEnergyHalfMoment

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem1144

/-!
# Barrier-restricted vertical Harper energy

This file defines the concrete restricted energy used by Harper's lower-
moment argument.  A measurable set in `(height, sign world)` selects the
vertical points whose Euler-product path stays inside the barrier.
-/

/-- The fixed Rademacher height band.  Staying away from zero suppresses the
extra doubled-frequency terms in two-height tilted calculations. -/
def harperLowerVerticalBand : Set Real :=
  Set.Icc ((1 : Real) / 3) ((1 : Real) / 2)

theorem measurableSet_harperLowerVerticalBand :
    MeasurableSet harperLowerVerticalBand := measurableSet_Icc

/-! ## Exact one-height tilted first moment -/

/-! ## Concrete certificate handoff -/

end Problem1144
end Erdos
