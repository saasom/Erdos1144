module

public import Erdos.Problem1144.HarperGaussianDecorrelation

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Returning from joint centering to the two ballot coordinates

The characteristic-function comparison centers each block under the joint
two-height tilt.  The two ballot events instead use the one-height centering
at `t` and at `s` separately.  Their difference is a deterministic block
drift.  This file makes that translation exact and transfers the closed
rectangle comparison to the literal pair of ballot increments.
-/

/-- Coordinatewise translation of a real pair. -/
def harperPairTranslate (d z : Real × Real) : Real × Real :=
  (z.1 + d.1, z.2 + d.2)

theorem measurable_harperPairTranslate (d : Real × Real) :
    Measurable (harperPairTranslate d) := by
  unfold harperPairTranslate
  fun_prop





end

end Problem1144
end Erdos
