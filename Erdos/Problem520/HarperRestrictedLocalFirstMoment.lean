module

public import Erdos.Problem520.HarperParsevalTail
public import Erdos.Problem520.HarperTiltedOmega

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520

/-!
# Restricted first moments of local Harper energy

The squared Euler product, divided by its exact finite-prime normalizer, is
the Radon--Nikodym density of Harper's tilted prime-cube law.  Integrating
this normalized density over a unit interval gives a local mass whose fair
expectation on any restricted event is controlled by the corresponding
tilted probabilities.
-/

theorem volume_real_harperEulerUnitInterval_eq_one
    (positive : Bool) (n : ℕ) :
    volume.real (harperEulerUnitInterval positive n) = 1 := by
  cases positive <;>
    simp [harperEulerUnitInterval, Measure.real,
      Real.volume_Ioc, Real.volume_Ico]

end Problem520
end Erdos
