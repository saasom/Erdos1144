module

public import Erdos.Problem1144.HarperTrackBFiniteBlock

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144

/-!
# The stationary candidate's squarefree approximation error

The square-kernel convolution and its floor-square-root coefficient estimate
are already proved in `HarperTrackBFiniteBlock`. This file exports their
unconditional, single-endpoint consequences without a grid certificate.
The cutoff is `N + 1`, as in `normSum` and `squarefreeCriticalSum`.
-/

/-- The complete normalized sum has its exact squarefree-kernel expansion. -/
theorem normSum_eq_canonicalWeightedSum (omega : Omega) (N : ℕ) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega := by
  apply normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
  exact S_eq_canonicalUnnormalized_of_squareSmoothing omega (N + 1)

end Erdos.Problem1144
