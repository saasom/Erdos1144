module

public import Erdos.Problem520.HarperFejerInversion
public import Erdos.Problem520.HarperScheduledCDFStrong

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Unconditional scheduled Gaussian replacement

The exact Fejér inversion theorem applies to the centered linear block and
its variance-matched Gaussian because both laws have a finite first moment.
This file discharges the last smoothing-identity hypotheses from the
ordinary- and strong-frequency scheduled CDF and product estimates.
-/

/-- Exact Fejér smoothing identity for an arbitrary centered linear prime
block and its variance-matched Gaussian comparison. -/
theorem harperCenteredLinearBlock_fejerSmoothedCDFIdentity
    (y : ℕ) (S : Finset (HarperPrimeIndex y)) (t u : ℝ)
    {T : ℝ} (hT : 0 < T) :
    HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y S t u)
      (harperGaussianBlockLaw y S t u) T := by
  exact harperFejerSmoothedCDFIdentity_of_integrable_id
    (harperCenteredLinearBlockLaw y S t u)
    (harperGaussianBlockLaw y S t u)
    (integrable_id_harperCenteredLinearBlockLaw y S t u)
    (integrable_id_harperGaussianBlockLaw y S t u) hT

/-- Exact smoothing identity at the doubly-exponential comparison frequency
`T_j = 2^(2^j)`. -/
theorem harperScheduledStrongFejerSmoothedCDFIdentity
    (y j : ℕ) (t u : ℝ) :
    HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperScheduledStrongComparisonFrequency j) := by
  exact harperCenteredLinearBlock_fejerSmoothedCDFIdentity
    y (harperScheduledPrimeBlock y j) t u
      (harperScheduledStrongComparisonFrequency_pos j)

end Problem520
end Erdos
