module

public import Erdos.Problem1144.HarperBivariateFejer
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# The covariance-matched two-height Gaussian law

This module constructs the Gaussian comparison measure that was left
abstract in the two-dimensional Fejer estimate.  Its covariance matrix is a
finite sum of the rank-one covariance matrices contributed by the scheduled
prime block.  Positive semidefiniteness is therefore immediate, including in
the degenerate near-diagonal case.
-/

/-- The variance of the centered sign under one two-height tilted coin. -/
noncomputable def harperTwoHeightCenteredSignVariance
    (p : Nat) (hp : p.Prime) (t s : Real) : Real :=
  ∫ b, (Problem520.cubeSign b - harperTwoHeightTiltBias p t s) ^ (2 : Nat)
    ∂harperTwoHeightCoin p hp t s

/-- The deterministic coefficient of a prime at an observation height. -/
noncomputable def harperTwoHeightPrimeCoefficient (p : Nat) (u : Real) : Real :=
  Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real)





end
end Problem1144
end Erdos
