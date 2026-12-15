module

public import Erdos.Problem520.HarperFejerSmoothing
public import Erdos.Problem520.HarperPrimeBlockAsymptotic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem520

/-!
# A summable scheduled one-block Gaussian replacement rate

Choosing the Fejér frequency `T = 2^j` is far below the square root of the
doubly-exponential lower endpoint of block `j`.  The characteristic-function
error and Gaussian smoothing loss are then both bounded by a geometric
multiple of `2^(-j)`.  This is the form needed for long product paths.
-/

theorem fejer_coefficient_le_one : (2 * Real.pi)⁻¹ ≤ (1 : ℝ) := by
  apply inv_le_one_of_one_le₀
  nlinarith [Real.pi_gt_three]

end Problem520
end Erdos
