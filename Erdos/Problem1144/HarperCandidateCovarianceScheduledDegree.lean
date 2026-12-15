module

public import Erdos.Problem1144.HarperCandidateCovarianceNearExpectationRate
public import Erdos.Problem1144.HarperCandidateCovarianceFarScheduledRate
public import Erdos.Problem1144.HarperCandidateCovarianceDegreeMeasurability

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

/-- The chosen real degree budget is eventually below the integer degree
used in finite Gaussian thinning. -/
theorem candidate_eventually_covarianceSchedule_degreeBudget_le_floor :
    ∀ᶠ T : ℝ in atTop,
      T ^ ((4 : ℝ) / 5) / 2 ≤ (⌊T ^ ((4 : ℝ) / 5)⌋₊ : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : 0 < (4 : ℝ) / 5)).eventually_ge_atTop 2]
    with T hT
  have hf := Nat.lt_floor_add_one (T ^ ((4 : ℝ) / 5))
  linarith

end
end Erdos.Problem1144
