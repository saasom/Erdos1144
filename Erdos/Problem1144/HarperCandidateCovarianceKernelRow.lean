module

public import Erdos.Problem1144.HarperCandidateCovarianceKernel

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set

namespace Erdos.Problem1144

noncomputable section

/-! Actual square-integrable rows of the angular white covariance kernel.
The estimate is uniform over arbitrary frequency subsets, so it applies to
random Euler-product screens after fixing the sign configuration. -/

/-- The literal kernel is measurable in angular frequency. -/
theorem candidate_measurable_whiteKernel (T B : ℝ) :
    Measurable (candidateCovarianceWhiteKernel T B) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      ((1 / z.2 : ℝ) : ℂ) * candidateCovariancePhase (-z.1 * z.2)) := by
    unfold candidateCovariancePhase
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Icc T B)) hm.stronglyMeasurable).measurable

end

end Erdos.Problem1144
