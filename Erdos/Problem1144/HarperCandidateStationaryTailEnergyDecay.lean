module

public import Erdos.Problem1144.HarperCandidateDampedCompleteEnergy
public import Erdos.Problem1144.HarperCandidateStationaryTailDecay
public import Erdos.Problem1144.HarperCandidateGaussianAssembly

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Erdos.Problem1144

/-- The half-damping entering the integrated-energy tail bound tends to zero
on the actual schedule. -/
theorem candidateSchedule_half_damping_tendsto_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T : ℝ => candidateScheduleW κ T / (2 * T)) atTop (𝓝 0) := by
  have h := (candidateScheduleW_sq_div_tendsto hκ).div_const 2
  simp only [zero_div] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hW hT
    positivity
  · filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hW hT
    rw [div_div, mul_comm T 2]
    apply div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end Erdos.Problem1144
