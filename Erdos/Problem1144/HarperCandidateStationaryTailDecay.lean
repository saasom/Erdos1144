module

public import Erdos.Problem1144.HarperCandidateStationaryTailGaussian
public import Erdos.Problem1144.HarperCandidateStationaryTailCovariance

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Erdos.Problem1144

/-- The exact logarithmic decay calculation behind the admissible choice of
`κ`. For `γ = 1`, Gaussian maxima require the case `n = 3`. -/
theorem candidate_stationary_tail_log_power_tendsto_zero
    (n : ℕ) {c κ : ℝ} (hκ : 0 < κ) (hgap : (n : ℝ) < 2 * c * κ) :
    Tendsto (fun T : ℝ => Real.log T ^ n *
      Real.exp (-2 * c * candidateScheduleW κ T) / candidateScheduleW κ T)
      atTop (𝓝 0) := by
  have hx := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have he : Tendsto (fun T : ℝ =>
      Real.exp (-(2 * c * κ - n) * Real.log (Real.log T))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hx.const_mul_atTop (sub_pos.mpr hgap)))
    simpa only [neg_mul] using! h
  have hi := tendsto_inv_atTop_zero.comp (candidateScheduleW_tendsto hκ)
  have h := he.mul hi
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
  have hp : Real.log T ^ n = Real.exp ((n : ℝ) * Real.log (Real.log T)) := by
    rw [Real.exp_nat_mul, Real.exp_log hT]
  rw [hp, div_eq_mul_inv, ← Real.exp_add]
  congr 2
  unfold candidateScheduleW
  ring

end Erdos.Problem1144
