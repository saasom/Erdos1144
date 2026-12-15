module

public import Erdos.Problem1144.HarperCandidateCovarianceScheduledRetainedError

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem rate_limits {f : ℝ → ℝ}
    (hn : ∀ᶠ T : ℝ in atTop, 0 ≤ f T)
    (hb : ∃ K > 0, ∀ᶠ T : ℝ in atTop,
      f T ≤ K * Real.log (Real.log T) ^ 4 / Real.log T) :
    Tendsto (fun T => f T * Real.log T ^ ((1 : ℝ) / 2)) atTop (𝓝 0) ∧
      Tendsto (fun T => Real.log T * f T / Real.log (Real.log T) ^ 6) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := hb
  constructor
  · have hl := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (s := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).const_mul K
    norm_num only [Real.rpow_ofNat, mul_zero, Function.comp_def] at hl
    apply squeeze_zero' _ _ hl
    · filter_upwards [hn, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      exact mul_nonneg hf (Real.rpow_nonneg hq.le _)
    · filter_upwards [hbound, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      have hh := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hq.le ((1 : ℝ) / 2))
      apply hh.trans_eq
      have he : Real.log T ^ ((1 : ℝ) / 2) / Real.log T =
          1 / Real.log T ^ ((1 : ℝ) / 2) := by
        calc
          _ = Real.log T ^ ((1 : ℝ) / 2) / Real.log T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Real.log T ^ (-((1 : ℝ) / 2)) := by rw [← Real.rpow_sub hq]; norm_num
          _ = _ := by rw [Real.rpow_neg hq.le]; simp only [one_div]
      calc
        _ = (K * Real.log (Real.log T) ^ 4) *
          (Real.log T ^ ((1 : ℝ) / 2) / Real.log T) := by ring
        _ = _ := by rw [he]; ring
  · have hθ := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hl := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hθ)).const_mul K
    simp only [mul_zero, Function.comp_def] at hl
    apply squeeze_zero' _ _ hl
    · filter_upwards [hn, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hf hq
      exact div_nonneg (mul_nonneg hq.le hf) (by positivity)
    · filter_upwards [hbound, Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hf hq
      have hq0 : 0 < Real.log T := by linarith
      have hθ0 : 0 < Real.log (Real.log T) := Real.log_pos hq
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hq0.le)
        (pow_nonneg hθ0.le 6)
      apply hh.trans_eq
      field_simp

/-- The unconditional error moment has both rates required by the literal
variance and logarithmic Gaussian-maximum comparisons. -/
theorem candidate_exists_scheduledRetainedError_decay :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      Tendsto (fun T => (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) *
        Real.log T ^ ((1 : ℝ) / 2)) atTop (𝓝 0) ∧
      Tendsto (fun T => Real.log T *
        (∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu) /
          Real.log (Real.log T) ^ 6) atTop (𝓝 0) := by
  obtain ⟨J₀, hb⟩ := candidate_exists_scheduledRetainedError_integral_le
  refine ⟨J₀, ?_⟩
  intro J hJ
  apply rate_limits _ (hb J hJ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact integral_nonneg fun ω => candidate_retainedError_nonneg _ _ _ _ _ _ hT.le _ ω

end
end Erdos.Problem1144
