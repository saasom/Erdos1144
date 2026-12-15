module

public import Erdos.Problem1144.HarperCandidateScheduleThinning
public import Erdos.Problem1144.HarperCandidateGaussianVarianceAsymptotics

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Erdos.Problem1144

/-- The two comparison margins fit within another fixed iterated-logarithm
threshold. The exponent three is the one already paid by the deletion rate. -/
theorem candidate_eventually_loglog_threshold_add_comparison_margins_le
    {A : ℝ} (hA : 0 ≤ A) (ℓ : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      A * Real.log (1 + Real.log T) ^ ℓ + Real.log (Real.log T) ^ 3 +
        T ^ (-(1 : ℝ) / 2) ≤ (A + 2) * Real.log (1 + Real.log T) ^ (max ℓ 3) := by
  have hL : Tendsto (fun T : ℝ => Real.log (1 + Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop)
  filter_upwards [hL.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with T hL hq hT
  have hq0 : 0 < Real.log T := by linarith
  have hlog : Real.log (Real.log T) ≤ Real.log (1 + Real.log T) :=
    Real.log_le_log hq0 (by linarith)
  have hp := pow_le_pow_right₀ hL (le_max_left ℓ 3)
  have hp3 := pow_le_pow_right₀ hL (le_max_right ℓ 3)
  have hmargin : Real.log (Real.log T) ^ 3 ≤ Real.log (1 + Real.log T) ^ (max ℓ 3) :=
    (pow_le_pow_left₀ (Real.log_nonneg hq) hlog 3).trans hp3
  have hsmall : T ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hone : 1 ≤ Real.log (1 + Real.log T) ^ (max ℓ 3) := one_le_pow₀ hL
  nlinarith [mul_le_mul_of_nonneg_left hp hA]

end Erdos.Problem1144
