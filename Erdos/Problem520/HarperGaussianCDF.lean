module

public import Erdos.Problem520.HarperCDFProduct
public import Erdos.Problem520.HarperGaussianBarrier

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Erdos
namespace Problem520

/-! # Uniform CDF regularity of a nondegenerate Gaussian -/

/-- A Gaussian CDF is Lipschitz with the deliberately coarse constant
`1 / sqrt variance`. -/
theorem abs_cdf_gaussianReal_sub_le_inv_sqrt
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    |cdf (gaussianReal m v) x - cdf (gaussianReal m v) y| ≤
      (Real.sqrt (v : ℝ))⁻¹ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · have hyx : y ≤ x := le_of_not_ge hxy
    have h := this y x hyx
    simpa only [abs_sub_comm] using! h
  have hmono : cdf (gaussianReal m v) x ≤ cdf (gaussianReal m v) y :=
    monotone_cdf (gaussianReal m v) hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  rw [← measureReal_Ioc_eq_cdf_sub (gaussianReal m v) hxy]
  calc
    (gaussianReal m v).real (Ioc x y) ≤
        (gaussianReal m v).real (Icc x y) :=
      measureReal_mono Ioc_subset_Icc_self
    _ ≤ (y - x) / Real.sqrt (v : ℝ) :=
      gaussianReal_real_Icc_le_inv_sqrt m hv hxy
    _ = (Real.sqrt (v : ℝ))⁻¹ * (y - x) := by ring

end Problem520
end Erdos
