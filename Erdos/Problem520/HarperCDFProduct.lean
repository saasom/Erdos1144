module

public import Erdos.Problem520.HarperEsseen

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# From one-block CDF bounds to finite rectangle bounds

The Gaussian replacement is proved one scheduled prime block at a time.
This file records the elementary bookkeeping needed to use those estimates
simultaneously: a Kolmogorov bound controls every half-open interval, and
finite products of interval probabilities lose only the sum of the
one-block errors.
-/

/-- The probability of a half-open interval is the corresponding CDF
increment. -/
theorem measureReal_Ioc_eq_cdf_sub
    (rho : Measure ℝ) [IsProbabilityMeasure rho]
    {a b : ℝ} (hab : a ≤ b) :
    rho.real (Ioc a b) = cdf rho b - cdf rho a := by
  rw [← Set.Iic_sdiff_Iic,
    measureReal_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic,
    cdf_eq_real, cdf_eq_real]

/-- A Kolmogorov bound `d` gives a `2d` bound on every half-open interval. -/
theorem abs_measureReal_Ioc_sub_le_two_mul_cdfDistance
    (rho nu : Measure ℝ)
    [IsProbabilityMeasure rho] [IsProbabilityMeasure nu]
    {a b : ℝ} (hab : a ≤ b) :
    |rho.real (Ioc a b) - nu.real (Ioc a b)| ≤
      2 * harperCDFDistance rho nu := by
  have hone : ∀ x : ℝ, |cdf rho x - cdf nu x| ≤ (1 : ℝ) := by
    intro x
    rw [abs_le]
    constructor <;>
      linarith [cdf_nonneg rho x, cdf_le_one rho x,
        cdf_nonneg nu x, cdf_le_one nu x]
  have hb := abs_sub_le_harperKolmogorovDistance hone b
  have ha := abs_sub_le_harperKolmogorovDistance hone a
  rw [measureReal_Ioc_eq_cdf_sub rho hab,
    measureReal_Ioc_eq_cdf_sub nu hab]
  have hrearrange :
      (cdf rho b - cdf rho a) - (cdf nu b - cdf nu a) =
        (cdf rho b - cdf nu b) - (cdf rho a - cdf nu a) := by
    ring
  rw [hrearrange]
  calc
    |(cdf rho b - cdf nu b) - (cdf rho a - cdf nu a)| ≤
        |cdf rho b - cdf nu b| + |cdf rho a - cdf nu a| :=
      abs_sub _ _
    _ ≤ harperCDFDistance rho nu + harperCDFDistance rho nu :=
      add_le_add hb ha
    _ = 2 * harperCDFDistance rho nu := by ring

end Problem520
end Erdos
