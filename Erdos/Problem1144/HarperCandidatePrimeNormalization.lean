module

public import Erdos.Problem1144.HarperCandidatePrimeBins
public import Erdos.Problem1144.HarperCandidateTranslationPrimeCoefficients

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

/-- Relative bin-mass control gives a squared error for coupling the two
normal increments with the same standard normal. -/
theorem candidate_sqrt_mass_difference_sq_le {m d r : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hr : |m / d - 1| ≤ r) :
    (Real.sqrt m - Real.sqrt d) ^ 2 ≤ d * r ^ 2 := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hm2 := Real.sq_sqrt hm
  have hd2 := Real.sq_sqrt hd.le
  have hden : 0 < Real.sqrt m + Real.sqrt d :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hd)
  have hprod : (Real.sqrt m - Real.sqrt d) * (Real.sqrt m + Real.sqrt d) = m - d := by
    nlinarith
  have he : m - d = d * (m / d - 1) := by field_simp
  have hab : |m - d| ≤ d * r := by
    rw [he, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hr hd.le
  have hs : |Real.sqrt m - Real.sqrt d| ≤ Real.sqrt d * r := by
    apply (mul_le_mul_iff_left₀ hden).mp
    rw [← abs_of_pos hden, ← abs_mul, hprod]
    calc
      _ ≤ d * r := hab
      _ ≤ (Real.sqrt d * r) * |Real.sqrt m + Real.sqrt d| := by
        rw [abs_of_pos hden]
        nlinarith [mul_nonneg (Real.sqrt_nonneg m) (mul_nonneg (Real.sqrt_nonneg d) hr0)]
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  simpa only [sq_abs, mul_pow, hd2] using! hs2

/-- The literal endpoint coefficient has the uniform second-moment bound
needed for rescaling the Gaussian bin increments. -/
theorem candidate_integral_logCoefficient_sq_le {T y u L : ℝ}
    (hT : 0 < T) (hTy : T ≤ y) (hL : 0 ≤ L) (hu : u ≤ L) :
    (∫ ω, (harperCandidateLogProcess ω u / Real.sqrt y) ^ 2 ∂mu) ≤ (1 + L) / T := by
  have hy : 0 < y := hT.trans_le hTy
  simp_rw [div_pow, integral_div, Real.sq_sqrt hy.le]
  have h := candidateLogSecondMoment_le_of_le hL hu
  exact div_le_div₀ (by positivity) h hT hTy

/-- An almost-unit relative prime mass is strictly positive, so its
normalization produces exactly the desired nondegenerate bin increment. -/
theorem candidate_prime_bin_mass_pos_of_relative_error {m d r : ℝ}
    (hd : 0 < d) (hr : r < 1) (hm : |m / d - 1| ≤ r) : 0 < m := by
  have hl := (abs_le.mp hm).1
  have hp : 0 < m / d := by linarith
  exact (div_pos_iff.mp hp).resolve_right (by intro h; linarith [h.2]) |>.1

end Erdos.Problem1144
