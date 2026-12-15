module

public import Erdos.Problem520.HarperScheduledCDF

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Doubly-exponential scheduled Gaussian replacement

The stronger frequency `T_j = 2^(2^j)` is still far below the admissible
Fourier range of block `j`.  It yields a one-block CDF error of order
`2^(-2^j)`, leaving ample room for later finite path discretizations.
-/

noncomputable def harperScheduledStrongComparisonFrequency (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ j)

theorem harperScheduledStrongComparisonFrequency_pos (j : ℕ) :
    0 < harperScheduledStrongComparisonFrequency j := by
  unfold harperScheduledStrongComparisonFrequency
  positivity

theorem two_le_harperScheduledStrongComparisonFrequency (j : ℕ) :
    2 ≤ harperScheduledStrongComparisonFrequency j := by
  unfold harperScheduledStrongComparisonFrequency
  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2)
    Nat.one_le_two_pow

theorem harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint
    (j : ℕ) :
    harperScheduledStrongComparisonFrequency j ^ 5 ≤
      Real.sqrt (harperBlockEndpoint j : ℝ) := by
  have hexp : 10 * 2 ^ j ≤ 16 * 2 ^ j := by omega
  have hnat : 2 ^ (10 * 2 ^ j) ≤ 2 ^ (16 * 2 ^ j) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hreal : ((2 ^ (10 * 2 ^ j) : ℕ) : ℝ) ≤
      ((2 ^ (16 * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsq : (harperScheduledStrongComparisonFrequency j ^ 5) ^ 2 ≤
      (harperBlockEndpoint j : ℝ) := by
    have hexp' : 2 ^ j * 5 * 2 = 10 * 2 ^ j := by omega
    simpa only [harperScheduledStrongComparisonFrequency,
      harperBlockEndpoint, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      hexp'] using! hreal
  exact Real.le_sqrt_of_sq_le hsq

theorem harperScheduledStrongComparisonFrequency_condition (j : ℕ) :
    2 * harperScheduledStrongComparisonFrequency j ≤
      Real.sqrt (harperBlockEndpoint j : ℝ) := by
  let T := harperScheduledStrongComparisonFrequency j
  have htwo : 2 ≤ T :=
    two_le_harperScheduledStrongComparisonFrequency j
  have hone : 1 ≤ T := htwo.trans' (by norm_num)
  have h2le5 : 2 * T ≤ T ^ 5 := by
    calc
      2 * T ≤ T * T := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = T ^ 2 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ hone (by norm_num)
  exact h2le5.trans
    (harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint j)

theorem harperScheduledStrongComparisonFrequency_kernel_budget (j : ℕ) :
    (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (32 * harperScheduledStrongComparisonFrequency j ^ 3 +
          harperScheduledStrongComparisonFrequency j ^ 4) ≤
      33 / harperScheduledStrongComparisonFrequency j := by
  let T := harperScheduledStrongComparisonFrequency j
  let S := Real.sqrt (harperBlockEndpoint j : ℝ)
  have hT : 0 < T := harperScheduledStrongComparisonFrequency_pos j
  have hT1 : 1 ≤ T :=
    (two_le_harperScheduledStrongComparisonFrequency j).trans'
      (by norm_num)
  have hSbound : T ^ 5 ≤ S :=
    harperScheduledStrongComparisonFrequency_pow_five_le_sqrt_endpoint j
  have hS : 0 < S := (pow_pos hT 5).trans_le hSbound
  have h45 : T ^ 4 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have hnum : (32 * T ^ 3 + T ^ 4) * T ≤ 33 * S := by
    calc
      (32 * T ^ 3 + T ^ 4) * T = 32 * T ^ 4 + T ^ 5 := by ring
      _ ≤ 32 * T ^ 5 + T ^ 5 := by gcongr
      _ = 33 * T ^ 5 := by ring
      _ ≤ 33 * S := by gcongr
  change S⁻¹ * (32 * T ^ 3 + T ^ 4) ≤ 33 / T
  rw [show S⁻¹ * (32 * T ^ 3 + T ^ 4) =
      (32 * T ^ 3 + T ^ 4) / S by ring]
  exact (div_le_div_iff₀ hS hT).2 hnum

end Problem520
end Erdos
