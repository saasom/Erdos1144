module

public import Erdos.Problem520.HarperOmegaGoodEvent
public import Erdos.Problem520.HarperWeightedRecursion

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520

/-!
# Abstract good--bad iteration for an Euler-set energy

This is the assembly layer between exponent-dependent prefix good events and
`HarperWeightedRecursion`.  It applies to any nonnegative integrable random
variable on a probability space, so the same theorem can be used for a
translated unit interval, a dyadic band, or a normalized sum of bands.

At step `m` the caller supplies:

* a measurable good event with restricted `q_m` moment at most `A * W_m`;
* a bad-event probability bounded first by an explicit prefix budget and
  then by `Kbad * exp (-2*C/(1-q_m))`;
* one terminal first-moment bound, used through Jensen.

The conclusion retains the initial weight
`W_0 = (3/N)^(2/3)`, rather than losing the desired decay when the Holder
power is linearized.
-/

/-! ## A fixed prefactor in the bad-event estimate -/

/-- For an exponent in `[0,1]`, a nonnegative constant raised to that
exponent is at most its maximum with one. -/
theorem rpow_le_max_one_self {x theta : ℝ}
    (hx : 0 ≤ x) (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    x ^ theta ≤ max 1 x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 htheta0).trans (le_max_left _ _)
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    exact (Real.rpow_le_self_of_one_le h1x htheta1).trans
      (le_max_right _ _)

/-- The exact weighted bad-branch estimate when Key Proposition 4 carries a
fixed multiplicative prefactor `Kbad`. -/
theorem harperDyadicBadWeight_transfer_with_prefactor
    {N C Kbad : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hKbad : 0 ≤ Kbad)
    (m : ℕ) :
    (Kbad * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        (harperDyadicMomentWeight N (m + 1)) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) ≤
      (2 * max 1 Kbad * Real.exp (-C)) *
        harperDyadicMomentWeight N m := by
  have htheta0 := harperDyadicBadHolderExponent_nonneg m
  have htheta1 := harperDyadicBadHolderExponent_le_one m
  have hKpow :
      Kbad ^ harperDyadicBadHolderExponent m ≤ max 1 Kbad :=
    rpow_le_max_one_self hKbad htheta0 htheta1
  have hbare := harperDyadicBadWeight_transfer hN hC m
  rw [Real.mul_rpow hKbad (Real.exp_pos _).le]
  have hbare0 : 0 ≤
      (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        (harperDyadicMomentWeight N (m + 1)) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg
        (harperDyadicMomentWeight_pos hN (m + 1)).le _)
  have hmax0 : 0 ≤ max 1 Kbad := le_trans (by norm_num) (le_max_left _ _)
  calc
    (Kbad ^ harperDyadicBadHolderExponent m *
          Real.exp (-2 * C / harperDyadicMomentGap m) ^
            harperDyadicBadHolderExponent m) *
        harperDyadicMomentWeight N (m + 1) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) =
      Kbad ^ harperDyadicBadHolderExponent m *
        ((Real.exp (-2 * C / harperDyadicMomentGap m)) ^
            harperDyadicBadHolderExponent m *
          (harperDyadicMomentWeight N (m + 1)) ^
            (harperDyadicMomentExponent m /
              harperDyadicMomentExponent (m + 1))) := by ring
    _ ≤ max 1 Kbad *
        ((Real.exp (-2 * C / harperDyadicMomentGap m)) ^
            harperDyadicBadHolderExponent m *
          (harperDyadicMomentWeight N (m + 1)) ^
            (harperDyadicMomentExponent m /
              harperDyadicMomentExponent (m + 1))) :=
      mul_le_mul_of_nonneg_right hKpow hbare0
    _ ≤ max 1 Kbad *
        ((2 * Real.exp (-C)) * harperDyadicMomentWeight N m) :=
      mul_le_mul_of_nonneg_left hbare hmax0
    _ = (2 * max 1 Kbad * Real.exp (-C)) *
        harperDyadicMomentWeight N m := by ring

/-- A convenient explicit choice ensuring the preceding uniform coefficient
is at most one half. -/
theorem two_mul_max_mul_exp_neg_le_half
    {C Kbad : ℝ}
    (hC : Real.log (4 * max 1 Kbad) ≤ C) :
    2 * max 1 Kbad * Real.exp (-C) ≤ 1 / 2 := by
  have hmax : 0 < max 1 Kbad :=
    lt_of_lt_of_le (by norm_num) (le_max_left 1 Kbad)
  have hfour : 0 < 4 * max 1 Kbad := mul_pos (by norm_num) hmax
  have hExp : Real.exp (-C) ≤
      Real.exp (-Real.log (4 * max 1 Kbad)) := by
    rw [Real.exp_le_exp]
    linarith
  have hlog : Real.exp (-Real.log (4 * max 1 Kbad)) =
      (4 * max 1 Kbad)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hfour]
  rw [hlog] at hExp
  have hnonneg : 0 ≤ 2 * max 1 Kbad := by positivity
  calc
    2 * max 1 Kbad * Real.exp (-C) ≤
        2 * max 1 Kbad * (4 * max 1 Kbad)⁻¹ :=
      mul_le_mul_of_nonneg_left hExp hnonneg
    _ = 1 / 2 := by field_simp; norm_num

/-! ## Complete exponent-dependent event iteration -/

end Problem520
end Erdos
