module

public import Erdos.Problem1144.FractionalMomentPositiveProbability
public import Erdos.Problem520.HarperUnconditionalInitialMoment

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Erdos
namespace Problem1144

/-!
# Reusing the Problem 520 Harper moment at positive probability

The unconditional Problem 520 theorem already supplies the sharp upper
`2/3` moment of the normalized smooth energy.  The only new multiplicative-
chaos input needed for a fixed positive probability is therefore the matching
lower `1/2` moment packaged below.
-/

/-- The critical deterministic scale for the normalized Harper energy. -/
noncomputable def harperInitialCriticalScale (y : ℕ) : ℝ :=
  (1 + Problem520.logLogNat y) ^ (-(1 : ℝ) / 2)

theorem harperInitialCriticalScale_pos {y : ℕ} (hy : 4 ≤ y) :
    0 < harperInitialCriticalScale y := by
  exact Real.rpow_pos_of_pos
    (Problem520.one_add_logLogNat_pos_of_four_le hy) _

theorem harperInitialCriticalScale_rpow_twoThird
    {y : ℕ} (hy : 4 ≤ y) :
    harperInitialCriticalScale y ^ ((2 : ℝ) / 3) =
      1 / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) := by
  have hL : 0 < 1 + Problem520.logLogNat y :=
    Problem520.one_add_logLogNat_pos_of_four_le hy
  unfold harperInitialCriticalScale
  rw [← Real.rpow_mul hL.le]
  have hexp : (-(1 : ℝ) / 2) * ((2 : ℝ) / 3) =
      -((1 : ℝ) / 3) := by ring
  rw [hexp, Real.rpow_neg hL.le]
  simp only [one_div]

theorem harperInitialNormalizedEnergy_nonneg
    {y : ℕ} (hy : 1 < y) (omega : Problem520.Omega) :
    0 ≤ Problem520.harperInitialNormalizedEnergy y omega := by
  rw [← Problem520.caichNormalizedEnergy_initial_eq_harper 1 1 y hy omega]
  exact Problem520.caichNormalizedEnergy_nonneg hy omega

theorem integrable_harperInitialNormalizedEnergy_half
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega ↦
      Problem520.harperInitialNormalizedEnergy y omega ^ ((1 : ℝ) / 2))
        Problem520.μ := by
  exact Problem520.integrable_rpow_of_integrable_nonneg
    (Problem520.integrable_harperInitialNormalizedEnergy y)
    (harperInitialNormalizedEnergy_nonneg hy) (by norm_num) (by norm_num)

end Problem1144
end Erdos
