module

public import Erdos.Problem520.ExactEnergyMartingale
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem520

/-!
# Small-energy estimates from the exact energy martingale

The Euler-product energy normalized by `primeEnergyNormalizer` is an exact
martingale.  This file samples that martingale along a monotone sequence of
prime cutoffs and records the localized maximal argument used by Caich.

The only non-elementary input left in the resulting estimate is displayed as
the fractional-moment inequality for the initial energy.
-/

/-! ## Sampling along a monotone cutoff schedule -/

/-! ## Fractional-moment Markov and localized Doob -/

section FractionalMoment

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ν : Measure Ω}

/-- On a finite measure space, an integrable nonnegative random variable has
every positive fractional moment of order at most one. -/
theorem integrable_rpow_of_integrable_nonneg
    [IsFiniteMeasure ν] {W : Ω → ℝ} (hW : Integrable W ν)
    (hWnonneg : ∀ omega, 0 ≤ W omega) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun omega => W omega ^ q) ν := by
  have hnormone : Integrable (fun omega => ‖W omega‖ ^ (1 : ℝ)) ν := by
    simpa using! hW.norm
  have hnormq := integrable_norm_rpow_of_le hW.aestronglyMeasurable
    hq0 zero_le_one hq1 hnormone
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hWnonneg _)] using! hnormq

variable {𝒜 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

end FractionalMoment

/-! ## The exact scheduled energy and Caich's exponents -/

end Problem520
end Erdos
