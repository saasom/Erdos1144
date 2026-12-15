module

public import Erdos.Problem1144.HarperCandidateEnergyTwoHeightScheduled

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

/-- Nonnegativity of a literal shifted marginal covariance. -/
theorem candidate_rankinTwoHeightCoordinateVariance_nonneg
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : ℝ) :
    0 ≤ harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u := by
  unfold harperRankinTwoHeightBlockCoordinateCovariance
  apply Finset.sum_nonneg
  intro p hp
  rw [mul_assoc, ← pow_two]
  apply mul_nonneg _ (sq_nonneg _)
  exact integral_nonneg fun b => sq_nonneg _

noncomputable def candidateRankinTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : Real) : NNReal :=
  ⟨harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u,
    candidate_rankinTwoHeightCoordinateVariance_nonneg y S a ha t s u⟩

@[simp] theorem coe_candidateRankinTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u : Real) :
    (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s u : Real) =
      harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u := rfl



end Erdos.Problem1144
