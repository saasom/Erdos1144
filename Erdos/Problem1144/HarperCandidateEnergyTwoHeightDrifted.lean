module

public import Erdos.Problem1144.HarperCandidateEnergyTwoHeightRectangle

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

/-- The literal pair of one-height-centered shifted ballot increments. -/
noncomputable def candidateRankinTwoHeightBallotBlockVector
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ × ℝ :=
  (harperRankinCenteredLinearPrimeBlockSum y S a t t eta,
    harperRankinCenteredLinearPrimeBlockSum y S a s s eta)

/-- The two exact deterministic translations previously bounded after coherence. -/
noncomputable def candidateRankinTwoHeightBallotBlockDrift
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y)) (a t s : ℝ) : ℝ × ℝ :=
  (harperRankinTwoHeightCenteredBlockDrift y S a t s t,
    harperRankinTwoHeightCenteredBlockDrift y S a s t s)

private theorem candidate_rankinCenteredBlock_eq_fluctuation_add_drift
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s u : ℝ) (eta : Problem520.HarperPrimeCube y) :
    harperRankinCenteredLinearPrimeBlockSum y S a t u eta =
      (∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s u (eta p)) +
        harperRankinTwoHeightCenteredBlockDrift y S a t s u := by
  unfold harperRankinCenteredLinearPrimeBlockSum harperRankinCenteredLinearPrimeIncrement
    harperRankinLinearPrimeIncrement harperRankinTwoHeightPrimeFluctuation
    harperRankinTwoHeightCenteredBlockDrift harperRankinTwoHeightCenteredPrimeDrift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Exact centering identity for the actual shifted ballot pair. -/
theorem candidate_rankinTwoHeightBallotBlockVector_eq_translate
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s : ℝ) (eta : Problem520.HarperPrimeCube y) :
    candidateRankinTwoHeightBallotBlockVector y S a t s eta =
      harperPairTranslate (candidateRankinTwoHeightBallotBlockDrift y S a t s)
        (harperRankinTwoHeightPrimeBlockVector y S a t s eta) := by
  apply Prod.ext
  · exact candidate_rankinCenteredBlock_eq_fluctuation_add_drift y S a t s t eta
  · have h := candidate_rankinCenteredBlock_eq_fluctuation_add_drift y S a s t s eta
    change harperRankinCenteredLinearPrimeBlockSum y S a s s eta =
      (∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s s (eta p)) +
        harperRankinTwoHeightCenteredBlockDrift y S a s t s
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    unfold harperRankinTwoHeightPrimeFluctuation
    rw [harperRankinTwoHeightTiltBias_comm p.1 a s t]

/-- The literal ballot block law under the joint tilt. -/
noncomputable def candidateRankinTwoHeightBallotBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) : Measure (Real × Real) :=
  Measure.map (candidateRankinTwoHeightBallotBlockVector y S σ t s)
    (harperRankinTwoHeightCubeLaw y σ hσ t s)

instance candidateRankinTwoHeightBallotBlockLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    IsProbabilityMeasure (candidateRankinTwoHeightBallotBlockLaw y S σ hσ t s) := by
  unfold candidateRankinTwoHeightBallotBlockLaw
  infer_instance



theorem candidateRankinTwoHeightBallotBlockLaw_eq_translate
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    candidateRankinTwoHeightBallotBlockLaw y S σ hσ t s =
      Measure.map
        (harperPairTranslate (candidateRankinTwoHeightBallotBlockDrift y S σ t s))
        (harperRankinTwoHeightPrimeBlockVectorLaw y S σ hσ t s) := by
  unfold candidateRankinTwoHeightBallotBlockLaw harperRankinTwoHeightPrimeBlockVectorLaw
  rw [Measure.map_map (measurable_harperPairTranslate _)
    (measurable_of_finite _)]
  apply Measure.map_congr
  exact ae_of_all (harperRankinTwoHeightCubeLaw y σ hσ t s) fun eta ↦
    candidate_rankinTwoHeightBallotBlockVector_eq_translate y S σ t s eta

end Erdos.Problem1144
