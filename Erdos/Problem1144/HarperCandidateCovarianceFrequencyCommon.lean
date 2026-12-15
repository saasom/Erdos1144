module

public import Erdos.Problem1144.HarperCandidateCovarianceFrequencyDeletion

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144

/-- Deletion from the single common upper mesh event, followed by the
literal frequency-dependent D-star and strong screens. -/
def candidateCovarianceCommonFrequencyDeletionGraph
    (start N : ℕ) (M W : ℝ) (s : Finset ℕ) : Set (ℝ × Problem520.Omega) :=
  {z | z.2 ∈ candidateCovarianceCommonMeshEvent start N M W ∧
    z.2 ∉ candidateCovarianceDStarEvent start N z.1 W ∩
      candidateCovarianceStrongScreenEvent start z.1 W s}

theorem candidate_measurableSet_covarianceCommonFrequencyDeletion
    (start N : ℕ) (M W : ℝ) (s : Finset ℕ) :
    MeasurableSet (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) :=
  ((candidate_measurableSet_covarianceCommonMesh start N M W).preimage measurable_snd).diff
    ((candidate_measurableSet_covarianceDStar_joint start N W).inter
      (candidate_measurableSet_covarianceStrongScreen_joint start W s))

/-- On the common mesh event the measured loss is exactly the actual
angular Fourier energy of the frequencies failing the retained screen. -/
theorem candidate_commonFrequencyMass_eq_angular_deleted
    (y start N : ℕ) (M W : ℝ) (s : Finset ℕ) (I : Set ℝ)
    {ω : Problem520.Omega} (hω : ω ∈ candidateCovarianceCommonMeshEvent start N M W) :
    candidateEulerFrequencyMass y I
        (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω =
      ∫ t in I, {t | ω ∉ candidateCovarianceDStarEvent start N t W ∩
        candidateCovarianceStrongScreenEvent start t W s}.indicator
          (fun t => ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2) t := by
  rw [candidate_eulerFrequencyMass_eq_angular]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp only
    by_cases ht : ω ∉ candidateCovarianceDStarEvent start N t W ∩
        candidateCovarianceStrongScreenEvent start t W s
    · have hleft : (t, ω) ∈ candidateCovarianceCommonFrequencyDeletionGraph start N M W s :=
        ⟨hω, ht⟩
      rw [Set.indicator_of_mem hleft, Set.indicator_of_mem ht]
    · have hleft : (t, ω) ∉ candidateCovarianceCommonFrequencyDeletionGraph start N M W s :=
        fun h => ht h.2
      rw [Set.indicator_of_notMem hleft, Set.indicator_of_notMem ht]

end Erdos.Problem1144
