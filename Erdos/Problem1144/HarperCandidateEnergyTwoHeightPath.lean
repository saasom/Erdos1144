module

public import Erdos.Problem1144.HarperCandidateEnergyTwoHeightDrifted

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

/-! Literal shifted paired-ballot paths: finite replacement and exact cube laws. -/

theorem candidate_iIndepFun_rankinScheduledBallotBlockVectors
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        candidateRankinTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta)
      (harperRankinTwoHeightCubeLaw y σ hσ t s) := by
  let F : (j : Fin n) → Problem520.HarperPrimeCube y → Real × Real :=
    fun j eta ↦ harperRankinTwoHeightPrimeBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta
  let g : (j : Fin n) → Real × Real → Real × Real := fun j ↦
    harperPairTranslate
      (candidateRankinTwoHeightBallotBlockDrift y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s)
  have hjoint : iIndepFun F (harperRankinTwoHeightCubeLaw y σ hσ t s) := by
    exact iIndepFun_harperRankinTwoHeightScheduledBlockVectors y start n σ hσ t s
  have htranslated := hjoint.comp g fun j ↦
    measurable_harperPairTranslate _
  apply htranslated.congr
  intro j
  exact ae_of_all (harperRankinTwoHeightCubeLaw y σ hσ t s) fun eta ↦ by
    exact (candidate_rankinTwoHeightBallotBlockVector_eq_translate y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta).symm

/-- Hence the full literal ballot-increment vector has exactly the product of
the individual literal ballot block laws. -/
theorem candidate_map_rankinScheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    Measure.map
        (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          candidateRankinTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta)
        (harperRankinTwoHeightCubeLaw y σ hσ t s) =
      Measure.pi (fun j : Fin n ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ hσ t s) := by
  have hmeas : ∀ j : Fin n, Measurable
      (fun eta : Problem520.HarperPrimeCube y ↦
        candidateRankinTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta) :=
    fun _j ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hmeas j).aemeasurable)).mp
      (candidate_iIndepFun_rankinScheduledBallotBlockVectors y start n σ hσ t s)
  simpa only [candidateRankinTwoHeightBallotBlockLaw] using! h

/-- Measurable paired path events may therefore be evaluated exactly either
on the two-height tilted sign cube or under the product of literal ballot
block laws. -/
theorem candidate_rankinCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real)
    (A : Set (Fin n → Real × Real)) (hA : MeasurableSet A) :
    (harperRankinTwoHeightCubeLaw y σ hσ t s).real
        ((fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          candidateRankinTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
              σ t s eta) ⁻¹' A) =
      (Measure.pi (fun j : Fin n ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ hσ t s)).real
        A := by
  let F : Problem520.HarperPrimeCube y → Fin n → Real × Real :=
    fun eta j ↦ candidateRankinTwoHeightBallotBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun _j ↦ measurable_of_finite _
  have hmap := map_measureReal_apply
    (μ := harperRankinTwoHeightCubeLaw y σ hσ t s) hF hA
  rw [candidate_map_rankinScheduledBallotBlockVectors_eq_pi] at hmap
  simpa only [F] using! hmap.symm

/-- Exact identification with the same one-height-centered Rankin ballot graph. -/
theorem candidate_preimage_rankinScheduledBallotBlockVectors_pairedLogBarrier_eq_inter
    (y start n : ℕ) (σ t s : ℝ) :
    (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
      candidateRankinTwoHeightBallotBlockVector y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta) ⁻¹'
        harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n) =
      harperRankinLogBallotCubeEvent y start n σ t ∩
        harperRankinLogBallotCubeEvent y start n σ s := by
  ext eta
  rfl

end Erdos.Problem1144
