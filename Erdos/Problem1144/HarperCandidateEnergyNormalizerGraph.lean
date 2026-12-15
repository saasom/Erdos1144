module

public import Erdos.Problem1144.HarperCandidateEnergyNormalizerEffective
public import Erdos.Problem1144.HarperRankinRestrictedGraph

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144

/-- The already proved one-height probability constant is absolute: the
Rankin parameter changes only the starting index and terminal gap. -/
noncomputable def candidateRankinBallotConstant : ℝ :=
  (3 / 32) * Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)

theorem candidateRankinBallotConstant_pos : 0 < candidateRankinBallotConstant := by
  unfold candidateRankinBallotConstant
  positivity

/-- The restricted first moment loses only one polynomial factor in the
Rankin parameter, once the effective cutoff is available. -/
theorem candidate_rankinRestrictedGraph_firstMoment_polynomial_of_probabilities
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    (hsize : (1 + 4 * V) * Real.log 4 ≤ Real.log y)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t)
    {delta K : ℝ} (hdelta : 0 ≤ delta) (hK : 0 ≤ K)
    (hprob : ∀ t ∈ harperLowerVerticalBand,
      delta * K ≤
        (harperRankinTiltedCubeLaw y
          (4 * V / Real.log (y : ℝ)) t).real (A t)) :
    (candidateRankinNormalizerConstant * delta / (15 * (1 + 4 * V))) * K ≤
      ∫ omega,
        harperRankinRestrictedGraphEnergy y
          (4 * V / Real.log (y : ℝ)) G omega ∂Problem520.μ := by
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  let cV : ℝ := candidateRankinNormalizerConstant / (2 * (1 + 4 * V))
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hnormalizer : cV ≤
      harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) := by
    rw [le_div_iff₀ hlog]
    have h := candidate_rankinNormalizer_lower_polynomial hV hy hsize
    simpa only [cV, a, div_mul_eq_mul_div, mul_comm] using! h
  have hprobInt := integrableOn_harperRankinTiltedCubeLaw_real_of_graph
    a hG A hsection
  have hconstInt : IntegrableOn (fun _t : ℝ ↦ delta * K)
      harperLowerVerticalBand := integrableOn_const (by
    simp [harperLowerVerticalBand, Real.volume_Icc])
  have hintegral : (delta * K) / 6 ≤
      ∫ t in harperLowerVerticalBand,
        (harperRankinTiltedCubeLaw y a t).real (A t) := by
    have hmono := setIntegral_mono_on hconstInt hprobInt
      measurableSet_harperLowerVerticalBand (by
        intro t ht
        simpa only [a] using! hprob t ht)
    calc
      (delta * K) / 6 =
          ∫ _t in harperLowerVerticalBand, delta * K := by
        norm_num [harperLowerVerticalBand, Real.volume_Icc]; ring
      _ ≤ _ := hmono
  rw [integral_harperRankinRestrictedGraphEnergy_eq_tiltedProbabilities
    a hG A hsection]
  have hcV : 0 ≤ cV := div_nonneg candidateRankinNormalizerConstant_pos.le (by positivity)
  have hprobNonneg : 0 ≤ (delta * K) / 6 := by positivity
  have hnormalizerNonneg :
      0 ≤ harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) :=
    hcV.trans hnormalizer
  calc
    (candidateRankinNormalizerConstant * delta / (15 * (1 + 4 * V))) * K =
        (4 / 5 : ℝ) * cV * ((delta * K) / 6) := by
      dsimp only [cV]
      field_simp
      ring
    _ ≤ (4 / 5 : ℝ) *
          (harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ)) *
            ((delta * K) / 6) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnormalizer (by norm_num)) hprobNonneg
    _ ≤ (4 / 5 : ℝ) *
          (harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ)) *
            ∫ t in harperLowerVerticalBand,
              (harperRankinTiltedCubeLaw y a t).real (A t) := by
      exact mul_le_mul_of_nonneg_left hintegral
        (mul_nonneg (by norm_num) hnormalizerNonneg)

end Erdos.Problem1144
