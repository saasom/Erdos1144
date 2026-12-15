module

public import Erdos.Problem1144.HarperCandidateGaussianVarianceLower
public import Erdos.Problem1144.HarperCandidateGaussianSelectedLower
public import Erdos.Problem1144.HarperCandidateTranslationWhiteKernel

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

local instance candidateWhiteGeometryMatrixMeasurableSpace {ι : Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))

/-- The squarefree kernel Gram is exactly the reciprocal-time covariance
used by the coefficient-prefix variance theorem. -/
theorem candidate_squarefreeWhiteKernel_gram_eq_whiteCovariance
    {ι : Type*} (ω : Omega) (u : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    candidateWeightedGram volume (fun i => candidateSquarefreeWhiteKernel ω (u i) T)
      (fun _ => 1) =
      candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u T := by
  ext i j
  unfold candidateWhiteCovariance candidateWeightedGram
  rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : T < x
    · simp only [candidateSquarefreeWhiteKernel,
        indicator_of_mem (show x ∈ Ioi T from hx), one_mul]
      calc
        _ = (harperCandidateSquarefreeLogProcess ω (u i - x) *
            harperCandidateSquarefreeLogProcess ω (u j - x)) / (Real.sqrt x) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hT.trans hx).le]; ring
    · simp [candidateSquarefreeWhiteKernel, hx]

end Erdos.Problem1144
