module

public import Erdos.Problem1144.HarperCandidateCovarianceTopCutoff
public import Erdos.Problem1144.HarperCandidateCovariancePerronComparison
public import Erdos.Problem1144.HarperCandidateGaussianAssembly

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144
open Erdos.Problem520

/-- The exact complete Euler endpoint has the same uniform Gaussian distance
budget as the exponential cutoff. -/
theorem candidate_exists_topEulerBandWhiteTotalError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (u : ι → ℝ) (T H B : ℝ),
      Real.log (harperBlockEndpoint 0 : ℝ) ≤ T → 0 < H →
      (∀ i, u i ≤ 3 / 2 * T) → (∀ i, u i ≤ B) →
      (∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T) u H T B ω ∂mu) ≤
        C * Fintype.card ι / H := by
  obtain ⟨C, hC, hb⟩ := candidate_exists_whiteEulerCutoffError_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ u T H B hTlog hH hu huB
  have hT : 0 < T := (Real.log_pos (by
    exact_mod_cast (harperBlockEndpoint_ge_sixteen 0).trans_lt'
      (by norm_num : 1 < 16))).trans_le hTlog
  have hY (i : ι) := candidateEulerTopCutoff_covers_prefix hTlog (hu i)
  have hY2 : 2 ≤ candidateEulerTopCutoff T :=
    (by norm_num : 2 ≤ 16).trans (harperBlockEndpoint_ge_sixteen _)
  unfold candidateEulerBandWhiteTotalError
  rw [integral_finsetSum _ (fun i _ =>
    candidate_integrable_eulerBandWhiteKernel_error _ hH hT B (u i) (huB i) (hY i))]
  calc
    _ ≤ ∑ i : ι, C / H := by
      apply Finset.sum_le_sum
      intro i _
      simp_rw [candidate_eulerBandWhiteKernel_error_eq _ _ H B (u i) hT (huB i)]
      exact hb _ H T B (u i) hY2 hH hT (candidateEulerTopCutoff_log_bounds hTlog).2 (hY i)
    _ = _ := by simp; ring

end Erdos.Problem1144
