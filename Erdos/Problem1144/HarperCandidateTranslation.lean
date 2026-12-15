module

public import Erdos.Problem1144.HarperCandidateLaplaceIntegrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144

/-!
# A quantitative mean-square translation estimate for the complete model

Nonnegative pair correlations imply a covariance lower bound for nested
partial sums. After exponential normalization, integrating the resulting
second-moment difference telescopes. This gives a sufficient polynomial-loss
version of the candidate's translation estimate without counting nearby
square pairs individually.
-/

theorem candidate_integral_S_mul_S (M N : ℕ) :
    (∫ ω, S ω M * S ω N ∂mu) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, squareIndicator (m * n) := by
  unfold S
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      exact integral_f_mul_f_eq_squareIndicator
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1
    · intro n _
      exact integrable_f_mul_f m n
  · intro m _
    exact integrable_finsetSum _ fun n _ ↦ integrable_f_mul_f m n

/-- Every new complete-model pair correlation is nonnegative. -/
theorem candidate_integral_S_sq_le_cross {M N : ℕ} (hMN : M ≤ N) :
    (∫ ω, S ω M ^ 2 ∂mu) ≤ ∫ ω, S ω N * S ω M ∂mu := by
  simp_rw [pow_two]
  rw [candidate_integral_S_mul_S, candidate_integral_S_mul_S]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
  intro n _ _
  exact Finset.sum_nonneg fun m _ ↦ squareIndicator_nonneg _

/-- The zero extension at negative time agrees with the literal summatory
formula, because `floor(exp t)=0` there. -/
theorem candidate_logProcess_eq_S_div_exp (ω : Omega) (t : ℝ) :
    harperCandidateLogProcess ω t = S ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) := by
  by_cases ht : 0 ≤ t
  · simp [harperCandidateLogProcess, ht]
  · have hfloor : ⌊Real.exp t⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [harperCandidateLogProcess, ht, hfloor, S]

noncomputable def candidateLogSecondMoment (t : ℝ) : ℝ :=
  ∫ ω, harperCandidateLogProcess ω t ^ 2 ∂mu

theorem candidateLogSecondMoment_nonneg (t : ℝ) : 0 ≤ candidateLogSecondMoment t :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem candidateLogSecondMoment_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    candidateLogSecondMoment t = 0 := by
  simp [candidateLogSecondMoment, harperCandidateLogProcess, not_le.mpr ht]

theorem candidateLogSecondMoment_le_of_le {t L : ℝ} (hL : 0 ≤ L) (htL : t ≤ L) :
    candidateLogSecondMoment t ≤ 1 + L := by
  by_cases ht : 0 ≤ t
  · exact (candidate_integral_logProcess_sq_le ht).trans (by linarith)
  · rw [candidateLogSecondMoment_eq_zero_of_neg (lt_of_not_ge ht)]
    linarith

theorem candidate_integrable_logProcess_translation_sq (h t : ℝ) :
    Integrable (fun ω ↦ (harperCandidateLogProcess ω (t + h) -
      harperCandidateLogProcess ω t) ^ 2) mu := by
  have hu := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess (t + h)).aestronglyMeasurable).mpr
      (candidate_integrable_logProcess_sq (t + h))
  have hv := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess t).aestronglyMeasurable).mpr
      (candidate_integrable_logProcess_sq t)
  exact (hu.sub hv).integrable_sq

end Erdos.Problem1144
