module

public import Erdos.Problem1144.HarperCandidatePrimeWhiteComparisonCrossing

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators

namespace Erdos.Problem1144

/-- Summing the disjoint dependent prime family is exactly summing all primes
between the two exponential cutoffs, once each. -/
theorem candidate_sum_primeWhiteIndex {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) (F : ℕ → ℝ) :
    (∑ q : candidatePrimeWhiteIndex T h n, F q.2.val) =
      ∑ p ∈ (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (n : ℝ) * h)⌋₊).filter Nat.Prime,
        F p := by
  change (∑ q : Sigma (fun j : Fin n ↦ ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)), _) = _
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_coe_sort _ F]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h, F p) n]
  rw [← candidateLogPrimeBin_union hh n]
  symm
  apply Finset.sum_biUnion
  intro j _ k _ hjk
  exact candidateLogPrimeBin_disjoint hh hjk

/-- The actual prime covariance matrix is the full finite prime sum, with
literal normalized complete or squarefree coefficients. Extra endpoint
primes contribute zero by the zero extension of the process. -/
theorem candidate_comparison_prime_covariance_eq {ι : Type*} (sf : Bool) (ω : Omega)
    (t : ι → ℝ) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    candidateWeightedGram Measure.count (fun i ↦ candidateComparisonPrime sf ω (t i) T h n)
      (fun _ ↦ 1) = fun i k ↦
      ∑ p ∈ (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (n : ℝ) * h)⌋₊).filter Nat.Prime,
        (candidateComparisonProcess sf ω (t i - Real.log (p : ℝ)) / Real.sqrt p) *
        (candidateComparisonProcess sf ω (t k - Real.log (p : ℝ)) / Real.sqrt p) := by
  ext i k
  simp only [candidateWeightedGram, one_mul, integral_count, candidateComparisonPrime_eq]
  exact candidate_sum_primeWhiteIndex hh n (fun p : ℕ ↦
    (candidateComparisonProcess sf ω (t i - Real.log (p : ℝ)) / Real.sqrt p) *
    (candidateComparisonProcess sf ω (t k - Real.log (p : ℝ)) / Real.sqrt p))

end Erdos.Problem1144
