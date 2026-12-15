module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperGaussianTerminalBallot

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Correlation cost of omitted scheduled blocks

The strengthened terminal-capped ballot supplies four reciprocal powers of the path
length.  This file begins the complementary deterministic estimate: a run of
`n` scheduled prime blocks contributes at most an absolute constant times
`4^n` to the two-height correlation on the lower vertical band.

The factor `4` is sharp at the exponent level.  The difference-frequency
part contributes twice the reciprocal-prime mass, namely
`2 * n * log 2`; the sum-frequency and square terms are summable errors.
-/

/-- Restricted form of the one-prime logarithmic correlation majorant. -/
theorem log_harperSubsetCorrelation_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    Real.log (harperSubsetCorrelation y S t s) <=
      ∑ p ∈ S,
        (4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
  rw [harperSubsetCorrelation, Real.log_prod]
  · exact Finset.sum_le_sum fun p _hp =>
      log_harperTwoHeightPrimeCorrelation_le
        (Nat.prime_of_mem_primesBelow p.property) t s
  · intro p _hp
    exact (harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s).ne'

/-- The cross-height linear term is bounded by the two diagonal cosine-square
terms.  This is the finite-product Cauchy inequality in the form most useful
for scheduled arithmetic. -/
theorem log_harperSubsetCorrelation_le_diagonalCosineSq
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    Real.log (harperSubsetCorrelation y S t s) <=
      2 * (∑ p ∈ S,
        Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) +
      2 * (∑ p ∈ S,
        Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) +
      12 * (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
  refine (log_harperSubsetCorrelation_le y S t s).trans ?_
  calc
    (∑ p ∈ S,
        (4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat))) <=
      ∑ p ∈ S,
        (2 * (Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
              (p.1 : Real)) +
          2 * (Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
              (p.1 : Real)) +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp0 : (0 : Real) <= (p.1 : Real)⁻¹ := by positivity
            have hsq := sq_nonneg
              (Real.cos (t * Real.log (p.1 : Real)) -
                Real.cos (s * Real.log (p.1 : Real)))
            have hmul : 0 <=
                (Real.cos (t * Real.log (p.1 : Real)) -
                    Real.cos (s * Real.log (p.1 : Real))) ^ (2 : Nat) *
                  (p.1 : Real)⁻¹ := mul_nonneg hsq hp0
            rw [div_eq_mul_inv, div_eq_mul_inv]
            nlinarith
    _ = 2 * (∑ p ∈ S,
          Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
            (p.1 : Real)) +
        2 * (∑ p ∈ S,
          Real.cos (s * Real.log (p.1 : Real)) ^ (2 : Nat) /
            (p.1 : Real)) +
        12 * (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Cosine-square decomposition on an arbitrary finite prime-coordinate
set. -/
theorem sum_harperSubset_cos_sq_div
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y)) (t : Real) :
    (∑ p ∈ S,
        Real.cos (t * Real.log (p.1 : Real)) ^ (2 : Nat) /
          (p.1 : Real)) =
      (1 / 2 : Real) *
        ((∑ p ∈ S, (p.1 : Real)⁻¹) +
          ∑ p ∈ S,
            Real.cos ((2 * t) * Real.log (p.1 : Real)) /
              (p.1 : Real)) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show (2 * t) * Real.log (p.1 : Real) =
      2 * (t * Real.log (p.1 : Real)) by ring,
    Real.cos_two_mul]
  ring

/-- Oscillatory mass is additive over a consecutive scheduled range. -/
theorem sum_harperScheduledOscillationMass_eq_rangeFrom
    (y start n : Nat) (tau : Real) :
    (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) tau) =
      ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        Real.cos (tau * Real.log (p.1 : Real)) / (p.1 : Real) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledOscillationMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start n)]
  exact Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        Real.cos (tau * Real.log (p.1 : Real)) / (p.1 : Real)) n

/-- Inverse-square mass is additive over a consecutive scheduled range. -/
theorem sum_harperScheduledSquareMass_eq_rangeFrom
    (y start n : Nat) :
    (∑ i : Fin n,
        Problem520.harperScheduledSquareMass y (start + (i : Nat))) =
      ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledSquareMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start n)]
  exact Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        (p.1 : Real)⁻¹ ^ (2 : Nat)) n

/-- Product-to-sum decomposition of the linear two-height correlation over
a consecutive scheduled range. -/
theorem sum_harperScheduled_cross_eq_oscillation
    (y start n : Nat) (t s : Real) :
    (∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        4 * Real.cos (t * Real.log (p.1 : Real)) *
          Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹) =
      2 * (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (t - s)) +
      2 * (∑ i : Fin n,
        Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (t + s)) := by
  rw [sum_harperScheduledOscillationMass_eq_rangeFrom,
    sum_harperScheduledOscillationMass_eq_rangeFrom,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [show (t - s) * Real.log (p.1 : Real) =
      t * Real.log (p.1 : Real) - s * Real.log (p.1 : Real) by ring,
    show (t + s) * Real.log (p.1 : Real) =
      t * Real.log (p.1 : Real) + s * Real.log (p.1 : Real) by ring,
    Real.cos_sub, Real.cos_add]
  ring

/-- After the common-history scale of a dyadic height-gap shell, every
remaining consecutive range has uniformly bounded two-height correlation.
This is the arithmetic `buffer normalizer is bounded` estimate. -/
theorem exists_harperScheduledPostCommonRange_correlation_le_constant :
    ∃ D > 0, ∃ J : Nat,
      ∀ q start n y : Nat, J + (q + 1) ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                harperSubsetCorrelation y
                    (Problem520.harperScheduledPrimeRangeFrom y start n)
                    t s ≤ D := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hcum⟩ :=
    Problem520.exists_harperScheduledDyadicCumulativeErrorBounds
  let Ttheta : Real :=
    ∑' j : Nat, Problem520.harperScheduledThetaEnvelope c C j
  let Tsquare : Real :=
    ∑' j : Nat, Problem520.harperScheduledSquareEnvelope j
  let K : Real := 4 * (8 + 7 * Ttheta) + 12 * Tsquare
  refine ⟨Real.exp K, Real.exp_pos K, J, ?_⟩
  intro q start n y hstart hy t ht s hs hsep
  let udiff : Real := (t - s) / 2
  let usum : Real := (t + s) / 2
  have hdiffLower : (1 / 2 : Real) ^ ((q + 1) + 1) < |udiff| := by
    calc
      (1 / 2 : Real) ^ ((q + 1) + 1) =
          (1 / 2 : Real) ^ (q + 1) / 2 := by
            rw [pow_succ]
            ring
      _ < |t - s| / 2 := div_lt_div_of_pos_right hsep (by norm_num)
      _ = |udiff| := by
        dsimp only [udiff]
        rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hdiffUpper : |udiff| ≤ 1 := by
    rcases ht with ⟨htl, htu⟩
    rcases hs with ⟨hsl, hsu⟩
    have habs : |t - s| ≤ 1 / 6 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp only [udiff]
    rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
    linarith
  have hsumLower : (1 / 2 : Real) ^ (1 + 1) < |usum| := by
    have husumPos : 0 < usum := by
      dsimp only [usum]
      rcases ht with ⟨htl, _htu⟩
      rcases hs with ⟨hsl, _hsu⟩
      linarith
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    norm_num
    rcases ht with ⟨htl, _htu⟩
    rcases hs with ⟨hsl, _hsu⟩
    linarith
  have hsumUpper : |usum| ≤ 1 := by
    have husumNonneg : 0 ≤ usum := by
      dsimp only [usum]
      rcases ht with ⟨htl, _htu⟩
      rcases hs with ⟨hsl, _hsu⟩
      linarith
    rw [abs_of_nonneg husumNonneg]
    dsimp only [usum]
    rcases ht with ⟨_htl, htu⟩
    rcases hs with ⟨_hsl, hsu⟩
    linarith
  have hdiff := hcum (q + 1) start n y hstart hy
    (fun _ : Fin n ↦ udiff) (fun _ : Fin n ↦ udiff)
    (fun _ ↦ hdiffLower) (fun _ ↦ hdiffUpper) (fun _ ↦ by simp)
  have hstartSum : J + 1 ≤ start := by omega
  have hsum := hcum 1 start n y hstartSum hy
    (fun _ : Fin n ↦ usum) (fun _ : Fin n ↦ usum)
    (fun _ ↦ hsumLower) (fun _ ↦ hsumUpper) (fun _ ↦ by simp)
  have hdiffTail :=
    Problem520.harperScheduledDyadicOscillationTail_le hc hC.le
      (show q + 1 ≤ start by omega)
  have hsumTail :=
    Problem520.harperScheduledDyadicOscillationTail_le hc hC.le
      (show 1 ≤ start by omega)
  have hsquareTail := Problem520.harperScheduledErrorTail_le_tsum
    Problem520.harperScheduledSquareEnvelope_nonneg
    Problem520.summable_harperScheduledSquareEnvelope start
  have hOd :
      ∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t - s) ≤ 8 + 7 * Ttheta := by
    calc
      _ ≤ ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t - s)| :=
        Finset.sum_le_sum fun i _hi ↦ le_abs_self _
      _ = ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (2 * udiff)| := by
        congr 1
        funext i
        congr 2
        dsimp only [udiff]
        ring
      _ ≤ Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope
            (q + 1) c C) start := hdiff.2.1
      _ ≤ 8 + 7 * Ttheta := by simpa only [Ttheta] using! hdiffTail
  have hOs :
      ∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t + s) ≤ 8 + 7 * Ttheta := by
    calc
      _ ≤ ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (t + s)| :=
        Finset.sum_le_sum fun i _hi ↦ le_abs_self _
      _ = ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : Nat)) (2 * usum)| := by
        congr 1
        funext i
        congr 2
        dsimp only [usum]
        ring
      _ ≤ Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope 1 c C)
            start := hsum.2.1
      _ ≤ 8 + 7 * Ttheta := by simpa only [Ttheta] using! hsumTail
  have hQ :
      (∑ i : Fin n,
        Problem520.harperScheduledSquareMass y (start + (i : Nat))) ≤
          Tsquare := hdiff.2.2.trans (by
            simpa only [Tsquare] using! hsquareTail)
  have hlog := log_harperSubsetCorrelation_le y
    (Problem520.harperScheduledPrimeRangeFrom y start n) t s
  rw [Finset.sum_add_distrib,
    sum_harperScheduled_cross_eq_oscillation] at hlog
  have hQset :
      (∑ x ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
          12 * (x.1 : Real)⁻¹ ^ (2 : Nat)) =
        12 * ∑ i : Fin n,
          Problem520.harperScheduledSquareMass y (start + (i : Nat)) := by
    calc
      _ = 12 * (∑ x ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
          (x.1 : Real)⁻¹ ^ (2 : Nat)) := by rw [Finset.mul_sum]
      _ = _ := by rw [sum_harperScheduledSquareMass_eq_rangeFrom]
  rw [hQset] at hlog
  have hlogK : Real.log (harperSubsetCorrelation y
      (Problem520.harperScheduledPrimeRangeFrom y start n) t s) ≤ K := by
    dsimp only [K]
    nlinarith
  rw [← Real.exp_log (harperSubsetCorrelation_pos y
    (Problem520.harperScheduledPrimeRangeFrom y start n) t s)]
  exact Real.exp_le_exp.mpr hlogK

/-- A consecutive run of `n` sufficiently late scheduled blocks costs at
most an absolute constant times `4^n` in two-height correlation, uniformly
on the lower vertical band. -/
theorem exists_harperScheduledRange_correlation_le_four_pow :
    ∃ B > 0, ∃ J : Nat,
      ∀ start n y : Nat, J + 1 <= start ->
        Problem520.harperBlockEndpoint (start + n) <= y ->
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              harperSubsetCorrelation y
                  (Problem520.harperScheduledPrimeRangeFrom y start n)
                  t s <=
                B * (4 : Real) ^ n := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hbound⟩ :=
    Problem520.exists_harperScheduledDyadicCumulativeErrorBounds
  let Erec : Real :=
    ∑' j : Nat, Problem520.harperScheduledReciprocalEnvelope c₀ C₀ j
  let Eosc : Real :=
    ∑' j : Nat,
      Problem520.harperScheduledDyadicOscillationEnvelope 1 c C j
  let Esq : Real :=
    ∑' j : Nat, Problem520.harperScheduledSquareEnvelope j
  let K : Real := 2 * Erec + 2 * Eosc + 12 * Esq
  refine ⟨Real.exp K, Real.exp_pos K, J, ?_⟩
  intro start n y hstart hy t ht s hs
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let T : Real := ∑ i : Fin n,
    Problem520.harperScheduledReciprocalMass y (start + (i : Nat))
  let Ot : Real := ∑ i : Fin n,
    Problem520.harperScheduledOscillationMass y (start + (i : Nat)) (2 * t)
  let Os : Real := ∑ i : Fin n,
    Problem520.harperScheduledOscillationMass y (start + (i : Nat)) (2 * s)
  let Q : Real := ∑ i : Fin n,
    Problem520.harperScheduledSquareMass y (start + (i : Nat))
  have htBounds : (1 / 4 : Real) < |t| ∧ |t| <= 1 := by
    change (1 / 3 : Real) <= t ∧ t <= 1 / 2 at ht
    have ht0 : 0 <= t := by linarith
    rw [abs_of_nonneg ht0]
    constructor <;> linarith
  have hsBounds : (1 / 4 : Real) < |s| ∧ |s| <= 1 := by
    change (1 / 3 : Real) <= s ∧ s <= 1 / 2 at hs
    have hs0 : 0 <= s := by linarith
    rw [abs_of_nonneg hs0]
    constructor <;> linarith
  have htRaw := hbound 1 start n y hstart hy
    (fun _i : Fin n => t) (fun _i : Fin n => t)
    (fun _i => by norm_num; exact htBounds.1)
    (fun _i => htBounds.2) (fun _i => by simp)
  have hsRaw := hbound 1 start n y hstart hy
    (fun _i : Fin n => s) (fun _i : Fin n => s)
    (fun _i => by norm_num; exact hsBounds.1)
    (fun _i => hsBounds.2) (fun _i => by simp)
  have hrecTail :
      Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledReciprocalEnvelope c₀ C₀) start <=
        Erec := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      (Problem520.harperScheduledReciprocalEnvelope_nonneg hC₀.le)
      (Problem520.summable_harperScheduledReciprocalEnvelope hc₀ hC₀.le)
      start
  have hoscTail :
      Problem520.harperScheduledErrorTail
          (Problem520.harperScheduledDyadicOscillationEnvelope 1 c C) start <=
        Eosc := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      (Problem520.harperScheduledDyadicOscillationEnvelope_nonneg 1 hC.le)
      (Problem520.summable_harperScheduledDyadicOscillationEnvelope
        1 hc hC.le) start
  have hsqTail :
      Problem520.harperScheduledErrorTail
          Problem520.harperScheduledSquareEnvelope start <= Esq := by
    exact Problem520.harperScheduledErrorTail_le_tsum
      Problem520.harperScheduledSquareEnvelope_nonneg
      Problem520.summable_harperScheduledSquareEnvelope start
  have hT : T <= (n : Real) * Real.log 2 + Erec := by
    have h := le_of_abs_le htRaw.1
    dsimp only [T]
    linarith
  have hOt : Ot <= Eosc := by
    have habsSum : |Ot| <= ∑ i : Fin n,
        |Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (2 * t)| := by
      dsimp only [Ot]
      exact Finset.abs_sum_le_sum_abs _ _
    exact (le_abs_self Ot).trans
      (habsSum.trans (htRaw.2.1.trans hoscTail))
  have hOs : Os <= Eosc := by
    have habsSum : |Os| <= ∑ i : Fin n,
        |Problem520.harperScheduledOscillationMass y
          (start + (i : Nat)) (2 * s)| := by
      dsimp only [Os]
      exact Finset.abs_sum_le_sum_abs _ _
    exact (le_abs_self Os).trans
      (habsSum.trans (hsRaw.2.1.trans hoscTail))
  have hQ : Q <= Esq := by
    exact htRaw.2.2.trans hsqTail
  have hlog : Real.log (harperSubsetCorrelation y S t s) <=
      2 * (n : Real) * Real.log 2 + K := by
    have hbase := log_harperSubsetCorrelation_le_diagonalCosineSq
      y S t s
    rw [sum_harperSubset_cos_sq_div y S t,
      sum_harperSubset_cos_sq_div y S s] at hbase
    have hTset : (∑ p ∈ S, (p.1 : Real)⁻¹) = T := by
      simpa only [S, T] using!
        sum_inv_harperScheduledPrimeRangeFrom_eq y start n
    have hOtset :
        (∑ p ∈ S,
          Real.cos ((2 * t) * Real.log (p.1 : Real)) /
            (p.1 : Real)) = Ot := by
      symm
      simpa only [S, Ot] using!
        sum_harperScheduledOscillationMass_eq_rangeFrom y start n (2 * t)
    have hOsset :
        (∑ p ∈ S,
          Real.cos ((2 * s) * Real.log (p.1 : Real)) /
            (p.1 : Real)) = Os := by
      symm
      simpa only [S, Os] using!
        sum_harperScheduledOscillationMass_eq_rangeFrom y start n (2 * s)
    have hQset : (∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat)) = Q := by
      symm
      simpa only [S, Q] using!
        sum_harperScheduledSquareMass_eq_rangeFrom y start n
    rw [hTset, hOtset, hOsset, hQset] at hbase
    dsimp only [K]
    linarith
  rw [← Real.exp_log (harperSubsetCorrelation_pos y S t s)]
  calc
    Real.exp (Real.log (harperSubsetCorrelation y S t s)) <=
        Real.exp (2 * (n : Real) * Real.log 2 + K) :=
      Real.exp_le_exp.mpr hlog
    _ = Real.exp K * (4 : Real) ^ n := by
      rw [show 2 * (n : Real) * Real.log 2 =
          (n : Real) * (2 * Real.log 2) by ring,
        Real.exp_add, Real.exp_nat_mul,
        show Real.exp (2 * Real.log 2) = (4 : Real) by
          rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : Real) < 2)]
          norm_num]
      ring

/-! ## From a scheduled range to the omitted prime prefix -/

/-- Prime coordinates below the lower endpoint of a scheduled path. -/
def harperScheduledPrimePrefix (y start : Nat) :
    Finset (Problem520.HarperPrimeIndex y) :=
  Problem520.harperPrimeCoordinates y
    (fun p => p <= Problem520.harperBlockEndpoint start)

@[simp] theorem mem_harperScheduledPrimePrefix
    {y start : Nat} (p : Problem520.HarperPrimeIndex y) :
    p ∈ harperScheduledPrimePrefix y start ↔
      p.1 <= Problem520.harperBlockEndpoint start := by
  simp [harperScheduledPrimePrefix]

/-- A scheduled prime prefix splits into one fixed initial prefix and the
consecutive scheduled range after it. -/
theorem harperScheduledPrimePrefix_eq_union_rangeFrom
    {y J start : Nat} (hJ : J <= start) :
    harperScheduledPrimePrefix y start =
      harperScheduledPrimePrefix y J ∪
        Problem520.harperScheduledPrimeRangeFrom y J (start - J) := by
  have hendpoint : Problem520.harperBlockEndpoint J <=
      Problem520.harperBlockEndpoint start :=
    Problem520.monotone_harperBlockEndpoint hJ
  ext p
  simp only [mem_harperScheduledPrimePrefix, Finset.mem_union,
    Problem520.mem_harperScheduledPrimeRangeFrom]
  rw [show J + (start - J) = start by omega]
  omega

theorem disjoint_harperScheduledPrimePrefix_rangeFrom
    (y J n : Nat) :
    Disjoint (harperScheduledPrimePrefix y J)
      (Problem520.harperScheduledPrimeRangeFrom y J n) := by
  rw [Finset.disjoint_left]
  intro p hpPrefix hpRange
  have hpUpper := (mem_harperScheduledPrimePrefix p).mp hpPrefix
  have hpLower :=
    (Problem520.mem_harperScheduledPrimeRangeFrom p).mp hpRange |>.1
  omega

/-- Restricted correlation is multiplicative on disjoint coordinate sets. -/
theorem harperSubsetCorrelation_union
    (y : Nat) {S T : Finset (Problem520.HarperPrimeIndex y)}
    (hdis : Disjoint S T) (t s : Real) :
    harperSubsetCorrelation y (S ∪ T) t s =
      harperSubsetCorrelation y S t s *
        harperSubsetCorrelation y T t s := by
  unfold harperSubsetCorrelation
  exact Finset.prod_union hdis

/-- A deliberately coarse bound for a fixed finite prefix.  Its only role is
to absorb the finitely many blocks before the strong-PNT schedule begins. -/
theorem harperScheduledPrimePrefix_correlation_le_exp_card
    (y start : Nat) (t s : Real) :
    harperSubsetCorrelation y (harperScheduledPrimePrefix y start) t s <=
      Real.exp
        (16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real)) := by
  let P := harperScheduledPrimePrefix y start
  let e : Problem520.HarperPrimeIndex y ↪ Nat :=
    ⟨fun p => p.1, fun _ _ h => Subtype.ext h⟩
  have hcard : P.card <= Problem520.harperBlockEndpoint start + 1 := by
    have hsubset : P.map e ⊆
        Finset.range (Problem520.harperBlockEndpoint start + 1) := by
      intro q hq
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_map.mp hq
      have hp := (mem_harperScheduledPrimePrefix p).mp hpP
      simpa only [Finset.mem_range, e] using! Nat.lt_succ_of_le hp
    have := Finset.card_le_card hsubset
    simpa only [Finset.card_map, Finset.card_range] using! this
  have hterm : ∀ p ∈ P,
      4 * Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
          12 * (p.1 : Real)⁻¹ ^ (2 : Nat) <= 16 := by
    intro p hpP
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    have hpTwo : (2 : Real) <= p.1 := by exact_mod_cast hpPrime.two_le
    have hinv0 : (0 : Real) <= (p.1 : Real)⁻¹ := by positivity
    have hinv1 : (p.1 : Real)⁻¹ <= 1 := by
      exact (inv_le_one₀ (by positivity)).2 (by linarith)
    have hct : |Real.cos (t * Real.log (p.1 : Real))| <= 1 :=
      Real.abs_cos_le_one _
    have hcs : |Real.cos (s * Real.log (p.1 : Real))| <= 1 :=
      Real.abs_cos_le_one _
    have hprod : Real.cos (t * Real.log (p.1 : Real)) *
        Real.cos (s * Real.log (p.1 : Real)) <= 1 := by
      calc
        Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) <=
          |Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real))| := le_abs_self _
        _ = |Real.cos (t * Real.log (p.1 : Real))| *
            |Real.cos (s * Real.log (p.1 : Real))| := abs_mul _ _
        _ <= 1 * 1 := mul_le_mul hct hcs (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hlinear : 4 *
        (Real.cos (t * Real.log (p.1 : Real)) *
          Real.cos (s * Real.log (p.1 : Real))) *
          (p.1 : Real)⁻¹ <= 4 := by
      calc
        4 * (Real.cos (t * Real.log (p.1 : Real)) *
              Real.cos (s * Real.log (p.1 : Real))) *
            (p.1 : Real)⁻¹ <=
          4 * 1 * (p.1 : Real)⁻¹ := by gcongr
        _ <= 4 * 1 * 1 := by gcongr
        _ = 4 := by norm_num
    have hsquare : 12 * (p.1 : Real)⁻¹ ^ (2 : Nat) <= 12 := by
      nlinarith [sq_nonneg ((p.1 : Real)⁻¹),
        mul_self_le_mul_self (by positivity : (0 : Real) <= (p.1 : Real)⁻¹)
          hinv1]
    nlinarith
  have hlog : Real.log (harperSubsetCorrelation y P t s) <=
      16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real) := by
    calc
      Real.log (harperSubsetCorrelation y P t s) <=
          ∑ p ∈ P,
            (4 * Real.cos (t * Real.log (p.1 : Real)) *
                Real.cos (s * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹ +
              12 * (p.1 : Real)⁻¹ ^ (2 : Nat)) :=
        log_harperSubsetCorrelation_le y P t s
      _ <= ∑ _p ∈ P, (16 : Real) := Finset.sum_le_sum hterm
      _ = 16 * (P.card : Real) := by simp [mul_comm]
      _ <= 16 * ((Problem520.harperBlockEndpoint start + 1 : Nat) : Real) := by
        gcongr
  rw [← Real.exp_log (harperSubsetCorrelation_pos y P t s)]
  exact Real.exp_le_exp.mpr hlog

/-- The entire omitted lower prefix costs `O(4^start)`.  The constant absorbs
the fixed pre-PNT prefix, while the late scheduled portion uses the sharp
range estimate above. -/
theorem exists_harperScheduledPrimePrefix_correlation_le_four_pow :
    ∃ D > 0, ∃ J₀ : Nat, ∀ start y : Nat, J₀ <= start ->
      Problem520.harperBlockEndpoint start <= y ->
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            harperSubsetCorrelation y
                (harperScheduledPrimePrefix y start) t s <=
              D * (4 : Real) ^ start := by
  obtain ⟨B, hB, J, hrange⟩ :=
    exists_harperScheduledRange_correlation_le_four_pow
  let J₀ : Nat := J + 1
  let D : Real :=
    Real.exp
      (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) * B
  refine ⟨D, mul_pos (Real.exp_pos _) hB, J₀, ?_⟩
  intro start y hstart hy t ht s hs
  let P₀ := harperScheduledPrimePrefix y J₀
  let R := Problem520.harperScheduledPrimeRangeFrom y J₀ (start - J₀)
  have hsplit : harperScheduledPrimePrefix y start = P₀ ∪ R := by
    simpa only [P₀, R] using!
      harperScheduledPrimePrefix_eq_union_rangeFrom (y := y) hstart
  have hdis : Disjoint P₀ R := by
    simpa only [P₀, R] using!
      disjoint_harperScheduledPrimePrefix_rangeFrom y J₀ (start - J₀)
  have hendpoint : Problem520.harperBlockEndpoint (J₀ + (start - J₀)) <= y := by
    simpa only [show J₀ + (start - J₀) = start by omega] using! hy
  have hinitial : harperSubsetCorrelation y P₀ t s <=
      Real.exp
        (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) := by
    simpa only [P₀] using!
      harperScheduledPrimePrefix_correlation_le_exp_card y J₀ t s
  have hlate : harperSubsetCorrelation y R t s <=
      B * (4 : Real) ^ (start - J₀) := by
    simpa only [R] using!
      hrange J₀ (start - J₀) y (by simp [J₀]) hendpoint t ht s hs
  rw [hsplit, harperSubsetCorrelation_union y hdis]
  calc
    harperSubsetCorrelation y P₀ t s *
        harperSubsetCorrelation y R t s <=
      Real.exp
          (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
        (B * (4 : Real) ^ (start - J₀)) := by
          exact mul_le_mul hinitial hlate
            (harperSubsetCorrelation_pos y R t s).le (by positivity)
    _ <= D * (4 : Real) ^ start := by
      dsimp only [D]
      have hpow : (4 : Real) ^ (start - J₀) <= (4 : Real) ^ start := by
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le start J₀)
      calc
        Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            (B * (4 : Real) ^ (start - J₀)) =
          (Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            B) * (4 : Real) ^ (start - J₀) := by ring
        _ <= (Real.exp
              (16 * ((Problem520.harperBlockEndpoint J₀ + 1 : Nat) : Real)) *
            B) * (4 : Real) ^ start :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.exp_pos _).le hB.le)

/-! ## The half-logarithmic guard -/

/-! ## Unconditional scheduled one- and two-height outputs -/

end
end Problem1144
end Erdos
