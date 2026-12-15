module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperTwoHeightTilt

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Deterministic estimates after two-height prefix cancellation

The simultaneous ballot probability has already been removed in
`HarperTwoHeightTilt`.  This module bounds the deterministic likelihood cost
of the removed prefix and prepares the complementary correlation for the
remaining separation-strip argument.
-/

/-- The scheduled vertical drift differs from the diagonal mean of the same
prime prefix by an absolute constant.  This is just the summable mesh error;
it contains no probability estimate. -/
theorem exists_harperScheduledVerticalCumulativeDrift_diagonal_close :
    ∃ J : Nat, ∀ start n y : Nat, J ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t : Real, ∀ k : Fin n,
          |Problem520.harperScheduledVerticalCumulativeDrift
                y start n t k -
              Problem520.harperLogMainBlockMean y
                (Problem520.harperScheduledPrimeRangeFrom
                  y start (k.val + 1)) t t| ≤
            (9 / 64 : Real) := by
  obtain ⟨J, hperturb⟩ :=
    Problem520.exists_harperScheduledMovingHeightMainMeanPerturbation
  refine ⟨J, ?_⟩
  intro start n y hstart hy t k
  have hyi : ∀ i : Fin n,
      Problem520.harperBlockEndpoint (start + (i : Nat) + 1) ≤ y := by
    intro i
    exact (Problem520.monotone_harperBlockEndpoint (by omega)).trans hy
  have hpoint : ∀ i : Fin n,
      |Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i -
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t| ≤
        (9 / 2 : Real) *
          ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2)))) := by
    intro i
    simpa only [Problem520.harperScheduledMainMeanVectorVarying] using!
      hperturb 0 (start + (i : Nat)) y (by simpa using! (show
        J ≤ start + (i : Nat) by omega)) (hyi i)
        t (Problem520.harperScheduledVerticalCheckpoint start n t i)
        ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2))))
        (by positivity)
        (Problem520.harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
          start n t i)
  have hsum :
      |(∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| ≤
        (9 / 64 : Real) := by
    calc
      |(∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledMainMeanVectorVarying y start n t
            (Problem520.harperScheduledVerticalCheckpoint start n t) i) -
          ∑ i ∈ Finset.Iic k,
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| =
          |∑ i ∈ Finset.Iic k,
            (Problem520.harperScheduledMainMeanVectorVarying y start n t
                (Problem520.harperScheduledVerticalCheckpoint start n t) i -
              Problem520.harperLogMainBlockMean y
                (Problem520.harperScheduledPrimeBlock y
                  (start + (i : Nat))) t t)| := by
            rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ Finset.Iic k,
          |Problem520.harperScheduledMainMeanVectorVarying y start n t
              (Problem520.harperScheduledVerticalCheckpoint start n t) i -
            Problem520.harperLogMainBlockMean y
              (Problem520.harperScheduledPrimeBlock y
                (start + (i : Nat))) t t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (9 / 2 : Real) *
            ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2)))) :=
          Finset.sum_le_sum fun i _hi => hpoint i
      _ = (9 / 2 : Real) *
          (∑ i ∈ Finset.Iic k,
            ((1 : Real) / (64 * ((((i.val + 1 : Nat) : Real) ^ 2))))) := by
          rw [Finset.mul_sum]
      _ ≤ (9 / 2 : Real) * (1 / 32 : Real) :=
          mul_le_mul_of_nonneg_left
            (Problem520.sum_Iic_harperScheduledVerticalScaleBudget_le_one_thirtyTwo k)
            (by norm_num)
      _ = (9 / 64 : Real) := by norm_num
  have hrange :
      (∑ i ∈ Finset.Iic k,
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t) =
        Problem520.harperLogMainBlockMean y
          (Problem520.harperScheduledPrimeRangeFrom
            y start (k.val + 1)) t t := by
    rw [Problem520.sum_Iic_eq_sum_fin_prefix
      (fun q => Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeBlock y (start + q)) t t) k]
    rw [show
      (∑ i : Fin (k.val + 1),
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y
              (start + (i : Nat))) t t) =
        ∑ q ∈ Finset.range (k.val + 1),
          Problem520.harperLogMainBlockMean y
            (Problem520.harperScheduledPrimeBlock y (start + q)) t t by
      simpa using! (Fin.sum_univ_eq_sum_range
        (fun q : Nat => Problem520.harperLogMainBlockMean y
          (Problem520.harperScheduledPrimeBlock y (start + q)) t t)
        (k.val + 1))]
    exact Problem520.sum_harperLogMainBlockMean_eq_rangeFrom
      y start (k.val + 1) t t
  unfold Problem520.harperScheduledVerticalCumulativeDrift
  rw [hrange] at hsum
  exact hsum

/-- Reciprocal mass is additive over the consecutive scheduled prime union. -/
theorem sum_inv_harperScheduledPrimeRangeFrom_eq
    (y start m : Nat) :
    (∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start m,
        (p.1 : Real)⁻¹) =
      ∑ i : Fin m,
        Problem520.harperScheduledReciprocalMass y
          (start + (i : Nat)) := by
  unfold Problem520.harperScheduledPrimeRangeFrom
    Problem520.harperScheduledReciprocalMass
  rw [Finset.sum_biUnion
    (Problem520.pairwiseDisjoint_harperScheduledPrimeBlock_add
      y start m)]
  exact (Fin.sum_univ_eq_sum_range
    (fun i : Nat =>
      ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + i),
        (p.1 : Real)⁻¹) m).symm

end
end Problem1144
end Erdos
