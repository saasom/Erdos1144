module

public import Erdos.Problem1144.HarperLogBarrierBallot

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Lower transfer for the elapsed-prefix logarithmic ballot

This file isolates the probabilistic first-moment needle from the already
completed reverse local-limit comparison.  The Gaussian input must be proved
for the cumulatively contracted logarithmic corridor.  The theorems below
then transfer it, with the fixed `3/4` reverse-comparison constant and only the
geometric moderate-box loss, to the literal tilted Rademacher cube event.
-/

/-- The Gaussian corridor which reserves exactly the cumulative lattice
width required by reverse finite slicing. -/
noncomputable def harper1144ContractedGaussianLogBallotEvent
    (start n : Nat) : Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => harper1144LogBallotLowerBarrier start n k +
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)
    (fun k => harper1144LogBallotUpperBarrier n k -
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)

/-- A schedule-free core event for the one-height analytic theorem.  The
half-unit upper slack pays for every cumulative lattice width once the
scheduled path starts at block `16`; the linear lower guard is stronger than
the literal contracted lower boundary. -/
noncomputable def harper1144GaussianLogBallotCoreEvent
    (n : Nat) : Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => -32 * ((k.val + 1 : Nat) : Real))
    (fun k => (1 / 2 : Real) -
      2 * Real.log ((k.val + 1 : Nat) : Real))

theorem measurableSet_harper1144GaussianLogBallotCoreEvent
    (n : Nat) :
    MeasurableSet (harper1144GaussianLogBallotCoreEvent n) := by
  unfold harper1144GaussianLogBallotCoreEvent
  exact Problem520.measurableSet_harperPartialSumBarrierSet _ _

/-- The entire cumulative reverse-slicing mesh is at most `1/start`. -/
theorem harperCumulativeScheduledRelativeCellWidth_le_inv
    {start n : Nat} (hstart : 0 < start) (k : Fin n) :
    Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k <=
      1 / (start : Real) := by
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  have hpartial :
      (∑ i ∈ Finset.Iic k, delta i) <= ∑ i : Fin n, delta i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ _
    · intro i _hi _hnot
      exact (Problem520.harperScheduledRelativeIntervalWidth_pos
        (start + (i : Nat))).le
  calc
    Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k =
        ∑ i ∈ Finset.Iic k, delta i := rfl
    _ <= ∑ i : Fin n, delta i := hpartial
    _ <= 1 / (start : Real) := by
      simpa only [delta, Problem520.harperScheduledRelativeCellWidth] using!
        sum_fin_harperScheduledRelativeIntervalWidth_le_inv start n hstart

/-- At block `16` and beyond, every scheduled moderate radius is at least
`32`. -/
theorem thirtyTwo_le_harperScheduledModerateRadius
    {start n : Nat} (hstart : 16 <= start) (i : Fin n) :
    (32 : Real) <= Problem520.harperScheduledModerateRadius start n i := by
  have hindex : 16 <= start + (i : Nat) := by omega
  have hpowNat : 2 ^ 16 <= 2 ^ (start + (i : Nat)) :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hindex
  have hpowReal : (65536 : Real) <=
      ((2 ^ (start + (i : Nat)) : Nat) : Real) := by
    exact_mod_cast hpowNat
  have hsqrt : (256 : Real) <= Real.sqrt
      (((2 ^ (start + (i : Nat)) : Nat) : Real)) := by
    have := Real.sqrt_le_sqrt hpowReal
    norm_num at this ⊢
    exact this
  have hradius :=
    Problem520.one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius
      i (by omega : 8 <= start + (i : Nat))
  nlinarith

/-- The schedule-free core corridor lies inside the exact contracted
logarithmic corridor consumed by reverse slicing. -/
theorem harper1144GaussianLogBallotCoreEvent_subset_contracted
    {start n : Nat} (hstart : 16 <= start) :
    harper1144GaussianLogBallotCoreEvent n ⊆
      harper1144ContractedGaussianLogBallotEvent start n := by
  intro omega homega k
  have hkCore := homega k
  let delta := Problem520.harperScheduledRelativeCellWidth start n
  let width := Problem520.harperCumulativeCellWidth delta k
  have hwidthNonneg : 0 <= width := by
    dsimp only [width]
    exact Problem520.harperCumulativeCellWidth_nonneg
      (fun i => (Problem520.harperScheduledRelativeIntervalWidth_pos
        (start + (i : Nat))).le) k
  have hwidthInv : width <= 1 / (start : Real) := by
    simpa only [width, delta] using!
      harperCumulativeScheduledRelativeCellWidth_le_inv (by omega) k
  have hstartReal : (16 : Real) <= start := by exact_mod_cast hstart
  have hwidthHalf : width <= (1 / 2 : Real) :=
    hwidthInv.trans (by
      exact (one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2)
        (by linarith : (2 : Real) <= start)))
  have hsumRadius :
      32 * ((k.val + 1 : Nat) : Real) <=
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start n i := by
    calc
      32 * ((k.val + 1 : Nat) : Real) =
          ∑ _i ∈ Finset.Iic k, (32 : Real) := by
        simp
        ring
      _ <= ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start n i := by
        exact Finset.sum_le_sum fun i _hi =>
          thirtyTwo_le_harperScheduledModerateRadius hstart i
  have hlowerContracted :
      harper1144LogBallotLowerBarrier start n k + width <=
        -32 * ((k.val + 1 : Nat) : Real) := by
    unfold harper1144LogBallotLowerBarrier
      harperScheduledAutomaticLowerBarrier
    rw [← max_add_add_right]
    apply max_le
    · dsimp only [width, delta]
      linarith
    · have hkm : (1 : Real) <= ((k.val + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 <= k.val + 1 by omega)
      linarith
  have hupperContracted :
      (1 / 2 : Real) -
          2 * Real.log ((k.val + 1 : Nat) : Real) <=
        harper1144LogBallotUpperBarrier n k - width := by
    unfold harper1144LogBallotUpperBarrier
    linarith
  exact ⟨hlowerContracted.trans hkCore.1,
    hkCore.2.trans hupperContracted⟩

end

end Problem1144
end Erdos
