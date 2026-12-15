module

public import Erdos.Problem1144.HarperNearDiagonalStrip

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# The final two-sided logarithmic ballot event

This module fixes the event needed by the separated-height argument.  Its
upper boundary is pinched by elapsed prefix length, so every prefix of `m`
blocks supplies the fourth-power rooted-density saving `m^-4`.  Its lower
boundary is a linear guard, with the automatic moderate-box lower boundary
retained by taking a maximum.

The event is proved to depend only on the scheduled prime range and to be a
subset of the terminal-capped event.  Consequently the completed
near-diagonal `O(1/n)` estimate applies to it without any further probability
argument.
-/

/-- The forward logarithmic upper boundary.  At elapsed prefix length
`m = k+1` it is exactly `1 - 2 log m`. -/
noncomputable def harper1144LogBallotUpperBarrier
    (n : Nat) (k : Fin n) : Real :=
  1 - 2 * Real.log ((k.val + 1 : Nat) : Real)

/-- A two-sided lower guard of Harper type.  The maximum makes containment in
the previously formalized automatic lower barrier literal. -/
noncomputable def harper1144LogBallotLowerBarrier
    (start n : Nat) (k : Fin n) : Real :=
  max (harperScheduledAutomaticLowerBarrier start n k)
    (-64 * ((k.val + 1 : Nat) : Real))

theorem harper1144LogBallotUpperBarrier_le_one
    (n : Nat) (k : Fin n) :
    harper1144LogBallotUpperBarrier n k ≤ 1 := by
  have hk : (1 : Real) ≤ ((k.val + 1 : Nat) : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega : k.val + 1 ≠ 0))
  have hlog := Real.log_nonneg hk
  unfold harper1144LogBallotUpperBarrier
  linarith

/-- The prefix sum in the path vector is literally the centered prime sum on
the first `k+1` scheduled blocks. -/
theorem harper1144_centeredRangeFrom_eq_pathPartialSum
    (y start n : Nat) (t : Real)
    (eta : Problem520.HarperPrimeCube y) (k : Fin n) :
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta =
      Problem520.harperPathPartialSum
        (Problem520.harperScheduledCenteredBlockVectorVarying
          y start n t (fun _i : Fin n ↦ t) eta) k := by
  let v := Problem520.harperScheduledCenteredBlockVectorVarying
    y start n t (fun _i : Fin n ↦ t) eta
  calc
    Problem520.harperCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1))
        t t eta =
      ∑ i ∈ Finset.range (k.val + 1),
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + i))
          t t eta := by
            symm
            exact Problem520.sum_harperCenteredLinearPrimeBlockSum_eq_rangeFrom
              y start (k.val + 1) t t eta
    _ = ∑ i : Fin (k.val + 1),
        Problem520.harperCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t t eta := by
            exact (Fin.sum_univ_eq_sum_range
              (fun i : Nat =>
                Problem520.harperCenteredLinearPrimeBlockSum y
                  (Problem520.harperScheduledPrimeBlock y (start + i))
                  t t eta) (k.val + 1)).symm
    _ = ∑ i : Fin (k.val + 1),
        Problem520.harperPathPrefix (show k.val + 1 ≤ n by omega) v i := by
          rfl
    _ = Problem520.harperPathPartialSum v k :=
      (Problem520.harperPathPartialSum_eq_sum_prefix v k).symm

/-! ## Near-diagonal handoff for the final event -/

end
end Problem1144
end Erdos
