module

public import Erdos.Problem520.HarperPrimeBlockAsymptotic
public import Erdos.Problem520.HarperCubicTail

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520

/-!
# Asymptotic diagonal drift of scheduled Harper blocks

The strong-PNT asymptotics for reciprocal and oscillatory prime mass imply
that the quadratic logarithmic drift tends uniformly to `log 2` on every
fixed noncentral frequency window.  The deterministic cubic Taylor budget
then transfers the same limit to the true logarithmic block mean.
-/

/-- The nonnegative second-harmonic correction in the diagonal quadratic
logarithmic mean. -/
noncomputable def harperScheduledDiagonalCorrection
    (y j : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
      ((p.1 : ℝ) * (p.1 + 1))

theorem harperScheduledDiagonalCorrection_nonneg
    (y j : ℕ) (t : ℝ) :
    0 ≤ harperScheduledDiagonalCorrection y j t := by
  unfold harperScheduledDiagonalCorrection
  exact Finset.sum_nonneg fun p hp ↦
    harperDiagonalCorrection_nonneg (by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
      omega) t

end Problem520
end Erdos
