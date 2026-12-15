module

public import Erdos.Problem520.HarperScheduledUnconditional

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem520

/-!
# Unconditional relative interval comparison on moderate cells

The strong scheduled Fourier cutoff is doubly exponential in the block
index.  Consequently its CDF replacement error is eventually much smaller
than the Gaussian mass of an interval of width `(j + 1)\u207b\u00b2`, uniformly on
a growing moderate range.
-/

/-- The polynomial cell width used for the relative interval comparison. -/
noncomputable def harperScheduledRelativeIntervalWidth (j : ℕ) : ℝ :=
  (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹

theorem harperScheduledRelativeIntervalWidth_pos (j : ℕ) :
    0 < harperScheduledRelativeIntervalWidth j := by
  unfold harperScheduledRelativeIntervalWidth
  positivity

theorem harperScheduledRelativeIntervalWidth_le_one (j : ℕ) :
    harperScheduledRelativeIntervalWidth j ≤ 1 := by
  unfold harperScheduledRelativeIntervalWidth
  rw [inv_le_one₀]
  · norm_cast
    exact one_le_pow₀ (by omega : 1 ≤ j + 1)
  · positivity

end Problem520
end Erdos
