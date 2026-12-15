module

public import Erdos.Problem1144.Statistics
public import Mathlib.Analysis.Real.Sqrt

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Filter

namespace Erdos
namespace Problem1144

/-- Normalized partial sum used in the statement of Erdős #1144.

The shift keeps the denominator away from zero while preserving the original
`N → ∞` assertion.
-/
noncomputable def normSum (omega : Omega) (N : ℕ) : ℝ :=
  S omega (N + 1) / Real.sqrt (((N + 1 : ℕ) : ℝ))

/-- For each cutoff, the normalized sum in the final statement is measurable. -/
theorem measurable_normSum (N : ℕ) :
    Measurable fun omega : Omega => normSum omega N := by
  unfold normSum
  exact (measurable_S (N + 1)).div_const _

/-- Deterministic envelope for every normalized partial sum. -/
theorem abs_normSum_le_sqrt (omega : Omega) (N : ℕ) :
    |normSum omega N| ≤ Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
  rw [normSum, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_pos : 0 < Real.sqrt (((N + 1 : ℕ) : ℝ)) :=
    Real.sqrt_pos_of_pos (by positivity)
  rw [div_le_iff₀ hsqrt_pos]
  have hS := abs_S_le omega (N + 1)
  rw [← pow_two, Real.sq_sqrt (by positivity)]
  exact hS

/-- Positive unboundedness along the square subsequence. -/
def SquareTarget : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ r : ℕ in atTop, A ≤ Y omega r

/-- Erdős #1144 target, stated with `Frequently` instead of extended limsup. -/
def Erdos1144 : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ normSum omega N

end Problem1144
end Erdos
