module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.Model
public import Mathlib.Order.Filter.AtTopBot.Basic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open scoped BigOperators

namespace Erdos
namespace Problem1144

/-- Summatory function `S(N) = sum_{1 <= n <= N} f(n)`. -/
noncomputable def S (omega : Omega) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, f omega n

/-- For each cutoff, the summatory function is measurable. -/
theorem measurable_S (N : ℕ) :
    Measurable fun omega : Omega => S omega N := by
  unfold S
  exact Finset.measurable_sum _ fun n _ => measurable_f n

/-- The summatory function is bounded by the number of summands, since each
model value has absolute value one. -/
theorem abs_S_le_card (omega : Omega) (N : ℕ) :
    |S omega N| ≤ ((Finset.Icc 1 N).card : ℝ) := by
  unfold S
  calc
    |∑ n ∈ Finset.Icc 1 N, f omega n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |f omega n| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ((Finset.Icc 1 N).card : ℝ) := by
          simp [abs_f]

/-- Cruder but often convenient form of `abs_S_le_card`. -/
theorem abs_S_le (omega : Omega) (N : ℕ) :
    |S omega N| ≤ (N : ℝ) := by
  have h := abs_S_le_card omega N
  simpa [Nat.card_Icc] using! h

/-- Square-subsequence normalization `S((r + 1)^2) / (r + 1)`.

The shift avoids division by zero and keeps all sums indexed by `Finset.range`.
-/
noncomputable def Y (omega : Omega) (r : ℕ) : ℝ :=
  S omega ((r + 1) ^ 2) / (((r + 1 : ℕ) : ℝ))

end Problem1144
end Erdos
