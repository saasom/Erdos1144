module

public import Erdos.Problem1144.HarperCandidateCovarianceRowResonance

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144
noncomputable section

/-- Labels for resonance cells meeting the original `n`-coordinate height
window. This range is chosen before any enlargement in gap coordinates. -/
def candidateCovarianceResonanceLabels (n : ℕ) (M e : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-((n : ℝ) * M + e)⌉ ⌊(n : ℝ) * M + e⌋

theorem candidate_mem_resonanceLabels_iff (n : ℕ) (M e : ℝ) (m : ℤ) :
    m ∈ candidateCovarianceResonanceLabels n M e ↔
      |(m : ℝ)| ≤ (n : ℝ) * M + e := by
  simp only [candidateCovarianceResonanceLabels, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, abs_le]

/-- Exact finite-label count. -/
theorem candidate_card_resonanceLabels (n : ℕ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    (candidateCovarianceResonanceLabels n M e).card =
      2 * ⌊(n : ℝ) * M + e⌋.toNat + 1 := by
  have hR : 0 ≤ (n : ℝ) * M + e := by positivity
  have hf : 0 ≤ ⌊(n : ℝ) * M + e⌋ := Int.floor_nonneg.mpr hR
  rw [candidateCovarianceResonanceLabels, Int.ceil_neg, Int.card_Icc]
  omega

/-- The total number of possible cells is at most `2(nM+e)+1`, with no
quadratic loss in the number of original heights. -/
theorem candidate_card_resonanceLabels_le (n : ℕ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    ((candidateCovarianceResonanceLabels n M e).card : ℝ) ≤
      2 * ((n : ℝ) * M + e) + 1 := by
  have hf : 0 ≤ ⌊(n : ℝ) * M + e⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : (⌊(n : ℝ) * M + e⌋.toNat : ℝ) = (⌊(n : ℝ) * M + e⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hf
  rw [candidate_card_resonanceLabels n M e hM he]
  push_cast
  rw [hcast]
  linarith [Int.floor_le ((n : ℝ) * M + e)]

end
end Erdos.Problem1144
