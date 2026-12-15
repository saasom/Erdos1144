module

public import Erdos.Problem520.HarperFiniteSlicing

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520

theorem harperCumulativeScheduledRelativeCellWidth_le_two
    (start n : ℕ) (k : Fin n) :
    harperCumulativeCellWidth (harperScheduledRelativeCellWidth start n) k ≤ 2 := by
  let e : Fin n ↪ ℕ :=
    ⟨fun i ↦ start + i.val + 1, by
      intro i j hij
      change start + i.val + 1 = start + j.val + 1 at hij
      apply Fin.ext

      omega⟩
  have hsum : harperCumulativeCellWidth
      (harperScheduledRelativeCellWidth start n) k =
        ∑ m ∈ (Finset.Iic k).map e, (((m : ℕ) : ℝ) ^ 2)⁻¹ := by
    unfold harperCumulativeCellWidth harperScheduledRelativeCellWidth
    rw [Finset.sum_map]
    rfl
  have hsubset : (Finset.Iic k).map e ⊆
      Finset.Ioo 0 (start + k.val + 2) := by
    intro m hm
    rw [Finset.mem_map] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [Finset.mem_Ioo]
    dsimp only [e]
    have hikFin : i ≤ k := by
      simpa only [Finset.mem_Iic] using! hi
    have hik : i.val ≤ k.val := hikFin
    change 0 < start + i.val + 1 ∧
      start + i.val + 1 < start + k.val + 2
    constructor <;> omega
  rw [hsum]
  calc
    (∑ m ∈ (Finset.Iic k).map e, (((m : ℕ) : ℝ) ^ 2)⁻¹) ≤
        ∑ m ∈ Finset.Ioo 0 (start + k.val + 2),
          (((m : ℕ) : ℝ) ^ 2)⁻¹ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun m _hm _hnot ↦ by positivity)
    _ ≤ 2 := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (start + k.val + 2)
      norm_num at h
      exact h

theorem harperExpandedPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
    {n : ℕ} (lower upper delta : Fin n → ℝ) :
    harperExpandedPartialSumBarrierSet lower upper delta ⊆
      gaussianWalkTimeBarrierSet n 0
        (fun k ↦ upper k + harperCumulativeCellWidth delta k) := by
  exact harperPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet
    (fun k ↦ lower k - harperCumulativeCellWidth delta k)
    (fun k ↦ upper k + harperCumulativeCellWidth delta k)

theorem harperExpandedLogBarrierSet_subset_gaussianWalkTimeBarrierSet
    {n : ℕ} (lower delta : Fin n → ℝ) (x c A : ℝ)
    (hwidth : ∀ k, harperCumulativeCellWidth delta k ≤ A) :
    harperExpandedPartialSumBarrierSet lower
        (fun k ↦ x + c * Real.log ((k.val + 2 : ℕ) : ℝ)) delta ⊆
      gaussianWalkTimeBarrierSet n 0
        (fun k ↦ x + A + c * Real.log ((k.val + 2 : ℕ) : ℝ)) := by
  refine (harperExpandedPartialSumBarrierSet_subset_gaussianWalkTimeBarrierSet lower
    (fun k ↦ x + c * Real.log ((k.val + 2 : ℕ) : ℝ)) delta).trans ?_
  intro omega homega
  exact gaussianWalkTimeBarrierSurvives_mono n 0
    (fun k ↦ by
      have := hwidth k
      linarith)
    homega

end Erdos.Problem520
