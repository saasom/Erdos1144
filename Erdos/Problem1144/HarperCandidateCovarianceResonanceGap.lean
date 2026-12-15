module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144

/-- Integer coefficient of the gap between ordered positions `j` and
`j+1` in finite summation by parts. Only the first `j+1` signs occur. -/
def candidateSignedGapCoefficient (ε : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), ε i

/-- A sum of signs has the parity of its number of terms. No balance
assumption is needed, which also covers signs after reflecting heights. -/
theorem candidate_signedGapCoefficient_mod_two (ε : ℕ → ℤ) (j : ℕ)
    (hε : ∀ i < j + 1, ε i = 1 ∨ ε i = -1) :
    candidateSignedGapCoefficient ε j % 2 = ((j + 1 : ℕ) : ℤ) % 2 := by
  unfold candidateSignedGapCoefficient
  rw [Finset.sum_int_mod]
  have hsum : (∑ i ∈ Finset.range (j + 1), ε i % 2) =
      ∑ _i ∈ Finset.range (j + 1), (1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases hε i (Finset.mem_range.mp hi) with h | h <;> norm_num [h]
  rw [hsum]
  simp

/-- Every odd-length sign prefix has a nonzero integer gap coefficient. -/
theorem candidate_signedGapCoefficient_even_index_ne_zero
    (ε : ℕ → ℤ) (r : ℕ) (hε : ∀ i < 2 * r + 1, ε i = 1 ∨ ε i = -1) :
    candidateSignedGapCoefficient ε (2 * r) ≠ 0 := by
  have h := candidate_signedGapCoefficient_mod_two ε (2 * r) hε
  intro hz
  rw [hz] at h
  norm_num [Int.add_emod, Int.mul_emod] at h

/-- Exact finite summation by parts for signed heights. The total-sign
endpoint term is retained, so this identity remains valid after reflecting
negative heights and changing their effective signs. -/
theorem candidate_signedHeights_eq_endpoint_sub_gaps
    (n : ℕ) (ε : ℕ → ℤ) (t : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (ε i : ℝ) * t i) =
      ((∑ i ∈ Finset.range n, ε i : ℤ) : ℝ) * t (n - 1) -
        ∑ j ∈ Finset.range (n - 1),
          (candidateSignedGapCoefficient ε j : ℝ) * (t (j + 1) - t j) := by
  have h := Finset.sum_range_by_parts t (fun i => (ε i : ℝ)) n
  simpa only [smul_eq_mul, ← Int.cast_sum, mul_comm, candidateSignedGapCoefficient] using! h

end Erdos.Problem1144
