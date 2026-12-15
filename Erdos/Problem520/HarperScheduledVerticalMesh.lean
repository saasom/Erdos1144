module

public import Erdos.Problem520.HarperVerticalMesh
public import Erdos.Problem520.HarperScheduledOffDiagonal

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset Set

namespace Erdos.Problem520

/-!
# The scheduled vertical mesh

This file matches the dyadic vertical mesh to the doubly exponential Harper
block schedule.  Block `start + i` is evaluated at a reverse mesh level
which contains both `n - 1 - i` and a dyadic square refinement.  The latter
makes the `i`-th checkpoint error `O((i+1)⁻²)`, hence summable, while costing
only polynomial prefix entropy.

The whole checkpoint path factors through its level-zero checkpoint.  Thus a
single finite finest grid parametrizes all paths needed for a union bound.
-/

/-- Dyadic square refinement at prefix length `m`.  It is at least `m²`, and
using a power of two keeps all checkpoint grids genuinely nested. -/
def harperScheduledVerticalMeshRefinement (m : ℕ) : ℕ :=
  2 ^ (2 * Nat.clog 2 m)

theorem harperScheduledVerticalMeshRefinement_pos (m : ℕ) :
    0 < harperScheduledVerticalMeshRefinement m := by
  unfold harperScheduledVerticalMeshRefinement
  positivity

theorem sq_le_harperScheduledVerticalMeshRefinement (m : ℕ) :
    m ^ 2 ≤ harperScheduledVerticalMeshRefinement m := by
  have hm := Nat.le_pow_clog (by norm_num : 1 < 2) m
  unfold harperScheduledVerticalMeshRefinement
  rw [show 2 * Nat.clog 2 m = Nat.clog 2 m * 2 by omega, pow_mul]
  exact Nat.pow_le_pow_left hm 2

/-- The integer denominator used for the finest scheduled vertical spacing.
The factor `2048` leaves a factor-two margin in the off-diagonal condition. -/
def harperScheduledVerticalMeshDenominator (start n : ℕ) : ℕ :=
  2048 * harperScheduledVerticalMeshRefinement n * 2 ^ (start + n)

theorem harperScheduledVerticalMeshDenominator_pos (start n : ℕ) :
    0 < harperScheduledVerticalMeshDenominator start n := by
  unfold harperScheduledVerticalMeshDenominator
  exact Nat.mul_pos
    (Nat.mul_pos (by norm_num)
      (harperScheduledVerticalMeshRefinement_pos n))
    (pow_pos (by norm_num) _)

/-- Finest spacing for a path of `n` blocks beginning at block `start`. -/
noncomputable def harperScheduledVerticalMeshFinestSpacing
    (start n : ℕ) : ℝ :=
  (harperScheduledVerticalMeshDenominator start n : ℝ)⁻¹

theorem harperScheduledVerticalMeshFinestSpacing_pos (start n : ℕ) :
    0 < harperScheduledVerticalMeshFinestSpacing start n := by
  unfold harperScheduledVerticalMeshFinestSpacing
  apply inv_pos.mpr
  exact_mod_cast harperScheduledVerticalMeshDenominator_pos start n

/-- Reverse level assigned to the `i`-th block of a path of length `n`.
Besides the usual reverse index it removes the excess dyadic refinement
between the full path `n` and the prefix `i+1`. -/
def harperScheduledVerticalReverseLevel {n : ℕ} (i : Fin n) : ℕ :=
  n - 1 - i.val +
    (2 * Nat.clog 2 n - 2 * Nat.clog 2 (i.val + 1))

/-- Reverse level whose spacing is the finest spacing relevant to the first
`m` coordinates of an `n`-block path. -/
def harperScheduledVerticalPrefixLevel (n m : ℕ) : ℕ :=
  n - m + (2 * Nat.clog 2 n - 2 * Nat.clog 2 m)

/-- The mesh checkpoint used when evaluating block `start + i`. -/
noncomputable def harperScheduledVerticalCheckpoint
    (start n : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalReverseLevel i) t

/-- Exact logarithmic size of a scheduled block endpoint. -/
theorem log_harperBlockEndpoint_eq_sixteen_mul_two_pow (j : ℕ) :
    Real.log (harperBlockEndpoint j : ℝ) =
      ((16 * 2 ^ j : ℕ) : ℝ) * Real.log 2 := by
  unfold harperBlockEndpoint
  rw [show ((2 ^ (16 * 2 ^ j) : ℕ) : ℝ) =
      (2 : ℝ) ^ (16 * 2 ^ j) by norm_cast,
    Real.log_pow]

/-- Reverse mesh spacing times the local endpoint logarithm is the reciprocal
of the dyadic square refinement at the current prefix. -/
theorem harperScheduledVerticalMeshSpacing_mul_log_endpoint
    (start n : ℕ) (i : Fin n) :
    harperVerticalMeshSpacing
        (harperScheduledVerticalMeshFinestSpacing start n)
        (harperScheduledVerticalReverseLevel i) *
      Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) =
        Real.log 2 /
          (128 * harperScheduledVerticalMeshRefinement (i.val + 1)) := by
  have hclog : Nat.clog 2 (i.val + 1) ≤ Nat.clog 2 n := by
    exact Nat.clog_mono_right 2 (by omega)
  have hexp : harperScheduledVerticalReverseLevel i +
        (start + i.val + 1) + 2 * Nat.clog 2 (i.val + 1) =
      start + n + 2 * Nat.clog 2 n := by
    unfold harperScheduledVerticalReverseLevel
    omega
  have hpow :
      ((2 ^ harperScheduledVerticalReverseLevel i : ℕ) : ℝ) *
          ((2 ^ (start + i.val + 1) : ℕ) : ℝ) *
          (harperScheduledVerticalMeshRefinement (i.val + 1) : ℝ) =
        (harperScheduledVerticalMeshRefinement n : ℝ) *
          ((2 ^ (start + n) : ℕ) : ℝ) := by
    norm_cast
    unfold harperScheduledVerticalMeshRefinement
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
    ring
  have hrefineN0 :
      (harperScheduledVerticalMeshRefinement n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos n)
  have hrefineI0 :
      (harperScheduledVerticalMeshRefinement (i.val + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos (i.val + 1))
  have hblock0 : ((2 ^ (start + n) : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [log_harperBlockEndpoint_eq_sixteen_mul_two_pow]
  unfold harperVerticalMeshSpacing
    harperScheduledVerticalMeshFinestSpacing
    harperScheduledVerticalMeshDenominator
  push_cast
  rw [show (16 : ℝ) * (2 : ℝ) ^ (start + i.val + 1) =
      16 * ((2 ^ (start + i.val + 1) : ℕ) : ℝ) by norm_cast]
  rw [show (2 : ℝ) ^ harperScheduledVerticalReverseLevel i =
      ((2 ^ harperScheduledVerticalReverseLevel i : ℕ) : ℝ) by norm_cast]
  rw [show (2 : ℝ) ^ (start + n) =
      ((2 ^ (start + n) : ℕ) : ℝ) by norm_cast]
  field_simp [hrefineN0, hrefineI0, hblock0]
  nlinarith [hpow]

/-- Sharpened scale-local checkpoint bound.  Summing this over at most `n`
coordinates costs only an absolute constant. -/
theorem harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
    (start n : ℕ) (t : ℝ) (i : Fin n) :
    |harperScheduledVerticalCheckpoint start n t i - t| *
        Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
      (1 : ℝ) / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := by
  have hδ := harperScheduledVerticalMeshFinestSpacing_pos start n
  have hmove :
      |harperScheduledVerticalCheckpoint start n t i - t| <
        harperVerticalMeshSpacing
          (harperScheduledVerticalMeshFinestSpacing start n)
          (harperScheduledVerticalReverseLevel i) := by
    simpa only [harperScheduledVerticalCheckpoint, abs_sub_comm] using!
      abs_sub_harperVerticalMeshPoint_lt_spacing hδ
        (harperScheduledVerticalReverseLevel i) t
  have hlog : 0 <
      Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < harperBlockEndpoint (start + i.val + 1) by
      have := harperBlockEndpoint_ge_sixteen (start + i.val + 1)
      omega)
  calc
    |harperScheduledVerticalCheckpoint start n t i - t| *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
        harperVerticalMeshSpacing
            (harperScheduledVerticalMeshFinestSpacing start n)
            (harperScheduledVerticalReverseLevel i) *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hmove.le hlog.le
    _ = Real.log 2 /
          (128 * harperScheduledVerticalMeshRefinement (i.val + 1)) :=
      harperScheduledVerticalMeshSpacing_mul_log_endpoint start n i
    _ ≤ 1 / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := by
      have hrefineNat :=
        sq_le_harperScheduledVerticalMeshRefinement (i.val + 1)
      have hrefine : (((i.val + 1 : ℕ) : ℝ) ^ 2) ≤
          harperScheduledVerticalMeshRefinement (i.val + 1) := by
        exact_mod_cast hrefineNat
      have hsq : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hrefinePos : (0 : ℝ) <
          harperScheduledVerticalMeshRefinement (i.val + 1) := by
        exact_mod_cast
          harperScheduledVerticalMeshRefinement_pos (i.val + 1)
      rw [div_le_div_iff₀ (by positivity :
        (0 : ℝ) < 128 * harperScheduledVerticalMeshRefinement (i.val + 1))
        (by positivity :
          (0 : ℝ) < 64 * ((i.val + 1 : ℕ) : ℝ) ^ 2)]
      nlinarith [Real.log_two_lt_d9]

/-- Every reverse checkpoint satisfies the precise scale-local hypothesis used
by the scheduled off-diagonal moment bounds. -/
theorem harperScheduledVerticalCheckpoint_offDiagonalCondition
    (start n : ℕ) (t : ℝ) (i : Fin n) :
    |harperScheduledVerticalCheckpoint start n t i - t| *
        Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
      (1 / 64 : ℝ) := by
  have hrefined :=
    harperScheduledVerticalCheckpoint_refinedOffDiagonalCondition
      start n t i
  have hi : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (i.val + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
    nlinarith
  calc
    |harperScheduledVerticalCheckpoint start n t i - t| *
          Real.log (harperBlockEndpoint (start + i.val + 1) : ℝ) ≤
        1 / (64 * ((i.val + 1 : ℕ) : ℝ) ^ 2) := hrefined
    _ ≤ 1 / 64 := by
      exact (div_le_div_iff₀ (by positivity :
        (0 : ℝ) < 64 * ((i.val + 1 : ℕ) : ℝ) ^ 2)
        (by norm_num : (0 : ℝ) < 64)).2
          (by nlinarith)

/-! ## The path is determined by one finest checkpoint -/

/-! ## Finite path family for a union bound -/

/-! ## Direct bridge to scheduled off-diagonal moments -/

end Erdos.Problem520
