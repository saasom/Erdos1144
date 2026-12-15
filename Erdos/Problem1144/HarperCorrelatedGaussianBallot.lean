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
# A summably correlated Gaussian two-walk ballot

After the height-coherence scale, a covariance-matched Gaussian pair can be
written conditionally as `Y_j = lambda_j X_j + W_j`, where the `W_j` are
independent of the first walk.  The coefficients `lambda_j` decay
geometrically.  The linear lower guard in the logarithmic-ballot event then
makes the induced partial-sum drift uniformly bounded.  This is the mechanism
which avoids the artificial `n^-40` covariance cutoff.

This file first isolates the deterministic heart of that argument.
-/

/-- The elementary weighted geometric sum used by the conditional drift
bound. -/
theorem sum_range_succ_mul_half_pow_eq (n : Nat) :
    (∑ i ∈ Finset.range n,
        (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) =
      4 - (((2 * n + 4 : Nat) : Real) * (1 / 2 : Real) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring

theorem sum_range_succ_mul_half_pow_le_four (n : Nat) :
    (∑ i ∈ Finset.range n,
        (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) ≤ 4 := by
  rw [sum_range_succ_mul_half_pow_eq]
  have hnonneg : 0 ≤
      (((2 * n + 4 : Nat) : Real) * (1 / 2 : Real) ^ n) := by
    positivity
  linarith

/-- A path trapped between the logarithmic event's linear lower guard and
its flat upper envelope has increments of size at most `128(i+1)`. -/
theorem abs_coordinate_le_of_linear_partialSum_guard
    {n : Nat} (omega : Fin n → Real)
    (hlower : ∀ k : Fin n,
      -64 * (((k.val + 1 : Nat) : Real)) ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 1)
    (i : Fin n) :
    |omega i| ≤ 128 * (((i.val + 1 : Nat) : Real)) := by
  have habsSum (k : Fin n) :
      |Problem520.harperPathPartialSum omega k| ≤
        64 * (((k.val + 1 : Nat) : Real)) := by
    rw [abs_le]
    constructor
    · nlinarith [hlower k]
    · have hk : (1 : Real) ≤
          64 * (((k.val + 1 : Nat) : Real)) := by
        have : (1 : Real) ≤ ((k.val + 1 : Nat) : Real) := by
          exact_mod_cast (show 1 ≤ k.val + 1 by omega)
        nlinarith
      exact (hupper k).trans hk
  by_cases hi : i.val = 0
  · have hset : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hji
        apply Fin.eq_of_val_eq
        have hj0 : j.val = 0 := by omega
        exact hj0.trans hi.symm
      · rintro rfl
        exact le_rfl
    have hiBound := habsSum i
    unfold Problem520.harperPathPartialSum at hiBound
    rw [hset, Finset.sum_singleton] at hiBound
    have hiCast : (((i.val + 1 : Nat) : Real)) = 1 := by
      rw [hi]
      norm_num
    rw [hiCast] at hiBound ⊢
    linarith
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hset : Finset.Iic i = insert i (Finset.Iic p) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          change j.val ≤ p.val
          dsimp only [p]
          have hval : j.val < i.val := by
            have hle : j.val ≤ i.val := hj
            have hne : j.val ≠ i.val := by
              intro heq
              exact hji (Fin.eq_of_val_eq heq)
            omega
          omega
      · rintro (rfl | hj)
        · exact le_rfl
        · exact hj.trans (by
            change p.val ≤ i.val
            dsimp only [p]
            omega)
    have hinot : i ∉ Finset.Iic p := by
      simp only [Finset.mem_Iic]
      change ¬ i.val ≤ p.val
      dsimp only [p]
      omega
    have hsplit :
        Problem520.harperPathPartialSum omega i =
          omega i + Problem520.harperPathPartialSum omega p := by
      unfold Problem520.harperPathPartialSum
      rw [hset, Finset.sum_insert hinot]
    have hcoord : omega i =
        Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p := by
      linarith
    rw [hcoord]
    calc
      |Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p| ≤
          |Problem520.harperPathPartialSum omega i| +
            |Problem520.harperPathPartialSum omega p| := abs_sub _ _
      _ ≤ 64 * (((i.val + 1 : Nat) : Real)) +
          64 * (((p.val + 1 : Nat) : Real)) := by
        exact add_le_add (habsSum i) (habsSum p)
      _ ≤ 128 * (((i.val + 1 : Nat) : Real)) := by
        have hp : p.val + 1 ≤ i.val + 1 := by
          dsimp only [p]
          omega
        exact_mod_cast (show
          64 * (i.val + 1) + 64 * (p.val + 1) ≤
            128 * (i.val + 1) by omega)

/-! ## The conditional Gaussian two-walk estimate -/

/-- The triangular regression map `(X,W) ↦ (X, lambda*X+W)`. -/
def harperGaussianRegressionMap {n : Nat} (lambda : Fin n → Real)
    (z : (Fin n → Real) × (Fin n → Real)) :
    (Fin n → Real) × (Fin n → Real) :=
  (z.1, fun i ↦ lambda i * z.1 i + z.2 i)

theorem measurable_harperGaussianRegressionMap
    {n : Nat} (lambda : Fin n → Real) :
    Measurable (harperGaussianRegressionMap lambda) := by
  unfold harperGaussianRegressionMap
  apply measurable_fst.prodMk
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_const.mul
      ((measurable_pi_apply i).comp measurable_fst)).add
    ((measurable_pi_apply i).comp measurable_snd)

/-- The independent source law for a Gaussian regression representation. -/
noncomputable def harperGaussianRegressionSource
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    Measure ((Fin n → Real) × (Fin n → Real)) :=
  (Measure.pi (fun i ↦ gaussianReal 0 (variance i))).prod
    (Measure.pi (fun i ↦ gaussianReal 0 (residualVariance i)))

instance harperGaussianRegressionSource_isProbabilityMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    IsProbabilityMeasure
      (harperGaussianRegressionSource variance residualVariance) := by
  unfold harperGaussianRegressionSource
  infer_instance

/-- The corresponding correlated Gaussian path law. -/
noncomputable def harperRegressedGaussianTwoWalkMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    Measure ((Fin n → Real) × (Fin n → Real)) :=
  Measure.map (harperGaussianRegressionMap lambda)
    (harperGaussianRegressionSource variance residualVariance)

instance harperRegressedGaussianTwoWalkMeasure_isProbabilityMeasure
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    IsProbabilityMeasure
      (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda) := by
  unfold harperRegressedGaussianTwoWalkMeasure
  infer_instance

end
end Problem1144
end Erdos
