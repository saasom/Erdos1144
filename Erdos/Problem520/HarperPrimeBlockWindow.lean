module

public import Erdos.Problem520.HarperPrimeBlockArithmetic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval

noncomputable section

namespace Erdos
namespace Problem520

/-!
# Uniform prime-block bounds on noncentral Harper windows

The strong-PNT estimate in `HarperPrimeBlockArithmetic` is explicit but still
depends on the oscillatory frequency.  The local-shell argument only needs a
fixed compact noncentral window: `2 ≤ |tau| ≤ 2 * M`.  This file makes the
estimate uniform on that window and combines it with the reciprocal-prime
mass bounds to obtain numerical diagonal variance and drift estimates.
-/

theorem harperDiagonalPrimeMainMean_eq
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperLinearPrimeMean p t t - harperPrimeSecondHarmonic p t =
      (p : ℝ)⁻¹ +
        Real.cos (2 * (t * Real.log (p : ℝ))) / (2 * p) -
        (1 + Real.cos (2 * (t * Real.log (p : ℝ)))) /
          ((p : ℝ) * (p + 1)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqrt : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  unfold harperLinearPrimeMean harperPrimeSecondHarmonic harperTiltBias
  rw [Real.cos_two_mul]
  have hsqrtNe : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpR
  field_simp [hsqrtNe]
  rw [hsqrt]
  ring

theorem sum_harperScheduledPrimeBlock_cos_sq_div
    (y j : ℕ) (t : ℝ) :
    (∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1) =
      (1 / 2 : ℝ) *
        ((∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) +
          ∑ p ∈ harperScheduledPrimeBlock y j,
            Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show (2 * t) * Real.log (p.1 : ℝ) =
      2 * (t * Real.log (p.1 : ℝ)) by ring,
    Real.cos_two_mul]
  ring

theorem blockVariance_le_cos_sq_sum
    (y j : ℕ) (t : ℝ) :
    harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t ≤
      ∑ p ∈ harperScheduledPrimeBlock y j,
        Real.cos (t * Real.log (p.1 : ℝ)) ^ 2 / p.1 := by
  unfold harperLinearBlockVariance
  apply Finset.sum_le_sum
  intro p hp
  unfold harperLinearPrimeCenteredVariance
  rw [harperPrimeCoefficient_sq (by
    have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
    omega)]
  exact mul_le_of_le_one_right (by positivity)
    (one_sub_harperTiltBias_sq_le_one p.1 t)

theorem sixtyFour_le_prime_of_mem_harperScheduledPrimeBlock
    {y j : ℕ} {p : HarperPrimeIndex y}
    (hp : p ∈ harperScheduledPrimeBlock y j) :
    64 ≤ p.1 := by
  have hexp : 6 ≤ 16 * 2 ^ j := by
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hscale : 64 ≤ harperBlockEndpoint j := by
    unfold harperBlockEndpoint
    have hmono := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    norm_num at hmono ⊢
    exact hmono
  have hp' := (mem_harperScheduledPrimeBlock p).mp hp
  omega

theorem harperDiagonalCorrection_nonneg
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    0 ≤ (1 + Real.cos (2 * (t * Real.log (p : ℝ)))) /
      ((p : ℝ) * (p + 1)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  exact div_nonneg
    (by linarith [Real.neg_one_le_cos (2 * (t * Real.log (p : ℝ)))])
    (mul_nonneg hpR.le (by positivity))

theorem harperScheduledDiagonalMainMean_eq
    (y j : ℕ) (t : ℝ) :
    harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t =
      (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) +
        (1 / 2 : ℝ) *
          (∑ p ∈ harperScheduledPrimeBlock y j,
            Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1) -
        ∑ p ∈ harperScheduledPrimeBlock y j,
          (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
            ((p.1 : ℝ) * (p.1 + 1)) := by
  unfold harperLogMainBlockMean
  calc
    (∑ p ∈ harperScheduledPrimeBlock y j,
        (harperLinearPrimeMean p.1 t t -
          harperPrimeSecondHarmonic p.1 t)) =
        ∑ p ∈ harperScheduledPrimeBlock y j,
          ((p.1 : ℝ)⁻¹ +
            Real.cos (2 * (t * Real.log (p.1 : ℝ))) / (2 * p.1) -
            (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
              ((p.1 : ℝ) * (p.1 + 1))) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact harperDiagonalPrimeMainMean_eq (by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega) t
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      apply congrArg₂ (· - ·) ?_ rfl
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro p hp
      rw [show 2 * (t * Real.log (p.1 : ℝ)) =
          (2 * t) * Real.log (p.1 : ℝ) by ring]
      ring

end Problem520
end Erdos
