module

public import Erdos.Problem520.HarperPrimeBlockAsymptotic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520

/-!
# Fair inverse moments of Rademacher Euler factors

The reciprocal lower barrier in Harper's Rademacher argument is controlled
under the fair sign law.  At one prime its expectation has an exact rational
form.  Its logarithm has first-order term

`(1 + 2 * cos (2 * u * log p)) / p`

and an `O(p⁻²)` remainder, which is summable over the primes.  This file
records that calculation independently of the tilted Gaussian comparison.
-/

/-- The fair one-prime expectation of the reciprocal squared Euler factor. -/
noncomputable def harperInverseEulerPrimeMoment (p : ℕ) (u : ℝ) : ℝ :=
  ∫ b, (harperCoordinateFactor p u b)⁻¹ ∂coin

theorem harperCoordinateFactor_pos
    {p : ℕ} (hp : p.Prime) (u : ℝ) (b : Bool) :
    0 < harperCoordinateFactor p u b := by
  unfold harperCoordinateFactor
  exact harperEulerFactor_pos (fun _ ↦ b) hp u

theorem harperInverseEulerPrimeMoment_pos
    {p : ℕ} (hp : p.Prime) (u : ℝ) :
    0 < harperInverseEulerPrimeMoment p u := by
  unfold harperInverseEulerPrimeMoment
  rw [integral_coin_bool]
  exact div_pos
    (add_pos (inv_pos.mpr (harperCoordinateFactor_pos hp u false))
      (inv_pos.mpr (harperCoordinateFactor_pos hp u true)))
    (by norm_num)

/-! ## The sharp logarithmic majorant

The numerical constant `16` is deliberately uncomplicated.  The important
point is that the linear coefficient, including its oscillation, is kept
exact and the error is on the summable `p⁻²` scale.
-/

/-! ## Finite fair products -/

/-- Reciprocal Euler energy over a finite set of prime coordinates. -/
noncomputable def harperInverseEulerBlockProduct
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∏ p ∈ S, (harperCoordinateFactor p.1 u (eta p))⁻¹

/-! ## Scheduled inverse-square control -/

/-- On a scheduled block, inverse-square mass is its reciprocal mass times
at most the inverse lower endpoint. -/
theorem sum_harperScheduledPrimeBlock_inv_sq_le
    (y j : ℕ) :
    (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ ^ 2) ≤
      (harperBlockEndpoint j : ℝ)⁻¹ *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hpBlock
  have hApos : (0 : ℝ) < harperBlockEndpoint j := by
    exact_mod_cast harperBlockEndpoint_pos j
  have hpPos : (0 : ℝ) < p.1 := by
    exact_mod_cast (show 0 < p.1 by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpBlock
      omega)
  have hAp : (harperBlockEndpoint j : ℝ) ≤ p.1 := by
    exact_mod_cast ((mem_harperScheduledPrimeBlock p).mp hpBlock).1.le
  have hinv : (p.1 : ℝ)⁻¹ ≤ (harperBlockEndpoint j : ℝ)⁻¹ :=
    inv_anti₀ hApos hAp
  calc
    (p.1 : ℝ)⁻¹ ^ 2 = (p.1 : ℝ)⁻¹ * (p.1 : ℝ)⁻¹ := by ring
    _ ≤ (harperBlockEndpoint j : ℝ)⁻¹ * (p.1 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hpPos.le)

end Problem520
end Erdos
