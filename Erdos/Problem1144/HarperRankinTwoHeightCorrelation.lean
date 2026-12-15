module

public import Erdos.Problem1144.HarperRankinTwoHeightRestrictedMass

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Rankin-shifted two-height correlation

The dangerous two-height normalizer has exactly the same cosine-kernel form
after the Rankin shift, with `1/p` replaced by `p^(-1-a)`.  At
`a = 4V/log y` the replacement costs only a constant depending on `V`.
-/

/-- Fair one-prime normalizer of the product of two shifted Euler factors. -/
noncomputable def harperRankinTwoHeightPrimeNormalizer
    (p : ℕ) (a t s : ℝ) : ℝ :=
  ∫ b, harperRankinCoordinateFactor p a t b *
    harperRankinCoordinateFactor p a s b ∂Problem520.coin

theorem harperRankinTwoHeightPrimeNormalizer_eq
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeNormalizer p a t s =
      (harperRankinCoordinateFactor p a t false *
          harperRankinCoordinateFactor p a s false +
        harperRankinCoordinateFactor p a t true *
          harperRankinCoordinateFactor p a s true) / 2 := by
  unfold harperRankinTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]

theorem harperRankinCoordinateFactor_false_eq_base_sub
    (p : ℕ) (a t : ℝ) :
    harperRankinCoordinateFactor p a t false =
      harperRankinEulerNormalizer p a -
        2 * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) := by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq]
  simp only [Problem520.ε, Bool.false_eq_true, ite_false]
  unfold harperRankinEulerNormalizer
  ring

theorem harperRankinCoordinateFactor_true_eq_base_add
    (p : ℕ) (a t : ℝ) :
    harperRankinCoordinateFactor p a t true =
      harperRankinEulerNormalizer p a +
        2 * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) := by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq]
  simp only [Problem520.ε, ite_true]
  unfold harperRankinEulerNormalizer
  ring

theorem harperRankinCoordinateFactor_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (b : Bool) :
    0 < harperRankinCoordinateFactor p a t b := by
  let r : ℝ := harperRankinEulerRadius p a
  let c : ℝ := Real.cos (t * Real.log (p : ℝ))
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsqrtNonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (p : ℝ) ^ (2 : ℕ) = (p : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrtOne : 1 < Real.sqrt (p : ℝ) := by nlinarith
  have hinvSqrtOne : (Real.sqrt (p : ℝ))⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).2 hsqrtOne
  have hr1 : r < 1 :=
    (harperRankinEulerRadius_le_inv_sqrt hp.one_le ha).trans_lt
      hinvSqrtOne
  have hepsc : -1 ≤ Problem520.ε (fun _ ↦ b) p * c := by
    cases b
    · simp only [Problem520.ε, Bool.false_eq_true, ite_false, neg_mul,
        one_mul, neg_le_neg_iff]
      exact Real.cos_le_one _
    · simp only [Problem520.ε, ite_true, one_mul]
      exact Real.neg_one_le_cos _
  have hlinear : 0 <
      1 + Problem520.ε (fun _ ↦ b) p * r * c := by
    have hmul := mul_le_mul_of_nonneg_left hepsc hr
    dsimp only [r, c] at hmul ⊢
    nlinarith
  unfold harperRankinCoordinateFactor harperRankinEulerFactor
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hlinear) (sq_nonneg _)

/-- Exact shifted correlation-kernel formula at one prime. -/
theorem harperRankinTwoHeightPrimeNormalizer_eq_correlation
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeNormalizer p a t s =
      harperRankinEulerNormalizer p a ^ (2 : ℕ) +
        4 * harperRankinEulerRadius p a ^ (2 : ℕ) *
          Real.cos (t * Real.log (p : ℝ)) *
          Real.cos (s * Real.log (p : ℝ)) := by
  rw [harperRankinTwoHeightPrimeNormalizer_eq,
    harperRankinCoordinateFactor_false_eq_base_sub,
    harperRankinCoordinateFactor_false_eq_base_sub,
    harperRankinCoordinateFactor_true_eq_base_add,
    harperRankinCoordinateFactor_true_eq_base_add]
  ring

theorem harperRankinTwoHeightPrimeNormalizer_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightPrimeNormalizer p a t s := by
  rw [harperRankinTwoHeightPrimeNormalizer_eq]
  exact div_pos
    (add_pos
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t false)
        (harperRankinCoordinateFactor_pos hp ha s false))
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t true)
        (harperRankinCoordinateFactor_pos hp ha s true)))
    (by norm_num)

/-- One-prime correlation after removing both one-height normalizers. -/
noncomputable def harperRankinTwoHeightPrimeCorrelation
    (p : ℕ) (a t s : ℝ) : ℝ :=
  harperRankinTwoHeightPrimeNormalizer p a t s /
    harperRankinEulerNormalizer p a ^ (2 : ℕ)

theorem harperRankinTwoHeightPrimeCorrelation_eq
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeCorrelation p a t s =
      1 +
        (4 * harperRankinEulerRadius p a ^ (2 : ℕ) *
          Real.cos (t * Real.log (p : ℝ)) *
          Real.cos (s * Real.log (p : ℝ))) /
            harperRankinEulerNormalizer p a ^ (2 : ℕ) := by
  unfold harperRankinTwoHeightPrimeCorrelation
  rw [harperRankinTwoHeightPrimeNormalizer_eq_correlation]
  have hden : harperRankinEulerNormalizer p a ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero _ (harperRankinEulerNormalizer_pos p a).ne'
  rw [add_div, div_self hden]

theorem harperRankinTwoHeightPrimeCorrelation_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightPrimeCorrelation p a t s := by
  unfold harperRankinTwoHeightPrimeCorrelation
  exact div_pos (harperRankinTwoHeightPrimeNormalizer_pos hp ha t s)
    (pow_pos (harperRankinEulerNormalizer_pos p a) _)

/-- Product of all normalized shifted two-height correlation factors. -/
noncomputable def harperRankinTwoHeightCorrelation
    (y : ℕ) (a t s : ℝ) : ℝ :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperRankinTwoHeightPrimeCorrelation p.1 a t s

theorem harperRankinTwoHeightCorrelation_pos
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightCorrelation y a t s := by
  unfold harperRankinTwoHeightCorrelation
  exact Finset.prod_pos fun p _hp ↦
    harperRankinTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) ha t s

end

end Problem1144
end Erdos
