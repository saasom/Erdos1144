module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperGaussianBallotLower

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Exact two-height tilted product law

The product of two Euler densities is again a product tilt of the fair prime
cube.  This module isolates its one-prime normalizer and normalized product
law.  It is the natural probability measure under which the remaining
two-height ballot intersection must be estimated.
-/

/-- Fair one-prime normalizer for the product of the squared Euler factors at
heights `t` and `s`. -/
noncomputable def harperTwoHeightPrimeNormalizer
    (p : Nat) (t s : Real) : Real :=
  ∫ b, Problem520.harperCoordinateFactor p t b *
    Problem520.harperCoordinateFactor p s b ∂Problem520.coin

theorem harperTwoHeightPrimeNormalizer_eq
    (p : Nat) (t s : Real) :
    harperTwoHeightPrimeNormalizer p t s =
      (Problem520.harperCoordinateFactor p t false *
          Problem520.harperCoordinateFactor p s false +
        Problem520.harperCoordinateFactor p t true *
          Problem520.harperCoordinateFactor p s true) / 2 := by
  unfold harperTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]

theorem harperCoordinateFactor_false_eq_base_sub
    {p : Nat} (hp : p.Prime) (t : Real) :
    Problem520.harperCoordinateFactor p t false =
      1 + (p : Real)⁻¹ -
        2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) := by
  rw [Problem520.harperCoordinateFactor,
    Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
  simp only [Problem520.ε, Bool.false_eq_true, ite_false]
  ring

theorem harperCoordinateFactor_true_eq_base_add
    {p : Nat} (hp : p.Prime) (t : Real) :
    Problem520.harperCoordinateFactor p t true =
      1 + (p : Real)⁻¹ +
        2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) := by
  rw [Problem520.harperCoordinateFactor,
    Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
  simp only [Problem520.ε, ite_true]
  ring

/-- Exact correlation-kernel formula for the one-prime two-height
normalizer.  All dependence on the separation of the heights is contained in
the product of the two cosines. -/
theorem harperTwoHeightPrimeNormalizer_eq_correlation
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightPrimeNormalizer p t s =
      (1 + (p : Real)⁻¹) ^ (2 : Nat) +
        4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hsqrt : Real.sqrt (p : Real) ≠ 0 :=
    (Real.sqrt_pos.2 hpR).ne'
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt hpR.le
  let A : Real := 1 + (p : Real)⁻¹
  let Bt : Real :=
    2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real)
  let Bs : Real :=
    2 * Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)
  have htfalse : Problem520.harperCoordinateFactor p t false = A - Bt := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
    simp only [Problem520.ε, Bool.false_eq_true, ite_false]
    dsimp [A, Bt]
    ring
  have httrue : Problem520.harperCoordinateFactor p t true = A + Bt := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
    simp only [Problem520.ε, ite_true]
    dsimp [A, Bt]
    ring
  have hsfalse : Problem520.harperCoordinateFactor p s false = A - Bs := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => false) hp.pos]
    simp only [Problem520.ε, Bool.false_eq_true, ite_false]
    dsimp [A, Bs]
    ring
  have hstrue : Problem520.harperCoordinateFactor p s true = A + Bs := by
    rw [Problem520.harperCoordinateFactor,
      Problem520.harperEulerFactor_eq (fun _ => true) hp.pos]
    simp only [Problem520.ε, ite_true]
    dsimp [A, Bs]
    ring
  have hBtBs :
      Bt * Bs =
        4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ := by
    dsimp [Bt, Bs]
    field_simp [hsqrt]
    rw [hsqrtSq]
    ring
  rw [harperTwoHeightPrimeNormalizer_eq, htfalse, httrue, hsfalse, hstrue]
  rw [show ((A - Bt) * (A - Bs) + (A + Bt) * (A + Bs)) / 2 =
      A ^ (2 : Nat) + Bt * Bs by ring, hBtBs]

theorem harperTwoHeightPrimeNormalizer_pos
    {p : Nat} (hp : p.Prime) (t s : Real) :
    0 < harperTwoHeightPrimeNormalizer p t s := by
  rw [harperTwoHeightPrimeNormalizer_eq]
  exact div_pos
    (add_pos
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t false)
        (Problem520.harperCoordinateFactor_pos hp s false))
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t true)
        (Problem520.harperCoordinateFactor_pos hp s true)))
    (by norm_num)

/-- One-prime correlation after dividing out the two ordinary one-height
normalizers. -/
noncomputable def harperTwoHeightPrimeCorrelation
    (p : Nat) (t s : Real) : Real :=
  harperTwoHeightPrimeNormalizer p t s /
    (1 + (p : Real)⁻¹) ^ (2 : Nat)

theorem harperTwoHeightPrimeCorrelation_eq
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightPrimeCorrelation p t s =
      1 +
        (4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹) /
            (1 + (p : Real)⁻¹) ^ (2 : Nat) := by
  unfold harperTwoHeightPrimeCorrelation
  rw [harperTwoHeightPrimeNormalizer_eq_correlation hp]
  have hden : (1 + (p : Real)⁻¹) ^ (2 : Nat) ≠ 0 := by positivity
  field_simp [hden]

theorem harperTwoHeightPrimeCorrelation_pos
    {p : Nat} (hp : p.Prime) (t s : Real) :
    0 < harperTwoHeightPrimeCorrelation p t s := by
  unfold harperTwoHeightPrimeCorrelation
  exact div_pos (harperTwoHeightPrimeNormalizer_pos hp t s) (by positivity)

private theorem four_mul_div_one_add_sq_le_linear_add_twelve_sq
    {r c : Real} (hr : 0 <= r) (hc : -1 <= c) :
    4 * c * r / (1 + r) ^ (2 : Nat) <=
      4 * c * r + 12 * r ^ (2 : Nat) := by
  have hden : 0 < (1 + r) ^ (2 : Nat) := by positivity
  have hdelta : 0 <= (1 + r) ^ (2 : Nat) - 1 := by nlinarith
  have hcmul :
      -(1 + r) ^ (2 : Nat) + 1 <=
        c * ((1 + r) ^ (2 : Nat) - 1) := by
    have := mul_le_mul_of_nonneg_right hc hdelta
    nlinarith
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg r, mul_nonneg hr (sq_nonneg r)]

/-- The logarithm of one normalized correlation factor is its oscillatory
`1/p` term plus an absolutely summable `O(1/p^2)` error. -/
theorem log_harperTwoHeightPrimeCorrelation_le
    {p : Nat} (hp : p.Prime) (t s : Real) :
    Real.log (harperTwoHeightPrimeCorrelation p t s) <=
      4 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * (p : Real)⁻¹ +
        12 * (p : Real)⁻¹ ^ (2 : Nat) := by
  let ct := Real.cos (t * Real.log (p : Real))
  let cs := Real.cos (s * Real.log (p : Real))
  let r := (p : Real)⁻¹
  have hr : 0 <= r := by positivity
  have habs : |ct * cs| <= 1 := by
    calc
      |ct * cs| = |ct| * |cs| := abs_mul _ _
      _ <= 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
        (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hc : -1 <= ct * cs := (abs_le.mp habs).1
  have hlinear :
      harperTwoHeightPrimeCorrelation p t s - 1 <=
        4 * ct * cs * r + 12 * r ^ (2 : Nat) := by
    rw [harperTwoHeightPrimeCorrelation_eq hp]
    simp only [add_sub_cancel_left]
    simpa only [ct, cs, r, mul_assoc] using!
      (four_mul_div_one_add_sq_le_linear_add_twelve_sq hr hc)
  exact (Real.log_le_sub_one_of_pos
    (harperTwoHeightPrimeCorrelation_pos hp t s)).trans (by
      simpa only [ct, cs, r] using! hlinear)

/-- Absolutely summable finite remainder accompanying the cosine kernel. -/
noncomputable def harperPrimeSquareBudget (y : Nat) : Real :=
  ∑ p : Problem520.HarperPrimeIndex y,
    (p.1 : Real)⁻¹ ^ (2 : Nat)

/-- A coarse uniform bound is enough: the `1/p^2` error never contributes
to the singular two-height geometry. -/
theorem harperPrimeSquareBudget_le_one (y : Nat) :
    harperPrimeSquareBudget y <= 1 := by
  unfold harperPrimeSquareBudget
  have hsum :
      (∑ p : Problem520.HarperPrimeIndex y,
          (p.1 : Real)⁻¹ ^ (2 : Nat)) =
        ∑ p ∈ (y + 1).primesBelow,
          (p : Real)⁻¹ ^ (2 : Nat) := by
    exact Finset.sum_coe_sort ((y + 1).primesBelow)
      (fun p => (p : Real)⁻¹ ^ (2 : Nat))
  rw [hsum]
  calc
    (∑ p ∈ (y + 1).primesBelow,
        (p : Real)⁻¹ ^ (2 : Nat)) <=
      ∑ p ∈ Finset.Ioo 1 (y + 1),
        (p : Real)⁻¹ ^ (2 : Nat) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpInfo := Nat.mem_primesBelow.mp hp
            exact Finset.mem_Ioo.mpr
              ⟨(Nat.prime_of_mem_primesBelow hp).one_lt, hpInfo.1⟩
          · intro p _hp _hnot
            positivity
    _ <= 1 := by
      have h := sum_Ioo_inv_sq_le (α := Real) 1 (y + 1)
      norm_num at h
      simpa only [inv_pow] using! h

/-- Normalized two-height mass of one sign. -/
noncomputable def harperTwoHeightCoinWeight
    (p : Nat) (t s : Real) (b : Bool) : Real :=
  Problem520.harperCoordinateFactor p t b *
      Problem520.harperCoordinateFactor p s b /
    (2 * harperTwoHeightPrimeNormalizer p t s)

theorem harperTwoHeightCoinWeight_nonneg
    (p : Nat) (t s : Real) (b : Bool) :
    0 <= harperTwoHeightCoinWeight p t s b := by
  unfold harperTwoHeightCoinWeight
  exact div_nonneg
    (mul_nonneg
      (Problem520.harperCoordinateFactor_nonneg p t b)
      (Problem520.harperCoordinateFactor_nonneg p s b))
    (mul_nonneg (by norm_num) (by
      unfold harperTwoHeightPrimeNormalizer
      exact integral_nonneg_of_ae (ae_of_all _ fun z =>
        mul_nonneg
          (Problem520.harperCoordinateFactor_nonneg p t z)
          (Problem520.harperCoordinateFactor_nonneg p s z))))

noncomputable def harperTwoHeightCoinWeightNNReal
    (p : Nat) (t s : Real) (b : Bool) : NNReal :=
  ⟨harperTwoHeightCoinWeight p t s b,
    harperTwoHeightCoinWeight_nonneg p t s b⟩

theorem harperTwoHeightCoinWeight_false_add_true
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightCoinWeight p t s false +
      harperTwoHeightCoinWeight p t s true = 1 := by
  unfold harperTwoHeightCoinWeight
  rw [← add_div, harperTwoHeightPrimeNormalizer_eq]
  have hsum :
      0 < Problem520.harperCoordinateFactor p t false *
            Problem520.harperCoordinateFactor p s false +
          Problem520.harperCoordinateFactor p t true *
            Problem520.harperCoordinateFactor p s true :=
    add_pos
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t false)
        (Problem520.harperCoordinateFactor_pos hp s false))
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t true)
        (Problem520.harperCoordinateFactor_pos hp s true))
  field_simp [hsum.ne']

theorem harperTwoHeightCoinWeightNNReal_false_add_true
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightCoinWeightNNReal p t s false +
      harperTwoHeightCoinWeightNNReal p t s true = 1 := by
  ext
  exact harperTwoHeightCoinWeight_false_add_true hp t s

/-- Exact sign bias under the two-height product tilt. -/
noncomputable def harperTwoHeightTiltBias
    (p : Nat) (t s : Real) : Real :=
  harperTwoHeightCoinWeight p t s true -
    harperTwoHeightCoinWeight p t s false

theorem harperTwoHeightTiltBias_eq
    {p : Nat} (hp : p.Prime) (t s : Real) :
    harperTwoHeightTiltBias p t s =
      (1 + (p : Real)⁻¹) *
          (2 * Real.cos (t * Real.log (p : Real)) / Real.sqrt (p : Real) +
            2 * Real.cos (s * Real.log (p : Real)) / Real.sqrt (p : Real)) /
        harperTwoHeightPrimeNormalizer p t s := by
  unfold harperTwoHeightTiltBias harperTwoHeightCoinWeight
  rw [harperCoordinateFactor_true_eq_base_add hp,
    harperCoordinateFactor_true_eq_base_add hp,
    harperCoordinateFactor_false_eq_base_sub hp,
    harperCoordinateFactor_false_eq_base_sub hp]
  field_simp [(harperTwoHeightPrimeNormalizer_pos hp t s).ne']
  ring

/-- One-coordinate two-height tilted probability law. -/
noncomputable def harperTwoHeightCoin
    (p : Nat) (_hp : p.Prime) (t s : Real) : Measure Bool :=
  (harperTwoHeightCoinWeightNNReal p t s false : ENNReal) •
      Measure.dirac false +
    (harperTwoHeightCoinWeightNNReal p t s true : ENNReal) •
      Measure.dirac true

instance harperTwoHeightCoin_isProbabilityMeasure
    (p : Nat) (hp : p.Prime) (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightCoin p hp t s) where
  measure_univ := by
    simp [harperTwoHeightCoin]
    rw [← ENNReal.coe_add,
      harperTwoHeightCoinWeightNNReal_false_add_true hp]
    simp

@[simp] theorem harperTwoHeightCoin_apply_singleton
    (p : Nat) (hp : p.Prime) (t s : Real) (b : Bool) :
    harperTwoHeightCoin p hp t s {b} =
      (harperTwoHeightCoinWeightNNReal p t s b : ENNReal) := by
  cases b <;> simp [harperTwoHeightCoin]

@[simp] theorem harperTwoHeightCoin_real_singleton
    (p : Nat) (hp : p.Prime) (t s : Real) (b : Bool) :
    (harperTwoHeightCoin p hp t s).real {b} =
      harperTwoHeightCoinWeight p t s b := by
  rw [Measure.real, harperTwoHeightCoin_apply_singleton]
  rfl

/-- Expectation under one two-height tilted coin is its explicit biased
two-point average. -/
theorem integral_harperTwoHeightCoin
    (p : Nat) (hp : p.Prime) (t s : Real) (g : Bool -> Real) :
    (∫ b, g b ∂harperTwoHeightCoin p hp t s) =
      harperTwoHeightCoinWeight p t s false * g false +
        harperTwoHeightCoinWeight p t s true * g true := by
  rw [integral_fintype (Integrable.of_finite :
    Integrable g (harperTwoHeightCoin p hp t s))]
  simp only [harperTwoHeightCoin_real_singleton, smul_eq_mul]
  rw [Fintype.sum_bool]
  ring

/-! ## Localizing the exact cancellation to the ballot primes -/

/-- The two-height correlation contributed by a chosen set of prime
coordinates. -/
noncomputable def harperSubsetCorrelation
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Real :=
  ∏ p ∈ S, harperTwoHeightPrimeCorrelation p.1 t s

theorem harperSubsetCorrelation_pos
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    0 < harperSubsetCorrelation y S t s := by
  unfold harperSubsetCorrelation
  exact Finset.prod_pos fun p _hp =>
    harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s

/-! ## The remaining estimate after exact prime-range localization -/

end
end Problem1144
end Erdos
