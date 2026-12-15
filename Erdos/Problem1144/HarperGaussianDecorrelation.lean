module

public import Erdos.Problem1144.HarperTwoHeightCovariance
public import Erdos.Problem1144.HarperBivariateFejerUnsmoothing

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Decorrelation of the covariance-matched Gaussian block

The exact comparison Gaussian has small off-diagonal covariance after the
height-coherence block.  This module introduces the product of its exact
marginals and compares their characteristic functions.  This keeps the
Gaussian ballot endpoint variance-matched while isolating correlation in a
single scalar term.
-/



/-- Quadratic characteristic error gives a `T^4` product-Fejer rectangle
error. -/
theorem abs_harperBivariateSmoothRectangle_sub_le_of_identity_quadratic
    (mu nu : Measure (Real × Real))
    (T A a b c d : Real)
    (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hidentity : HarperBivariateFejerRectangleIdentity mu nu T)
    (hchar : ∀ z ∈ Icc (-T) T ×ˢ Icc (-T) T,
      ‖harperBivariateCharacteristic mu z -
          harperBivariateCharacteristic nu z‖ ≤
        A * (|z.1| + |z.2|) ^ (2 : Nat)) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) mu a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (16 * A * T ^ (4 : Nat)) := by
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  let phi := harperBivariateCharacteristic mu
  let psi := harperBivariateCharacteristic nu
  let f := harperBivariateFejerRectangleIntegrand phi psi T a b c d
  let lambda : Measure (Real × Real) := volume
  let M : Real := |b - a| * |d - c| * (A * (2 * T) ^ (2 : Nat))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hfBound : ∀ z ∈ box, ‖f z‖ ≤ M := by
    intro z hz
    have hz1 : |z.1| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.2.1], hz.2.2⟩
    have hradius : |z.1| + |z.2| ≤ 2 * T := by linarith
    calc
      ‖f z‖ ≤ ‖phi z - psi z‖ * |b - a| * |d - c| :=
        norm_harperBivariateFejerRectangleIntegrand_le
          phi psi T a b c d z
      _ ≤ (A * (|z.1| + |z.2|) ^ (2 : Nat)) *
          |b - a| * |d - c| := by
        gcongr
        exact hchar z hz
      _ ≤ (A * (2 * T) ^ (2 : Nat)) *
          |b - a| * |d - c| := by gcongr
      _ = M := by dsimp only [M]; ring
  have hboxFinite : lambda box < ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hnorm : ‖∫ z in box, f z ∂lambda‖ ≤ M * lambda.real box := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hboxFinite
    filter_upwards with z
    intro hz
    exact hfBound z hz
  have hboxVolume : lambda.real box = (2 * T) ^ (2 : Nat) := by
    dsimp only [lambda, box]
    rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul]
    simp only [sub_neg_eq_add,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ T + T)]
    ring
  have hid := hidentity a b c d
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  change
    (2 * Real.pi)⁻¹ ^ (2 : Nat) * ‖∫ z in box, f z ∂lambda‖ ≤ _
  calc
    _ ≤ (2 * Real.pi)⁻¹ ^ (2 : Nat) * (M * lambda.real box) := by
      gcongr
    _ = (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (16 * A * T ^ (4 : Nat)) := by
      rw [hboxVolume]
      dsimp only [M]
      ring

end

end Problem1144
end Erdos
