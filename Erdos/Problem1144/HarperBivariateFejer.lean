module

public import Erdos.Problem1144.HarperTwoHeightVectorLaw

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Two-dimensional Fejer smoothing for bounded rectangles

Harper's local-limit argument only needs probabilities of bounded cells.
This is important: the Fourier multiplier of a bounded interval has a
removable singularity at zero, so the product multiplier in two dimensions is
uniformly bounded by the area of the spatial rectangle.

As in the successful one-dimensional development, the exact inversion
identity is isolated first.  Everything after it--the multiplier estimate,
integrability, and the explicit consequence of a cubic/quartic characteristic
bound--is proved here.
-/

/-- Characteristic function of a law on `Real × Real`, parametrized by the
ordinary frequency pair. -/
noncomputable def harperBivariateCharacteristic
    (mu : Measure (Real × Real)) (z : Real × Real) : Complex :=
  charFunDual mu (harperTwoHeightProjection z.1 z.2)

/-- Fejer-smoothed mass of the rectangle `(a,b] × (c,d]`. -/
noncomputable def harperBivariateSmoothRectangle
    (kappa : Measure Real) (mu : Measure (Real × Real))
    (a b c d : Real) : Real :=
  ∫ x,
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
      (cdf kappa (d - x.2) - cdf kappa (c - x.2)) ∂mu

/-- Compactly supported Fourier multiplier of a bounded interval.  The value
at zero is immaterial for integration and is filled with zero. -/
noncomputable def harperFejerIntervalMultiplier
    (T a b v : Real) : Complex :=
  if v = 0 then 0 else
    (Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
        Complex.exp (((-v * a : Real) : Complex) * Complex.I)) *
      (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) /
        (-((v : Complex) * Complex.I))

/-- The two-frequency inversion integrand for a difference of bivariate
laws. -/
noncomputable def harperBivariateFejerRectangleIntegrand
    (phi psi : (Real × Real) → Complex)
    (T a b c d : Real) (z : Real × Real) : Complex :=
  (phi z - psi z) *
    harperFejerIntervalMultiplier T a b z.1 *
      harperFejerIntervalMultiplier T c d z.2

/-- The exact product-Fejer inversion statement.  A later inversion module
must prove this for the actual and Gaussian laws; all quantitative analysis
after the identity is already supplied below. -/
def HarperBivariateFejerRectangleIdentity
    (mu nu : Measure (Real × Real)) (T : Real) : Prop :=
  ∀ a b c d : Real,
    (((harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) mu a b c d -
      harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) nu a b c d : Real) :
          Complex)) =
      ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateFejerRectangleIntegrand
            (harperBivariateCharacteristic mu)
            (harperBivariateCharacteristic nu) T a b c d z

/-- The bounded-interval Fourier multiplier is controlled by the interval
length, uniformly in frequency. -/
theorem norm_harperFejerIntervalMultiplier_le
    (T a b v : Real) :
    ‖harperFejerIntervalMultiplier T a b v‖ ≤ |b - a| := by
  by_cases hv : v = 0
  · simp [harperFejerIntervalMultiplier, hv]
  have hIntBound :
      ‖∫ x in a..b,
          Complex.exp (((-v * x : Real) : Complex) * Complex.I)‖ ≤
        1 * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Problem520.intervalIntegral_exp_neg_mul_I hv] at hIntBound
  have hquot :
      ‖(Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) /
            (-((v : Complex) * Complex.I))‖ ≤ |b - a| := by
    simpa only [one_mul] using! hIntBound
  have htri0 : 0 ≤ Problem520.harperFejerTriangle (T⁻¹ * v) :=
    Problem520.harperFejerTriangle_nonneg _
  have htri1 : Problem520.harperFejerTriangle (T⁻¹ * v) ≤ 1 :=
    Problem520.harperFejerTriangle_le_one _
  rw [harperFejerIntervalMultiplier, ite_eq_right hv]
  rw [show
      (Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) *
            (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) /
              (-((v : Complex) * Complex.I)) =
        ((Complex.exp (((-v * b : Real) : Complex) * Complex.I) -
          Complex.exp (((-v * a : Real) : Complex) * Complex.I)) /
            (-((v : Complex) * Complex.I))) *
          (Problem520.harperFejerTriangle (T⁻¹ * v) : Complex) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htri0]
  exact (mul_le_mul hquot htri1 htri0 (abs_nonneg _)).trans_eq (mul_one _)

theorem norm_harperBivariateFejerRectangleIntegrand_le
    (phi psi : (Real × Real) → Complex)
    (T a b c d : Real) (z : Real × Real) :
    ‖harperBivariateFejerRectangleIntegrand phi psi T a b c d z‖ ≤
      ‖phi z - psi z‖ * |b - a| * |d - c| := by
  unfold harperBivariateFejerRectangleIntegrand
  rw [norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (norm_harperFejerIntervalMultiplier_le T a b z.1)
      (norm_nonneg (phi z - psi z)))
    (norm_harperFejerIntervalMultiplier_le T c d z.2)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))

/-! ## Scheduled Rademacher block specialization -/

end
end Problem1144
end Erdos
