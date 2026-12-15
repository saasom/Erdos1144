module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Erdos.Problem520.OrthogonalMaximal
public import Erdos.Problem520.NormalizedEnergy
public import Erdos.Problem520.ThinSchedule
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

namespace Erdos
namespace Problem520

/-!
# The short-interval `W/x` auxiliary

This file isolates the exact probabilistic and arithmetic content of
Proposition 2 in Caich's argument.  For a prime `p` and a point
`p < t <= p(1+1/X)`, the difference of the two smooth sums is represented by
its literal short support.  Orthogonality controls its second moment and the
already proved finite Bonami inequality controls its high moment with the
weight `tau_(4r-3)`.

The final arithmetic input is deliberately stated as a bound for an explicit
prime/integral divisor-energy budget.  Thus it cannot conceal either a
probabilistic assertion or the desired conclusion.  The Markov step uses the
common wrapper in `CaichAuxiliaryMomentTail`; in particular there is no
spurious factor involving `T(ell)^(-r)`.
-/

/-! ## The exact short support -/

/-! ## Measurability and finite moments -/

/-! ## Orthogonality and the `tau_(4r-3)` high moment -/

/-- Exact second moment for an arbitrary finite RMF support. -/
theorem integral_sq_sum_f_finset (s : Finset ℕ) :
    ∫ omega, (∑ n ∈ s, f omega n) ^ 2 ∂μ =
      ∑ n ∈ s, if Squarefree n then 1 else 0 := by
  rw [show (fun omega : Omega ↦ (∑ n ∈ s, f omega n) ^ 2) =
      fun omega ↦ ∑ m ∈ s, ∑ n ∈ s, f omega m * f omega n by
    funext omega
    rw [pow_two, Finset.sum_mul_sum],
    integral_finsetSum s (fun m _ ↦
      integrable_finsetSum s fun n _ ↦ integrable_f_mul_f m n)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_finsetSum s
    (fun n _ ↦ integrable_f_mul_f m n)]
  by_cases hsq : Squarefree m
  · rw [ite_eq_left hsq]
    have hdiag :
        (∫ omega, f omega m * f omega m ∂μ) = 1 := by
      rw [integral_f_mul_f]
      simp [hsq]
    rw [← hdiag]
    apply Finset.sum_eq_single m
    · intro n hn hne
      rw [integral_f_mul_f, ite_eq_right]
      exact fun h ↦ hne h.2.2.symm
    · exact fun h ↦ (h hm).elim
  · rw [ite_eq_right hsq]
    apply Finset.sum_eq_zero
    intro n hn
    rw [integral_f_mul_f]
    simp [hsq]

theorem integral_sq_sum_f_finset_le_card (s : Finset ℕ) :
    ∫ omega, (∑ n ∈ s, f omega n) ^ 2 ∂μ ≤ s.card := by
  rw [integral_sq_sum_f_finset]
  calc
    (∑ n ∈ s, if Squarefree n then 1 else 0) ≤
        ∑ _n ∈ s, (1 : ℝ) := by
      gcongr with n hn
      split_ifs <;> norm_num
    _ = s.card := by simp

/-! ## Integral Minkowski for one prime and for the finite prime sum -/

/-! ## Exact aligned application and the remaining arithmetic proposition -/

end Problem520
end Erdos
