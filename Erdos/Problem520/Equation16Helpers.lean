module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem520.ConditionalFiber
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Erdos.Problem520.RealSmooth
public import Erdos.Problem520.ThinEuler

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Routine analytic helpers for equation (16)

This file keeps the finite-coordinate measurability and elementary
integrability facts separate from the probability/analytic assembly in
`Equation16`.  In particular, the smooth block energy only sees the prime
coordinates at most its right endpoint, hence it is automatically integrable
on the infinite product probability space.
-/

/-! ## Elementary inverse-square kernel integrability -/

private theorem smoothSum_zero_cutoff (omega : Omega) (y : ℕ) :
    Ψ omega 0 y = 0 := by
  have hempty : Nat.smoothNumbersUpTo 0 (y + 1) = ∅ := by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo, Finset.notMem_empty, iff_false]
    rintro ⟨hn, hsmooth⟩
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (Nat.ne_zero_of_mem_smoothNumbers hsmooth) rfl
  unfold Ψ
  rw [hempty]
  simp

/-- A smooth Rademacher sum is uniformly bounded by the number of subsets of
the available prime coordinates.  The bound is deliberately crude but is
uniform in the real cutoff. -/
theorem abs_ΨReal_le_powerset_card (old : Omega) (z : ℝ) (a : ℕ) :
    |ΨReal old z a| ≤ (((a + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
  have hcard : (squarefreeSmoothSets ⌊z⌋₊ a).card ≤
      ((a + 1).primesBelow.powerset).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc
    |ΨReal old z a| = ‖Ψ old ⌊z⌋₊ a‖ := by
      rw [ΨReal, Real.norm_eq_abs]
    _ ≤ (squarefreeSmoothSets ⌊z⌋₊ a).card :=
      norm_Ψ_le_card old ⌊z⌋₊ a
    _ ≤ (((a + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
      exact_mod_cast hcard

/-- The base inverse-square smooth energy is integrable outright.  Near zero
the real-cutoff sum vanishes; from `1` to infinity the preceding finite bound
reduces the kernel to a constant multiple of `z⁻²`. -/
theorem integrableOn_ΨReal_sq_div_sq (old : Omega) (a : ℕ) :
    IntegrableOn (fun z : ℝ ↦ |ΨReal old z a| ^ 2 / z ^ 2)
      (Ioi (0 : ℝ)) := by
  let F : ℝ → ℝ := fun z ↦ |ΨReal old z a| ^ 2 / z ^ 2
  let C : ℝ := (((a + 1).primesBelow.powerset.card : ℕ) : ℝ)
  have hnear : IntegrableOn F (Ioc (0 : ℝ) 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo' (μ := volume) (by simp)]
    have hzero : EqOn F 0 (Ioo (0 : ℝ) 1) := by
      intro z hz
      have hfloor : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz.2
      change F z = 0
      simp [F, ΨReal, hfloor, smoothSum_zero_cutoff]
    exact (integrableOn_zero (μ := volume) (s := Ioo (0 : ℝ) 1)).congr_fun
      hzero.symm measurableSet_Ioo
  have hfarMajor : IntegrableOn
      (fun z : ℝ ↦ C ^ 2 * z ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hFmeas : AEStronglyMeasurable F
      (volume.restrict (Ioi (1 : ℝ))) := by
    apply Measurable.aestronglyMeasurable
    exact (((measurable_ΨReal_cutoff old a).abs.pow_const 2).div
      (measurable_id.pow_const 2)).stronglyMeasurable.measurable
  have hfar : IntegrableOn F (Ioi (1 : ℝ)) := by
    refine Integrable.mono' hfarMajor hFmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hzmem
    have hPsi : |ΨReal old z a| ≤ C := by
      simpa only [C] using! abs_ΨReal_le_powerset_card old z a
    have hC : 0 ≤ C := by positivity
    have hz : 0 < z := zero_lt_one.trans hzmem
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      F z ≤ C ^ 2 / z ^ 2 := by
        unfold F
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hPsi 2) (sq_nonneg z)
      _ = C ^ 2 * z ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hz.le, Real.rpow_two]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hnear.union hfar

/-! ## Fully assembled concrete block estimate -/

end Problem520
end Erdos
