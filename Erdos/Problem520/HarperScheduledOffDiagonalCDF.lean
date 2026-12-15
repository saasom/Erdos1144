module

public import Erdos.Problem520.HarperScheduledOffDiagonal
public import Erdos.Problem520.HarperScheduledRelativeProduct

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos
namespace Problem520

/-!
# Off-diagonal scheduled Gaussian replacement

The evaluation height may vary from block to block, provided that its
displacement from the tilt height is at most the reciprocal local logarithmic
scale.  The off-diagonal moment bounds keep every variance in `[1/4,1/2]`.
This is enough for the same strong-frequency CDF error, the same summable
relative cell losses, and hence the same fixed `exp 2` finite-slicing loss as
on the diagonal.
-/

theorem inv_sqrt_le_two_of_one_quarter_lt {v : ℝ}
    (hv : (1 / 4 : ℝ) < v) :
    (Real.sqrt v)⁻¹ ≤ 2 := by
  have hquarter : (1 / 2 : ℝ) ^ 2 ≤ v := by nlinarith
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt v :=
    (Real.le_sqrt' (by norm_num)).2 hquarter
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsqrt
  norm_num at hinv ⊢
  exact hinv

/-- The Gaussian density lower bound used for relative cells remains valid
throughout the wider off-diagonal variance window `[1/4,1/2]`. -/
theorem gaussianPDFReal_zero_ge_of_variance_quarter_half
    {v : ℝ≥0} (hvLower : (1 / 4 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 1 / 2)
    {a delta x : ℝ} (hdelta1 : delta ≤ 1)
    (hx : x ∈ Ioc a (a + delta)) :
    (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      gaussianPDFReal 0 v x := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  have hvpos : 0 < (v : ℝ) := by linarith
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    apply Real.sqrt_pos.2
    positivity
  have hinside : 2 * Real.pi * (v : ℝ) ≤ 4 := by
    calc
      2 * Real.pi * (v : ℝ) ≤ 2 * Real.pi * (1 / 2 : ℝ) := by gcongr
      _ ≤ 4 := by nlinarith [Real.pi_lt_four]
  have hdensqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    nlinarith [hinside]
  have hcoef : (1 / 2 : ℝ) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    simpa only [one_div] using!
      one_div_le_one_div_of_le hdenpos hdensqrt
  have hxsub0 : 0 ≤ x - a := by linarith [hx.1]
  have hxsub : x - a ≤ delta := by linarith [hx.2]
  have hxabs : |x| ≤ |a| + 1 := by
    calc
      |x| = |a + (x - a)| := by ring_nf
      _ ≤ |a| + |x - a| := abs_add_le _ _
      _ = |a| + (x - a) := by rw [abs_of_nonneg hxsub0]
      _ ≤ |a| + delta := by linarith
      _ ≤ |a| + 1 := by linarith
  have hxsq : x ^ 2 ≤ (|a| + 1) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
  have hbase : 0 ≤ (|a| + 1) ^ 2 := sq_nonneg _
  have hdenLower : (1 / 2 : ℝ) ≤ 2 * (v : ℝ) := by linarith
  have hquot : x ^ 2 / (2 * (v : ℝ)) ≤ 2 * (|a| + 1) ^ 2 := by
    calc
      x ^ 2 / (2 * (v : ℝ)) ≤
          (|a| + 1) ^ 2 / (2 * (v : ℝ)) := by gcongr
      _ ≤ (|a| + 1) ^ 2 / (1 / 2 : ℝ) := by
        exact div_le_div_of_nonneg_left hbase (by norm_num) hdenLower
      _ = 2 * (|a| + 1) ^ 2 := by ring
  have hexp : Real.exp (-2 * (|a| + 1) ^ 2) ≤
      Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      -2 * (|a| + 1) ^ 2 = -(2 * (|a| + 1) ^ 2) := by ring
      _ ≤ -(x ^ 2 / (2 * (v : ℝ))) := neg_le_neg hquot
      _ = -x ^ 2 / (2 * (v : ℝ)) := by ring
  unfold gaussianPDFReal
  simp only [sub_zero]
  exact mul_le_mul hcoef hexp (by positivity) (by positivity)

/-- Every short interval has the same elementary Gaussian mass lower bound,
uniformly for variances in the off-diagonal window `[1/4,1/2]`. -/
theorem gaussianReal_real_Ioc_ge_of_variance_quarter_half
    {v : ℝ≥0} (hvLower : (1 / 4 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 1 / 2)
    {a delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      (gaussianReal 0 v).real (Ioc a (a + delta)) := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv]
  rw [ENNReal.toReal_ofReal]
  · calc
      (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) =
          ∫ _x in Ioc a (a + delta),
            (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ a + delta - a)]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ x in Ioc a (a + delta), gaussianPDFReal 0 v x := by
        apply setIntegral_mono_on
        · exact MeasureTheory.integrableOn_const
            (μ := volume) (s := Ioc a (a + delta))
            (C := (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2))
            (hs := by rw [Real.volume_Ioc]; simp)
        · exact (integrable_gaussianPDFReal 0 v).integrableOn
        · exact measurableSet_Ioc
        · intro x hx
          exact gaussianPDFReal_zero_ge_of_variance_quarter_half
            hvLower hvUpper hdelta1 hx
  · exact integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 v x

end Problem520
end Erdos
