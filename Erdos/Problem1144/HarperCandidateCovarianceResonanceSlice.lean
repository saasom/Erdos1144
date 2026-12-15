module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Tactic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144

/-- One affine resonance cell, retaining its actual integer label. -/
def candidateAffineResonanceSlice (a b : ℝ) (m : ℤ) (ε : ℝ) : Set ℝ :=
  {x | |a * x + b - (m : ℝ)| ≤ ε}

theorem candidate_measurableSet_affineResonanceSlice (a b : ℝ) (m : ℤ) (ε : ℝ) :
    MeasurableSet (candidateAffineResonanceSlice a b m ε) :=
  measurableSet_le (((measurable_const.mul measurable_id).add measurable_const).sub
    measurable_const).abs measurable_const

/-- Exact Lebesgue length of a nondegenerate affine resonance slice. -/
theorem candidate_volume_affineResonanceSlice {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (m : ℤ) {ε : ℝ} (_hε : 0 ≤ ε) :
    volume (candidateAffineResonanceSlice a b m ε) = ENNReal.ofReal (2 * ε / |a|) := by
  have heq : candidateAffineResonanceSlice a b m ε =
      (fun x : ℝ => a * x) ⁻¹' Icc ((m : ℝ) - b - ε) ((m : ℝ) - b + ε) := by
    ext x
    simp only [candidateAffineResonanceSlice, mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [heq, Real.volume_preimage_mul_left ha, Real.volume_Icc,
    show (m : ℝ) - b + ε - ((m : ℝ) - b - ε) = 2 * ε by ring,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv]
  ring

/-- A uniform nonnegative gap-weight bound pays exactly the affine slice
length; no upper endpoint factor is lost. -/
theorem candidate_integral_boundedGap_resonanceSlice_le {a l u ε K : ℝ}
    (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : ℝ) (m : ℤ) (w : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ x ∈ Icc l u, 0 ≤ w x) (hb : ∀ x ∈ Icc l u, w x ≤ K) :
    (∫ x in Icc l u, (candidateAffineResonanceSlice a b m ε).indicator w x) ≤
      (2 * ε / |a|) * K := by
  let S := candidateAffineResonanceSlice a b m ε
  have hS : MeasurableSet S := candidate_measurableSet_affineResonanceSlice a b m ε
  have hi : IntegrableOn w (Icc l u) := by
    apply Integrable.of_bound hw.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
    exact hb x hx
  have hpoint : ∀ x ∈ Icc l u, S.indicator w x ≤ S.indicator (fun _ => K) x := by
    intro x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
      exact hb x hx
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS]
  have h := setIntegral_mono_on (hi.indicator hS)
    ((integrableOn_const (s := Icc l u) (C := K)
      (by rw [Real.volume_Icc]; finiteness)).indicator hS) measurableSet_Icc hpoint
  apply h.trans
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, measureReal_restrict_apply hS]
  have hvol := candidate_volume_affineResonanceSlice ha b m hε
  have hfinite : volume S ≠ ⊤ := by rw [show S = _ from rfl, hvol]; finiteness
  have hmono := measureReal_mono (s₁ := S ∩ Icc l u) (s₂ := S) inter_subset_left hfinite
  calc
    _ ≤ volume.real S * K := mul_le_mul_of_nonneg_right hmono hK
    _ = _ := by rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]

end Erdos.Problem1144
