module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperCandidateCovarianceResonanceSlice

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144

/-- The offset may depend measurably on every coordinate other than the
selected gap. The integer resonance label is unchanged by slicing. -/
def candidateAffineResonanceGraph {Ω : Type*} (a : ℝ) (b : Ω → ℝ)
    (m : ℤ) (ε : ℝ) : Set (ℝ × Ω) :=
  {z | |a * z.1 + b z.2 - (m : ℝ)| ≤ ε}

theorem candidate_measurableSet_affineResonanceGraph {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) {b : Ω → ℝ} (hb : Measurable b) (m : ℤ) (ε : ℝ) :
    MeasurableSet (candidateAffineResonanceGraph a b m ε) :=
  measurableSet_le (((measurable_const.mul measurable_fst).add
    (hb.comp measurable_snd)).sub measurable_const).abs measurable_const

/-- Fubini's actual weighted resonance slice. All other nonnegative
integrable coordinates are retained through their integral, even when they
shift the resonance cell in an arbitrary measurable way. -/
theorem candidate_integral_product_resonanceSlice_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {a l u ε K : ℝ} (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : Ω → ℝ) (hb : Measurable b) (m : ℤ)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwn : ∀ x ∈ Icc l u, 0 ≤ w x) (hwb : ∀ x ∈ Icc l u, w x ≤ K)
    (v : Ω → ℝ) (hvi : Integrable v ν) (hvn : ∀ᵐ z ∂ν, 0 ≤ v z) :
    (∫ z, (candidateAffineResonanceGraph a b m ε).indicator
      (fun z => w z.1 * v z.2) z ∂((volume.restrict (Icc l u)).prod ν)) ≤
      ((2 * ε / |a|) * K) * ∫ z, v z ∂ν := by
  let G := candidateAffineResonanceGraph a b m ε
  have hG : MeasurableSet G := candidate_measurableSet_affineResonanceGraph a hb m ε
  have hwi : IntegrableOn w (Icc l u) := by
    apply Integrable.of_bound hw.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hwn x hx)]
    exact hwb x hx
  have hi := (hwi.mul_prod hvi).indicator hG
  rw [integral_prod_symm _ hi]
  have hpoint (z : Ω) (hz : 0 ≤ v z) :
      (∫ x in Icc l u, G.indicator (fun z => w z.1 * v z.2) (x, z)) ≤
        ((2 * ε / |a|) * K) * v z := by
    have heq : (fun x => G.indicator (fun z => w z.1 * v z.2) (x, z)) =
        fun x => (candidateAffineResonanceSlice a (b z) m ε).indicator w x * v z := by
      funext x
      by_cases hx : x ∈ candidateAffineResonanceSlice a (b z) m ε
      · have hxG : (x, z) ∈ G := hx
        rw [Set.indicator_of_mem hxG, Set.indicator_of_mem hx]
      · have hxG : (x, z) ∉ G := hx
        rw [Set.indicator_of_notMem hxG, Set.indicator_of_notMem hx, zero_mul]
    rw [heq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (candidate_integral_boundedGap_resonanceSlice_le ha hε hK (b z) m w hw hwn hwb) hz
  have h := integral_mono_ae hi.integral_prod_right (hvi.const_mul ((2 * ε / |a|) * K))
    (hvn.mono fun z hz => hpoint z hz)
  rwa [integral_const_mul] at h

end Erdos.Problem1144
