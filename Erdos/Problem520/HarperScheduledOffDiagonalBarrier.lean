module

public import Erdos.Problem520.HarperScheduledOffDiagonalCDF
public import Erdos.Problem520.HarperScheduledGaussianSlicing

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520

noncomputable section

/-!
# Off-diagonal reverse-log barrier probability

The generic varying-Gaussian walk theorem only needs a positive lower
variance bound and the coarse upper bound `sqrt variance ≤ 1`.  Thus the
off-diagonal window `[1/4,1/2]` gives the same numerical constant `64` as
the diagonal specialization.  Composing this with the fixed-`exp 2`
finite-slicing theorem yields the reverse-log barrier endpoint required by
the restricted first-moment argument.
-/

/-- Finite-vector form of the generic varying-Gaussian walk estimate. -/
theorem gaussianVarianceWalk_probability_le_fin_of_lower_of_sqrt_le
    (lo : ℝ≥0) (hlo : lo ≠ 0) (n : ℕ) (hn : 0 < n)
    (variance : Fin n → ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, lo ≤ variance i)
    (hupper : ∀ i, Real.sqrt (variance i : ℝ) ≤ 1) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkSurvivalSet n x) ≤
      (32 / Real.sqrt (lo : ℝ)) * (x + 2) /
        Real.sqrt (n : ℝ) := by
  let vs : List ℝ≥0 := List.ofFn variance
  have hne : vs ≠ [] := by
    intro hnil
    have : vs.length = 0 := by simp [hnil]
    simp only [vs, List.length_ofFn] at this
    omega
  have hlower' : ∀ v ∈ vs, lo ≤ v := by
    exact (List.forall_mem_ofFn_iff).2 hlower
  have hupper' : ∀ v ∈ vs, Real.sqrt (v : ℝ) ≤ 1 := by
    exact (List.forall_mem_ofFn_iff).2 hupper
  have h := gaussianVarianceWalkSurvivalProbability_le
    lo hlo vs hne hx hlower' hupper'
  rw [gaussianVarianceWalkSurvivalProbability_eq_measureReal vs hx] at h
  have hvlen : vs.length = n := by simp [vs]
  let e : Fin vs.length ≃ Fin n := finCongr hvlen
  let E : (Fin vs.length → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hcoord (i : Fin vs.length) : vs.get i = variance (e i) := by
    dsimp only [vs, e]
    rw [List.get_ofFn]
    congr 1
  have hsource : gaussianVarianceWalkMeasure vs =
      Measure.pi (fun i : Fin vs.length ↦
        gaussianReal 0 (variance (e i))) := by
    unfold gaussianVarianceWalkMeasure
    congr 1
    funext i
    rw [hcoord]
  have hmp := measurePreserving_piCongrLeft
    (μ := fun i : Fin n ↦ gaussianReal 0 (variance i)) e
  have hE (omega : Fin vs.length → ℝ) :
      E omega = fun j ↦ omega (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e)
      omega (e i) = omega i
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n ↦ ℝ) e omega i
  have hpre : E ⁻¹' gaussianWalkSurvivalSet n x =
      gaussianWalkSurvivalSet vs.length x := by
    ext omega
    simp only [Set.mem_preimage, gaussianWalkSurvivalSet, mem_ofPred_eq]
    rw [hE]
    exact gaussianWalkSurvives_reindex_finCongr hvlen x omega
  have htransport :
      (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
          (gaussianWalkSurvivalSet n x) =
        (gaussianVarianceWalkMeasure vs).real
          (gaussianWalkSurvivalSet vs.length x) := by
    rw [← hmp.map_eq]
    rw [map_measureReal_apply E.measurable
      (measurableSet_gaussianWalkSurvivalSet n hx)]
    rw [hpre, hsource]
  rw [htransport]
  simpa only [vs, List.length_ofFn] using! h

/-- Varying centered Gaussians with variances in `[1/4,1/2]` satisfy the
same `64 (x+2) / sqrt n` ballot estimate used on the diagonal. -/
theorem gaussianVarianceWalk_quarter_half_probability_le_fin
    (n : ℕ) (hn : 0 < n) (variance : Fin n → ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, (1 / 4 : ℝ≥0) ≤ variance i)
    (hupper : ∀ i, variance i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkSurvivalSet n x) ≤
      64 * (x + 2) / Real.sqrt (n : ℝ) := by
  have hsqrtUpper : ∀ i, Real.sqrt (variance i : ℝ) ≤ 1 := by
    intro i
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hv : (variance i : ℝ) ≤ (1 / 2 : ℝ) := by
        exact_mod_cast hupper i
      have : (variance i : ℝ) ≤ 1 := hv.trans (by norm_num)
      simpa using! this
  have hmain := gaussianVarianceWalk_probability_le_fin_of_lower_of_sqrt_le
    (1 / 4 : ℝ≥0) (by norm_num) n hn variance hx hlower hsqrtUpper
  have hsqrtlo : (1 / 2 : ℝ) ≤
      Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) := by
    rw [show (((1 / 4 : ℝ≥0) : ℝ)) = (1 / 4 : ℝ) by
      norm_num [NNReal.coe_div]]
    have hs0 := Real.sqrt_nonneg (1 / 4 : ℝ)
    have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hsqrtpos : 0 < Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) := by
    apply Real.sqrt_pos.2
    norm_num [NNReal.coe_div]
  have hconst :
      32 / Real.sqrt (((1 / 4 : ℝ≥0) : ℝ)) ≤ 64 := by
    apply (div_le_iff₀ hsqrtpos).2
    nlinarith
  have ha : 0 ≤ x + 2 := by linarith
  have hden : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst ha) hden.le)

/-- The variance vector of consecutive scheduled blocks evaluated at a
possibly different nearby height in every coordinate. -/
noncomputable def harperScheduledOffDiagonalGaussianVariance
    (y start n : ℕ) (t : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ≥0 :=
  harperLinearBlockVarianceNNReal y
    (harperScheduledPrimeBlock y (start + (i : ℕ))) t (u i)


end
end Problem520
end Erdos
