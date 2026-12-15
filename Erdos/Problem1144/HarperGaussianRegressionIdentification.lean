module

public import Erdos.Problem1144.HarperCorrelatedGaussianBallot
public import Erdos.Problem1144.HarperGaussianDecorrelation

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Exact regression form of the covariance-matched Gaussian

For one scheduled block write its covariance matrix as

`[[a, q], [q, b]]`.

When `a > 0`, the corresponding Gaussian pair is exactly

`(X, (q / a) X + W)`,

where `X` and `W` are independent centered Gaussians of variances `a` and
`b - q^2 / a`.  This file proves that identity at the level of measures.
It is the bridge from the arithmetic covariance estimates to the
summably-correlated Gaussian ballot theorem.
-/

/-- The one-block triangular regression map. -/
noncomputable def harperGaussianRegressionBlockMap (lambda : Real) :
    (Real × Real) →L[Real] (Real × Real) :=
  (ContinuousLinearMap.fst Real Real Real).prod
    (lambda • ContinuousLinearMap.fst Real Real Real +
      ContinuousLinearMap.snd Real Real Real)

@[simp] theorem harperGaussianRegressionBlockMap_apply
    (lambda : Real) (z : Real × Real) :
    harperGaussianRegressionBlockMap lambda z =
      (z.1, lambda * z.1 + z.2) := by
  simp [harperGaussianRegressionBlockMap]

/-- A generic centered Gaussian regression block. -/
noncomputable def harperGaussianRegressionBlockLaw
    (variance residualVariance : NNReal) (lambda : Real) :
    Measure (Real × Real) :=
  Measure.map (harperGaussianRegressionBlockMap lambda)
    ((gaussianReal 0 variance).prod (gaussianReal 0 residualVariance))

instance harperGaussianRegressionBlockLaw_isProbabilityMeasure
    (variance residualVariance : NNReal) (lambda : Real) :
    IsProbabilityMeasure
      (harperGaussianRegressionBlockLaw variance residualVariance lambda) := by
  unfold harperGaussianRegressionBlockLaw
  infer_instance

/-! ## Pairing and unpairing finite paths -/

/-- Zip two scalar paths into a path of pairs, as a continuous linear map. -/
noncomputable def harperPairPathZipCLM (n : Nat) :
    ((Fin n → Real) × (Fin n → Real)) →L[Real] (Fin n → Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst Real (Fin n → Real) (Fin n → Real))).prod
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd Real (Fin n → Real) (Fin n → Real)))

/-- Unzip a path of pairs into its two scalar paths. -/
noncomputable def harperPairPathUnzipCLM (n : Nat) :
    (Fin n → Real × Real) →L[Real]
      ((Fin n → Real) × (Fin n → Real)) :=
  (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.fst Real Real Real).comp
        (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.snd Real Real Real).comp
        (ContinuousLinearMap.proj i))

/-- Zipping two independent finite Gaussian product paths is the finite
product of the corresponding independent Gaussian pairs. -/
theorem map_harperPairPathZipCLM_gaussianSource_eq_pi_prod
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    Measure.map (harperPairPathZipCLM n)
        ((Measure.pi (fun i ↦ gaussianReal 0 (variance i))).prod
          (Measure.pi (fun i ↦ gaussianReal 0 (residualVariance i)))) =
      Measure.pi (fun i ↦
        (gaussianReal 0 (variance i)).prod
          (gaussianReal 0 (residualVariance i))) := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_pi, charFunDual_pi,
    charFunDual_pi]
  simp_rw [charFunDual_prod]
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp [harperPairPathZipCLM]
    congr 1
    funext j
    by_cases hij : i = j
    · subst j
      simp [Pi.single, Function.update]
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [Pi.single, Function.update, hji]
  · apply Finset.prod_congr rfl
    intro i hi
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp [harperPairPathZipCLM]
    congr 1
    funext j
    by_cases hij : i = j
    · subst j
      simp [Pi.single, Function.update]
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [Pi.single, Function.update, hji]

/-- Coordinatewise triangular regression on a path of independent pairs. -/
noncomputable def harperGaussianRegressionPairPathCLM
    {n : Nat} (lambda : Fin n → Real) :
    (Fin n → Real × Real) →L[Real] (Fin n → Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    (harperGaussianRegressionBlockMap (lambda i)).comp
      (ContinuousLinearMap.proj i)

@[simp] theorem harperGaussianRegressionPairPathCLM_apply
    {n : Nat} (lambda : Fin n → Real) (z : Fin n → Real × Real) :
    harperGaussianRegressionPairPathCLM lambda z =
      fun i ↦ ((z i).1, lambda i * (z i).1 + (z i).2) := by
  rfl

/-- The path-level regression law, after zipping its two coordinates, is the
finite product of the one-block regression laws. -/
theorem map_harperPairPathZipCLM_regressedGaussian_eq_pi
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    Measure.map (harperPairPathZipCLM n)
        (harperRegressedGaussianTwoWalkMeasure
          variance residualVariance lambda) =
      Measure.pi (fun i ↦
        harperGaussianRegressionBlockLaw
          (variance i) (residualVariance i) (lambda i)) := by
  let source := harperGaussianRegressionSource variance residualVariance
  let coordinateMap := harperGaussianRegressionPairPathCLM lambda
  have hsource :
      Measure.map (harperPairPathZipCLM n) source =
        Measure.pi (fun i ↦
          (gaussianReal 0 (variance i)).prod
            (gaussianReal 0 (residualVariance i))) := by
    simpa only [source, harperGaussianRegressionSource] using!
      map_harperPairPathZipCLM_gaussianSource_eq_pi_prod
        variance residualVariance
  have hcommute :
      (fun z ↦ harperPairPathZipCLM n
          (harperGaussianRegressionMap lambda z)) =
        fun z ↦ coordinateMap (harperPairPathZipCLM n z) := by
    funext z
    ext i <;> rfl
  unfold harperRegressedGaussianTwoWalkMeasure
  calc
    Measure.map (harperPairPathZipCLM n)
        (Measure.map (harperGaussianRegressionMap lambda) source) =
      Measure.map
        (fun z ↦ harperPairPathZipCLM n
          (harperGaussianRegressionMap lambda z)) source := by
        rw [Measure.map_map]
        · rfl
        · exact (harperPairPathZipCLM n).measurable
        · exact measurable_harperGaussianRegressionMap lambda
    _ = Measure.map (fun z ↦ coordinateMap (harperPairPathZipCLM n z))
          source := by rw [hcommute]
    _ = Measure.map coordinateMap
          (Measure.map (harperPairPathZipCLM n) source) := by
        rw [Measure.map_map]
        · rfl
        · exact coordinateMap.measurable
        · exact (harperPairPathZipCLM n).measurable
    _ = Measure.map coordinateMap
          (Measure.pi (fun i ↦
            (gaussianReal 0 (variance i)).prod
              (gaussianReal 0 (residualVariance i)))) := by rw [hsource]
    _ = Measure.pi (fun i ↦
          Measure.map (harperGaussianRegressionBlockMap (lambda i))
            ((gaussianReal 0 (variance i)).prod
              (gaussianReal 0 (residualVariance i)))) := by
        simpa only [coordinateMap,
          harperGaussianRegressionPairPathCLM_apply] using!
          (Measure.pi_map_pi
            (μ := fun i ↦
              (gaussianReal 0 (variance i)).prod
                (gaussianReal 0 (residualVariance i)))
            (f := fun i ↦ harperGaussianRegressionBlockMap (lambda i))
            (fun i ↦
              (harperGaussianRegressionBlockMap
                (lambda i)).measurable.aemeasurable))
    _ = _ := by rfl

/-- Characteristic function of a generic regression block. -/
theorem harperBivariateCharacteristic_gaussianRegressionBlockLaw
    (variance residualVariance : NNReal) (lambda v w : Real) :
    harperBivariateCharacteristic
        (harperGaussianRegressionBlockLaw
          variance residualVariance lambda) (v, w) =
      Complex.exp
        (-((((v + w * lambda) ^ (2 : Nat) * (variance : Real) +
              w ^ (2 : Nat) * (residualVariance : Real)) / 2 :
                Real) : Complex)) := by
  rw [harperBivariateCharacteristic]
  unfold harperGaussianRegressionBlockLaw
  rw [charFunDual_map, charFunDual_prod]
  have hfirst :
      ((harperTwoHeightProjection v w).comp
          (harperGaussianRegressionBlockMap lambda)).comp
            (ContinuousLinearMap.inl Real Real Real) =
        InnerProductSpace.toDualMap Real Real (v + w * lambda) := by
    ext
    simp [harperTwoHeightProjection_apply,
      RCLike.inner_apply]
  have hsecond :
      ((harperTwoHeightProjection v w).comp
          (harperGaussianRegressionBlockMap lambda)).comp
            (ContinuousLinearMap.inr Real Real Real) =
        InnerProductSpace.toDualMap Real Real w := by
    ext
    simp [harperTwoHeightProjection_apply,
      RCLike.inner_apply]
  rw [hfirst, hsecond, ← charFun_eq_charFunDual_toDualMap,
    ← charFun_eq_charFunDual_toDualMap]
  change
    charFun (gaussianReal 0 variance) (v + w * lambda) *
      charFun (gaussianReal 0 residualVariance) w = _
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Finite exact Gaussian path -/

/-! ## Elementary parameter bounds -/

/-- The scheduled square-mass envelope is bounded by the elementary
geometric block scale. -/
theorem harperScheduledSquareEnvelope_le_threeHalves_geometric (j : Nat) :
    Problem520.harperScheduledSquareEnvelope j ≤
      (3 / 2 : Real) * (1 / 2 : Real) ^ j := by
  have hendpointPos :
      (0 : Real) < Problem520.harperBlockEndpoint j := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos j
  have hlogPos :
      0 < Real.log (Problem520.harperBlockEndpoint j : Real) :=
    Real.log_pos (by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
        (Problem520.harperBlockEndpoint_ge_sixteen j))
  have hlogLe :
      Real.log (Problem520.harperBlockEndpoint j : Real) ≤
        (Problem520.harperBlockEndpoint j : Real) := by
    have h := Real.log_le_sub_one_of_pos hendpointPos
    linarith
  have hinv :
      (Problem520.harperBlockEndpoint j : Real)⁻¹ ≤
        Problem520.invLog (Problem520.harperBlockEndpoint j) := by
    unfold Problem520.invLog
    exact (inv_le_inv₀ hendpointPos hlogPos).2 hlogLe
  unfold Problem520.harperScheduledSquareEnvelope
  calc
    (3 / 2 : Real) *
        (Problem520.harperBlockEndpoint j : Real)⁻¹ ≤
      (3 / 2 : Real) *
        Problem520.invLog (Problem520.harperBlockEndpoint j) := by
          gcongr
    _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ j := by
      gcongr
      exact Problem520.invLog_harperBlockEndpoint_le_geometric j

/-- Eventually the strong-PNT theta envelope is itself bounded by a fixed
multiple of the elementary geometric block scale. -/
theorem eventually_harperScheduledThetaEnvelope_le_geometric
    {c C : Real} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ j : Nat in atTop,
      Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * (1 / 2 : Real) ^ j := by
  filter_upwards
    [Problem520.eventually_harperScheduledThetaEnvelope_le_invLog_sq hc hC]
      with j hj
  have hinv := Problem520.invLog_harperBlockEndpoint_le_geometric j
  have hinv0 : 0 ≤ Problem520.invLog
      (Problem520.harperBlockEndpoint j) :=
    (Problem520.invLog_harperBlockEndpoint_pos j).le
  have hpow0 : 0 ≤ (1 / 2 : Real) ^ j := by positivity
  have hpow1 : (1 / 2 : Real) ^ j ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * Problem520.invLog
          (Problem520.harperBlockEndpoint j) ^ (2 : Nat) := hj
    _ ≤ (C + 1) * ((1 / 2 : Real) ^ j) ^ (2 : Nat) := by
      gcongr
    _ ≤ (C + 1) * (1 / 2 : Real) ^ j := by
      have hC1 : 0 ≤ C + 1 := by linarith
      apply mul_le_mul_of_nonneg_left _ hC1
      nlinarith [sq_nonneg ((1 / 2 : Real) ^ j)]

/-! ## The scheduled shell consequence -/

/-! ## A moderate-cell lower bound for the correlated Gaussian -/

/-- A covariance-matched regression block assigns an explicit positive mass
to every short rectangle.  The proof uses a fixed inner source rectangle;
the bound is deliberately elementary because its role is only to absorb the
much smaller Fourier replacement error. -/
theorem harperGaussianRegressionBlockLaw_rectangleMass_lower
    (variance residualVariance : NNReal) (lambda a b delta : Real)
    (hvarianceLower : (1 / 4 : Real) ≤ variance)
    (hvarianceUpper : (variance : Real) ≤ 1 / 2)
    (hresidualLower : (1 / 4 : Real) ≤ residualVariance)
    (hresidualUpper : (residualVariance : Real) ≤ 1 / 2)
    (hlambda : |lambda| ≤ (3 / 8 : Real))
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta ^ (2 : Nat) / 64) *
        Real.exp (-2 *
          ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat))) ≤
      (harperGaussianRegressionBlockLaw
        variance residualVariance lambda).real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
  let source : Measure (Real × Real) :=
    (gaussianReal 0 variance).prod (gaussianReal 0 residualVariance)
  let A : Set Real := Ioc a (a + delta / 4)
  let c : Real := b - lambda * a + delta / 4
  let B : Set Real := Ioc c (c + delta / 4)
  let R : Set (Real × Real) := Ioc a (a + delta) ×ˢ Ioc b (b + delta)
  have hRmeas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hmap :
      (harperGaussianRegressionBlockLaw
          variance residualVariance lambda).real R =
        source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) := by
    unfold harperGaussianRegressionBlockLaw
    exact map_measureReal_apply
      (harperGaussianRegressionBlockMap lambda).measurable hRmeas
  have hsubset : A ×ˢ B ⊆
      harperGaussianRegressionBlockMap lambda ⁻¹' R := by
    intro z hz
    have hx := hz.1
    have hw := hz.2
    have hdeltaNonneg : 0 ≤ delta := hdelta0.le
    have hu0 : 0 < z.1 - a := by linarith [hx.1]
    have hu1 : z.1 - a ≤ delta / 4 := by linarith [hx.2]
    have hlambdaU : |lambda * (z.1 - a)| ≤ 3 * delta / 32 := by
      rw [abs_mul]
      have huAbs : |z.1 - a| = z.1 - a := abs_of_pos hu0
      rw [huAbs]
      calc
        |lambda| * (z.1 - a) ≤ (3 / 8 : Real) * (delta / 4) := by
          exact mul_le_mul hlambda hu1 hu0.le (by norm_num)
        _ = 3 * delta / 32 := by ring
    have hlambdaBounds := abs_le.mp hlambdaU
    have hv0 : delta / 4 < z.2 - (b - lambda * a) := by
      dsimp only [B, c] at hw
      linarith [hw.1]
    have hv1 : z.2 - (b - lambda * a) ≤ delta / 2 := by
      dsimp only [B, c] at hw
      linarith [hw.2]
    change harperGaussianRegressionBlockMap lambda z ∈ R
    rw [harperGaussianRegressionBlockMap_apply]
    constructor
    · dsimp only [R]
      constructor <;> linarith [hx.1, hx.2]
    · dsimp only [R]
      constructor <;> nlinarith
  have hmono : source.real (A ×ˢ B) ≤
      source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) :=
    measureReal_mono hsubset
  have hA :
      ((delta / 4) / 2) * Real.exp (-2 * (|a| + 1) ^ (2 : Nat)) ≤
        (gaussianReal 0 variance).real A := by
    dsimp only [A]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      hvarianceLower hvarianceUpper (by positivity) (by linarith)
  have hB :
      ((delta / 4) / 2) * Real.exp (-2 * (|c| + 1) ^ (2 : Nat)) ≤
        (gaussianReal 0 residualVariance).real B := by
    dsimp only [B]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      hresidualLower hresidualUpper (by positivity) (by linarith)
  have hprod : source.real (A ×ˢ B) =
      (gaussianReal 0 variance).real A *
        (gaussianReal 0 residualVariance).real B := by
    simp only [source, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hmap]
  calc
    (delta ^ (2 : Nat) / 64) *
        Real.exp (-2 *
          ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat))) =
      (((delta / 4) / 2) *
          Real.exp (-2 * (|a| + 1) ^ (2 : Nat))) *
        (((delta / 4) / 2) *
          Real.exp (-2 * (|c| + 1) ^ (2 : Nat))) := by
      dsimp only [c]
      rw [show
        -2 * ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat)) =
          -2 * (|a| + 1) ^ (2 : Nat) +
            -2 * (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat) by ring,
        Real.exp_add]
      ring
    _ ≤ (gaussianReal 0 variance).real A *
        (gaussianReal 0 residualVariance).real B := by
      exact mul_le_mul hA hB (by positivity) measureReal_nonneg
    _ = source.real (A ×ˢ B) := hprod.symm
    _ ≤ source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) := hmono

end
end Problem1144
end Erdos
