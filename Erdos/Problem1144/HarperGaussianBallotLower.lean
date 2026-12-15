module

public import Erdos.Problem1144.HarperBallotLowerComparison
public import Erdos.Problem1144.HarperRestrictedGraphEnergy

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# A lower Gaussian ballot estimate

The short route is Levy's maximal inequality.  For independent centered
symmetric increments it bounds the chance of ever crossing `x` by twice the
terminal upper tail.  For a Gaussian terminal value this leaves the central
interval mass, which is of order `1 / sqrt n`.
-/

/-- Every nondegenerate centered Gaussian puts exactly half of its mass on
the positive half-line. -/
theorem gaussianReal_zero_real_Ioi_zero_eq_half
    {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = (1 / 2 : Real) := by
  let mu : Measure Real := gaussianReal 0 v
  have hmap : mu.map (fun x : Real => -x) = mu := by
    simpa only [mu, neg_zero] using! (gaussianReal_map_neg (μ := (0 : Real)) (v := v))
  have hsymm : mu.real (Set.Ioi 0) = mu.real (Set.Iio 0) := by
    apply congrArg ENNReal.toReal
    calc
      mu (Set.Ioi 0) = (mu.map (fun x : Real => -x)) (Set.Ioi 0) := by rw [hmap]
      _ = mu ((fun x : Real => -x) ⁻¹' Set.Ioi 0) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      _ = mu (Set.Iio 0) := by
        congr 1
        ext x
        simp
  have hsingleton : mu.real ({0} : Set Real) = 0 := by
    rw [Measure.real, (nullSingletonClass_gaussianReal hv).measure_singleton, ENNReal.toReal_zero]
  have hIic : mu.real (Set.Iic 0) = mu.real (Set.Iio 0) := by
    rw [show Set.Iic (0 : Real) = Set.Iio 0 ∪ {0} by
      ext x
      simp [le_iff_lt_or_eq]]
    rw [measureReal_union]
    · simp only [hsingleton, add_zero]
    · exact Set.disjoint_singleton_right.mpr (by simp)
    · exact measurableSet_singleton 0
  have hcompl := measureReal_add_measureReal_compl
    (μ := mu) (s := Set.Ioi (0 : Real)) measurableSet_Ioi
  have huniv : mu.real Set.univ = 1 := by simp [mu]
  have hsum : mu.real (Set.Ioi 0) + mu.real (Set.Iio 0) = 1 := by
    rw [← hIic]
    simpa only [compl_Ioi, huniv] using! hcompl
  rw [← hsymm] at hsum
  linarith

/-- Upper-tail probability of the unrestricted varying-variance Gaussian
walk. -/
noncomputable def gaussianVarianceWalkUpperTail
    (vs : List NNReal) (x : Real) : Real :=
  (gaussianReal 0 vs.sum).real (Set.Ioi x)

theorem gaussianVarianceWalkUpperTail_nonneg_le_one
    (vs : List NNReal) (x : Real) :
    0 <= gaussianVarianceWalkUpperTail vs x ∧
      gaussianVarianceWalkUpperTail vs x <= 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem measurable_gaussianVarianceWalkUpperTail (vs : List NNReal) :
    Measurable (gaussianVarianceWalkUpperTail vs) := by
  let mu : Measure Real := gaussianReal 0 vs.sum
  have hfun : gaussianVarianceWalkUpperTail vs =
      fun x => 1 - cdf mu x := by
    funext x
    rw [show gaussianVarianceWalkUpperTail vs x = mu.real (Set.Ioi x) by rfl,
      ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      cdf_eq_real]
  rw [hfun]
  exact measurable_const.sub (monotone_cdf mu).measurable

theorem integrable_gaussianVarianceWalkUpperTail_comp_sub
    (v : NNReal) (vs : List NNReal) (x : Real) :
    Integrable (fun z => gaussianVarianceWalkUpperTail vs (x - z))
      (gaussianReal 0 v) := by
  apply (integrable_const (μ := gaussianReal 0 v) (1 : Real)).mono'
  · exact (measurable_gaussianVarianceWalkUpperTail vs).comp
      (measurable_const.sub measurable_id) |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (gaussianVarianceWalkUpperTail_nonneg_le_one vs (x - z)).1]
      exact (gaussianVarianceWalkUpperTail_nonneg_le_one vs (x - z)).2

theorem half_le_gaussianVarianceWalkUpperTail_of_nonpos
    (vs : List NNReal) (hsum : vs.sum ≠ 0) {x : Real} (hx : x <= 0) :
    (1 / 2 : Real) <= gaussianVarianceWalkUpperTail vs x := by
  calc
    (1 / 2 : Real) = (gaussianReal 0 vs.sum).real (Set.Ioi 0) :=
      (gaussianReal_zero_real_Ioi_zero_eq_half hsum).symm
    _ <= (gaussianReal 0 vs.sum).real (Set.Ioi x) := by
      exact measureReal_mono (by intro z hz; exact lt_of_le_of_lt hx hz)
    _ = gaussianVarianceWalkUpperTail vs x := rfl

/-- Convolution recursion for the terminal upper tail. -/
theorem gaussianVarianceWalkUpperTail_cons
    (v : NNReal) (vs : List NNReal) (x : Real) :
    gaussianVarianceWalkUpperTail (v :: vs) x =
      ∫ z, gaussianVarianceWalkUpperTail vs (x - z) ∂gaussianReal 0 v := by
  let mu : Measure Real := gaussianReal 0 v
  let nu : Measure Real := gaussianReal 0 vs.sum
  let f : Real -> Real := (Set.Ioi x).indicator (fun _ => 1)
  have hf : Integrable f (mu ∗ nu) := by
    exact (integrable_indicator_iff measurableSet_Ioi).2 integrableOn_const
  have hconv : mu ∗ nu = gaussianReal 0 (v + vs.sum) := by
    simpa only [mu, nu, zero_add] using!
      (gaussianReal_conv_gaussianReal
        (m₁ := (0 : Real)) (m₂ := (0 : Real)) (v₁ := v) (v₂ := vs.sum))
  calc
    gaussianVarianceWalkUpperTail (v :: vs) x =
        (mu ∗ nu).real (Set.Ioi x) := by
      simp only [gaussianVarianceWalkUpperTail, List.sum_cons, hconv]
    _ = ∫ w, f w ∂(mu ∗ nu) := by
      simpa only [f] using!
        (integral_indicator_one (μ := mu ∗ nu) measurableSet_Ioi).symm
    _ = ∫ z, ∫ y, f (z + y) ∂nu ∂mu :=
      MeasureTheory.integral_conv hf
    _ = ∫ z, gaussianVarianceWalkUpperTail vs (x - z) ∂mu := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (∫ y, f (z + y) ∂nu) = nu.real (Set.Ioi (x - z))
        rw [← integral_indicator_one (μ := nu) measurableSet_Ioi]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          by_cases hzy : x < z + y
          · have hy : x - z < y := by linarith
            simp [f, Set.indicator, hzy, hy]
          · have hy : ¬ x - z < y := by linarith
            simp [f, Set.indicator, hzy, hy]
    _ = ∫ z, gaussianVarianceWalkUpperTail vs (x - z)
        ∂gaussianReal 0 v := rfl

private theorem list_sum_ne_zero_of_ne_nil_of_mem_ne_zero
    {vs : List NNReal} (hne : vs ≠ [])
    (hpos : ∀ v ∈ vs, v ≠ 0) : vs.sum ≠ 0 := by
  cases vs with
  | nil => exact (hne rfl).elim
  | cons v vs =>
      have hv : 0 < v := pos_iff_ne_zero.mpr (hpos v (by simp))
      exact ne_of_gt (lt_of_lt_of_le hv (by simp))

/-- On the first increment's crossing half-line, the remaining centered
Gaussian tail has conditional probability at least one half.  This is the
one-line symmetry input in Levy's maximal inequality. -/
theorem half_mul_gaussian_Ioi_le_integral_upperTail
    (v : NNReal) (vs : List NNReal)
    (hpos : ∀ w ∈ vs, w ≠ 0) (x : Real) :
    (1 / 2 : Real) * (gaussianReal 0 v).real (Set.Ioi x) <=
      ∫ z in Set.Ioi x,
        gaussianVarianceWalkUpperTail vs (x - z) ∂gaussianReal 0 v := by
  have hint := integrable_gaussianVarianceWalkUpperTail_comp_sub v vs x
  calc
    (1 / 2 : Real) * (gaussianReal 0 v).real (Set.Ioi x) =
        ∫ _z in Set.Ioi x, (1 / 2 : Real) ∂gaussianReal 0 v := by
      rw [setIntegral_const]
      simp only [smul_eq_mul]
      ring
    _ <= ∫ z in Set.Ioi x,
        gaussianVarianceWalkUpperTail vs (x - z) ∂gaussianReal 0 v := by
      apply setIntegral_mono_on integrableOn_const hint.integrableOn
        measurableSet_Ioi
      intro z hz
      have hz' : x < z := hz
      have hxz : x - z < 0 := by linarith
      by_cases hnil : vs = []
      · subst vs
        rw [gaussianVarianceWalkUpperTail, List.sum_nil, gaussianReal_zero_var]
        rw [Measure.real, Measure.dirac_apply' 0 measurableSet_Ioi]
        simp [Set.indicator, hxz]
        norm_num
      · exact half_le_gaussianVarianceWalkUpperTail_of_nonpos vs
          (list_sum_ne_zero_of_ne_nil_of_mem_ne_zero hnil hpos) hxz.le

/-- Levy's maximal inequality, expressed in the direction needed here: the
finite Gaussian walk's survival probability is at least one minus twice its
terminal upper tail.  The proof is an induction on the increments; symmetry
of the untouched tail supplies the factor `2`. -/
theorem one_sub_two_mul_upperTail_le_gaussianVarianceWalkSurvivalProbability
    (vs : List NNReal) (hpos : ∀ v ∈ vs, v ≠ 0)
    {x : Real} (hx : 0 <= x) :
    1 - 2 * gaussianVarianceWalkUpperTail vs x <=
      Problem520.gaussianVarianceWalkSurvivalProbability vs x := by
  induction vs generalizing x with
  | nil =>
      simp [gaussianVarianceWalkUpperTail,
        Problem520.gaussianVarianceWalkSurvivalProbability,
        Problem520.gaussianVarianceKilledExpectation, Set.indicator, not_lt.mpr hx]
  | cons v vs ih =>
      have hv : v ≠ 0 := hpos v (by simp)
      have hvTail : ∀ w ∈ vs, w ≠ 0 := by
        intro w hw
        exact hpos w (by simp [hw])
      let mu : Measure Real := gaussianReal 0 v
      let T : Real -> Real := fun z =>
        gaussianVarianceWalkUpperTail vs (x - z)
      let P : Real -> Real := fun z =>
        Problem520.gaussianVarianceWalkSurvivalProbability vs (x - z)
      have hTint : Integrable T mu := by
        simpa only [T, mu] using!
          integrable_gaussianVarianceWalkUpperTail_comp_sub v vs x
      have hPint : IntegrableOn P (Set.Iic x) mu := by
        apply (integrableOn_const (C := (1 : Real))).mono'
        · exact (Problem520.measurable_gaussianVarianceWalkSurvivalProbability vs).comp
            (measurable_const.sub measurable_id) |>.aestronglyMeasurable
        · exact (ae_restrict_mem measurableSet_Iic).mono fun z _hz => by
            rw [Real.norm_eq_abs, abs_of_nonneg
              (Problem520.gaussianVarianceWalkSurvivalProbability_nonneg_le_one
                vs (x - z)).1]
            exact
              (Problem520.gaussianVarianceWalkSurvivalProbability_nonneg_le_one
                vs (x - z)).2
      have hcompare :
          (∫ z in Set.Iic x, (1 - 2 * T z) ∂mu) <=
            ∫ z in Set.Iic x, P z ∂mu := by
        apply setIntegral_mono_on
        · exact (integrableOn_const : IntegrableOn
            (fun _ : Real => (1 : Real)) (Set.Iic x) mu).sub
              (hTint.const_mul 2).integrableOn
        · exact hPint
        · exact measurableSet_Iic
        · intro z hz
          exact ih hvTail (sub_nonneg.mpr hz)
      have hcross :
          (1 / 2 : Real) * mu.real (Set.Ioi x) <=
            ∫ z in Set.Ioi x, T z ∂mu := by
        simpa only [mu, T] using!
          half_mul_gaussian_Ioi_le_integral_upperTail v vs hvTail x
      have hpartition :
          mu.real (Set.Iic x) + mu.real (Set.Ioi x) = 1 := by
        have h := measureReal_add_measureReal_compl
          (μ := mu) (s := Set.Iic x) measurableSet_Iic
        simpa only [compl_Iic, probReal_univ] using! h
      have htailSplit :
          gaussianVarianceWalkUpperTail (v :: vs) x =
            (∫ z in Set.Iic x, T z ∂mu) +
              ∫ z in Set.Ioi x, T z ∂mu := by
        rw [gaussianVarianceWalkUpperTail_cons]
        rw [← integral_add_compl measurableSet_Iic hTint, compl_Iic]
      have hrestricted :
          (∫ z in Set.Iic x, (1 - 2 * T z) ∂mu) =
            mu.real (Set.Iic x) -
              2 * ∫ z in Set.Iic x, T z ∂mu := by
        have hOne : IntegrableOn (fun _ : Real => (1 : Real))
            (Set.Iic x) mu := integrableOn_const
        have hTwo : IntegrableOn (fun z => 2 * T z)
            (Set.Iic x) mu := (hTint.const_mul 2).integrableOn
        calc
          (∫ z in Set.Iic x, (1 - 2 * T z) ∂mu) =
              (∫ _z in Set.Iic x, (1 : Real) ∂mu) -
                ∫ z in Set.Iic x, 2 * T z ∂mu :=
            integral_sub hOne hTwo
          _ = mu.real (Set.Iic x) -
                2 * ∫ z in Set.Iic x, T z ∂mu := by
            rw [setIntegral_const, integral_const_mul]
            simp only [smul_eq_mul, mul_one]
      rw [Problem520.gaussianVarianceWalkSurvivalProbability,
        Problem520.gaussianVarianceKilledExpectation_cons]
      change 1 - 2 * gaussianVarianceWalkUpperTail (v :: vs) x <=
        ∫ z in Set.Iic x, P z ∂mu
      calc
        1 - 2 * gaussianVarianceWalkUpperTail (v :: vs) x =
            1 - 2 * ((∫ z in Set.Iic x, T z ∂mu) +
              ∫ z in Set.Ioi x, T z ∂mu) := by rw [htailSplit]
        _ <= mu.real (Set.Iic x) -
              2 * ∫ z in Set.Iic x, T z ∂mu := by
          nlinarith
        _ = ∫ z in Set.Iic x, (1 - 2 * T z) ∂mu := hrestricted.symm
        _ <= ∫ z in Set.Iic x, P z ∂mu := hcompare

/-- Symmetry identifies the remainder in Levy's inequality with a centered
Gaussian interval. -/
theorem one_sub_two_mul_gaussianUpperTail_eq_Icc
    {v : NNReal} {x : Real} (hx : 0 <= x) :
    1 - 2 * (gaussianReal 0 v).real (Set.Ioi x) =
      (gaussianReal 0 v).real (Set.Icc (-x) x) := by
  let mu : Measure Real := gaussianReal 0 v
  have hmap : mu.map (fun z : Real => -z) = mu := by
    simpa only [mu, neg_zero] using!
      (gaussianReal_map_neg (μ := (0 : Real)) (v := v))
  have hsymm : mu.real (Set.Iio (-x)) = mu.real (Set.Ioi x) := by
    apply congrArg ENNReal.toReal
    calc
      mu (Set.Iio (-x)) =
          (mu.map (fun z : Real => -z)) (Set.Iio (-x)) := by rw [hmap]
      _ = mu ((fun z : Real => -z) ⁻¹' Set.Iio (-x)) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
      _ = mu (Set.Ioi x) := by
        congr 1
        ext z
        simp
  have hdisj : Disjoint (Set.Iio (-x)) (Set.Ioi x) := by
    exact Set.disjoint_left.2 fun z hzLower hzUpper => by
      have hzLower' : z < -x := hzLower
      have hzUpper' : x < z := hzUpper
      linarith
  have houtside :
      mu.real ((Set.Icc (-x) x)ᶜ) =
        2 * mu.real (Set.Ioi x) := by
    rw [show (Set.Icc (-x) x)ᶜ = Set.Iio (-x) ∪ Set.Ioi x by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      constructor <;> intro h
      · by_cases hz : z < -x
        · exact Or.inl hz
        · exact Or.inr (lt_of_not_ge fun hzx => h ⟨le_of_not_gt hz, hzx⟩)
      · rintro ⟨hzLower, hzUpper⟩
        rcases h with h | h <;> linarith]
    rw [measureReal_union hdisj measurableSet_Ioi, hsymm]
    ring
  have hcompl := measureReal_compl
    (μ := mu) (s := Set.Icc (-x) x) measurableSet_Icc
  rw [houtside, probReal_univ] at hcompl
  change 1 - 2 * mu.real (Set.Ioi x) = mu.real (Set.Icc (-x) x)
  linarith

/-- Elementary density lower bound on the centered interval of radius
`1 / 2`.  The deliberately weak exponent leaves a simple numerical budget
for the auxiliary-fence subtraction. -/
theorem invSqrt_mul_exp_eighth_le_gaussianReal_Icc_neg_half_half
    {v : NNReal} (hv : v ≠ 0) :
    (Real.sqrt (2 * Real.pi * (v : Real)))⁻¹ *
        Real.exp (-(1 : Real) / (8 * (v : Real))) <=
      (gaussianReal 0 v).real (Set.Icc (-(1 / 2 : Real)) (1 / 2)) := by
  have hvReal : 0 < (v : Real) := by positivity
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv]
  rw [ENNReal.toReal_ofReal]
  · calc
      (Real.sqrt (2 * Real.pi * (v : Real)))⁻¹ *
          Real.exp (-(1 : Real) / (8 * (v : Real))) =
          ∫ _z in Set.Icc (-(1 / 2 : Real)) (1 / 2),
            (Real.sqrt (2 * Real.pi * (v : Real)))⁻¹ *
              Real.exp (-(1 : Real) / (8 * (v : Real))) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
        norm_num
      _ <= ∫ z in Set.Icc (-(1 / 2 : Real)) (1 / 2),
          gaussianPDFReal 0 v z := by
        apply setIntegral_mono_on
        · exact integrableOn_const (by simp)
        · exact (integrable_gaussianPDFReal 0 v).integrableOn
        · exact measurableSet_Icc
        · intro z hz
          have hzsq : z ^ 2 <= (1 / 4 : Real) := by
            have hzleft : 0 <= z + 1 / 2 := by linarith [hz.1]
            have hzright : 0 <= 1 / 2 - z := by linarith [hz.2]
            nlinarith [mul_nonneg hzleft hzright]
          have hquot : z ^ 2 / (2 * (v : Real)) <=
              1 / (8 * (v : Real)) := by
            calc
              z ^ 2 / (2 * (v : Real)) <=
                  (1 / 4 : Real) / (2 * (v : Real)) :=
                div_le_div_of_nonneg_right hzsq (by positivity)
              _ = 1 / (8 * (v : Real)) := by ring
          have hexp : Real.exp (-(1 : Real) / (8 * (v : Real))) <=
              Real.exp (-z ^ 2 / (2 * (v : Real))) := by
            apply Real.exp_le_exp.mpr
            calc
              -(1 : Real) / (8 * (v : Real)) =
                  -(1 / (8 * (v : Real))) := by ring
              _ <= -(z ^ 2 / (2 * (v : Real))) := neg_le_neg hquot
              _ = -z ^ 2 / (2 * (v : Real)) := by ring
          unfold gaussianPDFReal
          simp only [sub_zero]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => gaussianPDFReal_nonneg 0 v z)

/-- The half-height centered terminal interval still has a fixed
inverse-square-root mass. -/
theorem half_exp_neg_two_div_sqrt_le_gaussianReal_Icc_neg_half_half
    {v : NNReal} {n : Nat} (hn : 0 < n)
    (hlower : (n : Real) / 4 <= (v : Real))
    (hupper : (v : Real) <= (n : Real) / 2) :
    Real.exp (-2) / (2 * Real.sqrt (n : Real)) <=
      (gaussianReal 0 v).real (Set.Icc (-(1 / 2 : Real)) (1 / 2)) := by
  have hvReal : 0 < (v : Real) := by
    have hnReal : 0 < (n : Real) := by exact_mod_cast hn
    linarith
  have hv : v ≠ 0 := by
    intro hzero
    simp [hzero] at hvReal
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hsqrtN : 0 < Real.sqrt (n : Real) := Real.sqrt_pos.2 hnReal
  have hden : 0 < Real.sqrt (2 * Real.pi * (v : Real)) := by positivity
  have hinside : 2 * Real.pi * (v : Real) <= 4 * (n : Real) := by
    calc
      2 * Real.pi * (v : Real) <=
          2 * Real.pi * ((n : Real) / 2) := by gcongr
      _ <= 4 * (n : Real) := by
        nlinarith [Real.pi_lt_four]
  have hdenle : Real.sqrt (2 * Real.pi * (v : Real)) <=
      2 * Real.sqrt (n : Real) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hsquare := Real.sq_sqrt hnReal.le
      nlinarith
  have hcoef : 1 / (2 * Real.sqrt (n : Real)) <=
      (Real.sqrt (2 * Real.pi * (v : Real)))⁻¹ := by
    simpa only [one_div] using! one_div_le_one_div_of_le hden hdenle
  have hquot : 1 / (8 * (v : Real)) <= 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * (v : Real))).2
    have hnOne : (1 : Real) <= n := by exact_mod_cast hn
    nlinarith
  have hexp : Real.exp (-2) <=
      Real.exp (-(1 : Real) / (8 * (v : Real))) := by
    apply Real.exp_le_exp.mpr
    calc
      (-2 : Real) <= -(1 / (8 * (v : Real))) := neg_le_neg hquot
      _ = -(1 : Real) / (8 * (v : Real)) := by ring
  calc
    Real.exp (-2) / (2 * Real.sqrt (n : Real)) =
        (1 / (2 * Real.sqrt (n : Real))) * Real.exp (-2) := by ring
    _ <= (Real.sqrt (2 * Real.pi * (v : Real)))⁻¹ *
        Real.exp (-(1 : Real) / (8 * (v : Real))) := by
      gcongr
    _ <= (gaussianReal 0 v).real
        (Set.Icc (-(1 / 2 : Real)) (1 / 2)) :=
      invSqrt_mul_exp_eighth_le_gaussianReal_Icc_neg_half_half hv

private theorem list_sum_coe_between_length_mul
    (vs : List NNReal) {lo hi : Real}
    (hlower : ∀ v ∈ vs, lo <= (v : Real))
    (hupper : ∀ v ∈ vs, (v : Real) <= hi) :
    lo * vs.length <= (vs.sum : Real) ∧
      (vs.sum : Real) <= hi * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have hvLower := hlower v (by simp)
      have hvUpper := hupper v (by simp)
      have htailLower : ∀ w ∈ vs, lo <= (w : Real) := by
        intro w hw
        exact hlower w (by simp [hw])
      have htailUpper : ∀ w ∈ vs, (w : Real) <= hi := by
        intro w hw
        exact hupper w (by simp [hw])
      have htail := ih htailLower htailUpper
      simp only [List.sum_cons, NNReal.coe_add, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      constructor <;> nlinarith

/-- The same Lévy lower ballot estimate at flat height `1 / 2`. -/
theorem half_exp_neg_two_div_sqrt_le_gaussianVarianceWalkSurvivalProbability
    (vs : List NNReal) (hne : vs ≠ [])
    (hlower : ∀ v ∈ vs, (1 / 4 : NNReal) <= v)
    (hupper : ∀ v ∈ vs, v <= (1 / 2 : NNReal)) :
    Real.exp (-2) / (2 * Real.sqrt (vs.length : Real)) <=
      Problem520.gaussianVarianceWalkSurvivalProbability vs (1 / 2) := by
  have hn : 0 < vs.length := List.length_pos_of_ne_nil hne
  have hpos : ∀ v ∈ vs, v ≠ 0 := by
    intro v hv hzero
    have := hlower v hv
    simp [hzero] at this
  have hbounds := list_sum_coe_between_length_mul vs
    (lo := (1 / 4 : Real)) (hi := (1 / 2 : Real))
    (fun v hv => by exact_mod_cast hlower v hv)
    (fun v hv => by exact_mod_cast hupper v hv)
  have hmass :=
    half_exp_neg_two_div_sqrt_le_gaussianReal_Icc_neg_half_half
      (v := vs.sum) (n := vs.length) hn (by nlinarith [hbounds.1])
        (by nlinarith [hbounds.2])
  have hsymm := one_sub_two_mul_gaussianUpperTail_eq_Icc
    (v := vs.sum) (x := (1 / 2 : Real)) (by norm_num)
  have hlevy :=
    one_sub_two_mul_upperTail_le_gaussianVarianceWalkSurvivalProbability
      vs hpos (x := (1 / 2 : Real)) (by norm_num)
  calc
    Real.exp (-2) / (2 * Real.sqrt (vs.length : Real)) <=
        (gaussianReal 0 vs.sum).real
          (Set.Icc (-(1 / 2 : Real)) (1 / 2)) := hmass
    _ = 1 - 2 * gaussianVarianceWalkUpperTail vs (1 / 2) := by
      simpa only [gaussianVarianceWalkUpperTail] using! hsymm.symm
    _ <= Problem520.gaussianVarianceWalkSurvivalProbability vs (1 / 2) :=
      hlevy

/-- Reindex the list model built from a finite variance vector back to the
original finite coordinates. -/
theorem gaussianVarianceWalkSurvivalProbability_ofFn_eq_probability_fin
    (n : Nat) (variance : Fin n -> NNReal) (x : Real) (hx : 0 <= x) :
    Problem520.gaussianVarianceWalkSurvivalProbability
        (List.ofFn variance) x =
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (Problem520.gaussianWalkSurvivalSet n x) := by
  let vs : List NNReal := List.ofFn variance
  rw [Problem520.gaussianVarianceWalkSurvivalProbability_eq_measureReal
    vs hx]
  have hvlen : vs.length = n := by simp [vs]
  let e : Fin vs.length ≃ Fin n := finCongr hvlen
  let E : (Fin vs.length -> Real) ≃ᵐ (Fin n -> Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) e
  have hcoord (i : Fin vs.length) : vs.get i = variance (e i) := by
    dsimp only [vs, e]
    rw [List.get_ofFn]
    congr 1
  have hsource : Problem520.gaussianVarianceWalkMeasure vs =
      Measure.pi (fun i : Fin vs.length =>
        gaussianReal 0 (variance (e i))) := by
    unfold Problem520.gaussianVarianceWalkMeasure
    congr 1
    funext i
    rw [hcoord]
  have hmp := measurePreserving_piCongrLeft
    (μ := fun i : Fin n => gaussianReal 0 (variance i)) e
  have hE (omega : Fin vs.length -> Real) :
      E omega = fun j => omega (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) e)
      omega (e i) = omega i
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n => Real) e omega i
  have hpre : E ⁻¹' Problem520.gaussianWalkSurvivalSet n x =
      Problem520.gaussianWalkSurvivalSet vs.length x := by
    ext omega
    simp only [Set.mem_preimage, Problem520.gaussianWalkSurvivalSet,
      Set.mem_ofPred_eq]
    rw [hE]
    exact Problem520.gaussianWalkSurvives_reindex_finCongr hvlen x omega
  calc
    (Problem520.gaussianVarianceWalkMeasure vs).real
        (Problem520.gaussianWalkSurvivalSet vs.length x) =
      (Measure.pi (fun i : Fin vs.length =>
        gaussianReal 0 (variance (e i)))).real
        (Problem520.gaussianWalkSurvivalSet vs.length x) := by rw [hsource]
    _ = (Measure.pi (fun i : Fin n =>
        gaussianReal 0 (variance i))).real
        (Problem520.gaussianWalkSurvivalSet n x) := by
      rw [← hpre, ← map_measureReal_apply E.measurable
        (Problem520.measurableSet_gaussianWalkSurvivalSet n hx)]
      rw [hmp.map_eq]

/-- Finite-vector form of the lower Gaussian ballot estimate at height
`1 / 2`. -/
theorem half_exp_neg_two_div_sqrt_le_gaussianVarianceWalk_probability_fin
    (n : Nat) (hn : 0 < n) (variance : Fin n -> NNReal)
    (hlower : ∀ i, (1 / 4 : NNReal) <= variance i)
    (hupper : ∀ i, variance i <= (1 / 2 : NNReal)) :
    Real.exp (-2) / (2 * Real.sqrt (n : Real)) <=
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i))).real
        (Problem520.gaussianWalkSurvivalSet n (1 / 2)) := by
  let vs : List NNReal := List.ofFn variance
  have hne : vs ≠ [] := by
    intro hnil
    have : vs.length = 0 := by simp [hnil]
    simp only [vs, List.length_ofFn] at this
    omega
  have hlower' : ∀ v ∈ vs, (1 / 4 : NNReal) <= v :=
    (List.forall_mem_ofFn_iff).2 hlower
  have hupper' : ∀ v ∈ vs, v <= (1 / 2 : NNReal) :=
    (List.forall_mem_ofFn_iff).2 hupper
  have hmain :=
    half_exp_neg_two_div_sqrt_le_gaussianVarianceWalkSurvivalProbability
      vs hne hlower' hupper'
  have htransport :=
    gaussianVarianceWalkSurvivalProbability_ofFn_eq_probability_fin
      n variance (1 / 2 : Real) (by norm_num)
  simpa only [vs, List.length_ofFn, htransport] using! hmain

/-! ## Composition with the reverse local-limit comparison -/

theorem harperPathPartialSum_le_of_gaussianWalkSurvives
    (n : Nat) (x : Real) (omega : Fin n -> Real)
    (h : Problem520.gaussianWalkSurvives n x omega) (k : Fin n) :
    Problem520.harperPathPartialSum omega k <= x := by
  induction n generalizing x with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa only [Problem520.harperPathPartialSum_zero] using! h.1
      · rw [Problem520.harperPathPartialSum_succ]
        have htail := ih (x - omega 0) (fun i => omega i.succ) h.2 j
        linarith

/-- Lower boundary which is automatic inside the scheduled coordinate box,
with one extra cumulative mesh width reserved for reverse slicing. -/
noncomputable def harperScheduledAutomaticLowerBarrier
    (start n : Nat) (k : Fin n) : Real :=
  -(∑ i ∈ Finset.Iic k,
      Problem520.harperScheduledModerateRadius start n i) -
    Problem520.harperCumulativeCellWidth
      (Problem520.harperScheduledRelativeCellWidth start n) k

/-! ## Literal tilted-cube ballot event -/

/-! ## Critical-scale schedule -/

/-- A scheduled endpoint gives a concrete lower bound for the real log-log
scale.  The intentionally loose factor `1/2` avoids all numerical delicacy
around `log 2`. -/
theorem half_index_le_logLogNat_of_harperBlockEndpoint_le
    {B y : Nat} (hy : Problem520.harperBlockEndpoint B <= y) :
    (B : Real) / 2 <= Problem520.logLogNat y := by
  have hlogTwoHalf : (1 / 2 : Real) <= Real.log 2 :=
    (by norm_num : (1 / 2 : Real) <= 0.6931471803).trans
      Real.log_two_gt_d9.le
  have hendpointPos : (0 : Real) < Problem520.harperBlockEndpoint B := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos B
  have hyPos : (0 : Real) < y := hendpointPos.trans_le (by exact_mod_cast hy)
  have hlogMono :
      Real.log (Problem520.harperBlockEndpoint B : Real) <=
        Real.log (y : Real) :=
    Real.log_le_log hendpointPos (by exact_mod_cast hy)
  have hinside : (2 : Real) ^ B <=
      Real.log (Problem520.harperBlockEndpoint B : Real) := by
    rw [Problem520.log_harperBlockEndpoint_eq_sixteen_mul_two_pow]
    push_cast
    have hpow : 0 <= (2 : Real) ^ B := by positivity
    nlinarith
  have hlogEndpointPos : 0 <
      Real.log (Problem520.harperBlockEndpoint B : Real) :=
    (by positivity : (0 : Real) < (2 : Real) ^ B).trans_le hinside
  unfold Problem520.logLogNat
  calc
    (B : Real) / 2 <= (B : Real) * Real.log 2 := by
      have hBnonneg : (0 : Real) <= B := by positivity
      nlinarith
    _ = Real.log ((2 : Real) ^ B) := by rw [Real.log_pow]
    _ <= Real.log
        (Real.log (Problem520.harperBlockEndpoint B : Real)) :=
      Real.log_le_log (by positivity) hinside
    _ <= Real.log (Real.log (y : Real)) :=
      Real.log_le_log hlogEndpointPos hlogMono

/-! ## Closed first moment -/

end
end Problem1144
end Erdos
