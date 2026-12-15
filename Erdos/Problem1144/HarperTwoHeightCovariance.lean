module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperTwoHeightGaussianLaw

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Exact covariance arithmetic for the two-height Gaussian

This file connects the covariance matrix used by the bivariate Gaussian
comparison to the scheduled reciprocal-prime cosine sums.  The centered-sign
variance is exactly `1 - bias^2`; the bias-squared correction is summable on
scheduled prime blocks.  Thus the only nonsummable off-diagonal term is the
difference-frequency cosine kernel, whose strong-PNT estimate detects the
coherence scale `|t-s| * log(BlockEndpoint j) ≍ 1`.
-/

/-- A two-point sign with mean `m` has centered variance `1-m^2`. -/
theorem harperTwoHeightCenteredSignVariance_eq_one_sub_sq
    (p : Nat) (hp : p.Prime) (t s : Real) :
    harperTwoHeightCenteredSignVariance p hp t s =
      1 - harperTwoHeightTiltBias p t s ^ (2 : Nat) := by
  unfold harperTwoHeightCenteredSignVariance
  rw [integral_harperTwoHeightCoin]
  have hsum := harperTwoHeightCoinWeight_false_add_true hp t s
  unfold harperTwoHeightTiltBias
  simp only [Problem520.cubeSign, Bool.false_eq_true, ite_false, ite_true]
  nlinarith

/-- On the scheduled prime range the product tilt still has bias
`O(p^{-1/2})`.  The deliberately loose constant makes the later summable
correction completely elementary. -/
theorem abs_harperTwoHeightTiltBias_le_sixteen_inv_sqrt
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p) (t s : Real) :
    |harperTwoHeightTiltBias p t s| ≤
      16 * (Real.sqrt (p : Real))⁻¹ := by
  let x : Real := p
  let A : Real := 1 + x⁻¹
  let M : Real := harperTwoHeightPrimeNormalizer p t s
  let ct : Real := Real.cos (t * Real.log x)
  let cs : Real := Real.cos (s * Real.log x)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hp.pos
  have hx16 : (16 : Real) ≤ x := by dsimp [x]; exact_mod_cast hp16
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hinv0 : 0 ≤ x⁻¹ := by positivity
  have hinv16 : x⁻¹ ≤ (1 / 16 : Real) := by
    have h := one_div_le_one_div_of_le
      (a := (16 : Real)) (b := x) (by norm_num) hx16
    simpa only [one_div] using! h
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hAone : 1 ≤ A := by dsimp [A]; linarith
  have hAtwo : A ≤ 2 := by dsimp [A]; linarith
  have hctcs : -1 ≤ ct * cs := by
    have habs : |ct * cs| ≤ 1 := by
      calc
        |ct * cs| = |ct| * |cs| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_le.mp habs).1
  have hMformula : M = A ^ (2 : Nat) + 4 * ct * cs * x⁻¹ := by
    dsimp only [M]
    rw [harperTwoHeightPrimeNormalizer_eq_correlation hp]
  have hcross : -(4 * x⁻¹) ≤ 4 * ct * cs * x⁻¹ := by
    have := mul_le_mul_of_nonneg_right hctcs hinv0
    nlinarith
  have hMlower : (3 / 4 : Real) ≤ M := by
    rw [hMformula]
    have hAsq : 1 ≤ A ^ (2 : Nat) := by nlinarith
    nlinarith
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hsum :
      |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
        4 * (Real.sqrt x)⁻¹ := by
    have hct : |2 * ct / Real.sqrt x| ≤
        2 * (Real.sqrt x)⁻¹ := by
      calc
        |2 * ct / Real.sqrt x| = |2 * ct| / Real.sqrt x := by
          rw [abs_div, abs_of_pos hsqrt]
        _ ≤ 2 / Real.sqrt x := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
          nlinarith [Real.abs_cos_le_one (t * Real.log x)]
        _ = 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
    have hcs : |2 * cs / Real.sqrt x| ≤
        2 * (Real.sqrt x)⁻¹ := by
      calc
        |2 * cs / Real.sqrt x| = |2 * cs| / Real.sqrt x := by
          rw [abs_div, abs_of_pos hsqrt]
        _ ≤ 2 / Real.sqrt x := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
          nlinarith [Real.abs_cos_le_one (s * Real.log x)]
        _ = 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
    calc
      |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
          |2 * ct / Real.sqrt x| + |2 * cs / Real.sqrt x| :=
        abs_add_le _ _
      _ ≤ 2 * (Real.sqrt x)⁻¹ + 2 * (Real.sqrt x)⁻¹ :=
        add_le_add hct hcs
      _ = 4 * (Real.sqrt x)⁻¹ := by ring
  have hnum :
      |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x)| ≤
        8 * (Real.sqrt x)⁻¹ := by
    rw [abs_mul, abs_of_pos hA0]
    calc
      A * |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
          A * (4 * (Real.sqrt x)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hA0.le
      _ ≤ 2 * (4 * (Real.sqrt x)⁻¹) :=
        mul_le_mul_of_nonneg_right hAtwo (by positivity)
      _ = 8 * (Real.sqrt x)⁻¹ := by ring
  rw [harperTwoHeightTiltBias_eq hp]
  change |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x) / M| ≤ _
  rw [abs_div, abs_of_pos hM]
  apply (div_le_iff₀ hM).2
  have hinvsqrt : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  calc
    |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x)| ≤
        8 * (Real.sqrt x)⁻¹ := hnum
    _ ≤ (16 * (Real.sqrt x)⁻¹) * M := by nlinarith

theorem harperTwoHeightTiltBias_sq_le_twoFiftySix_inv
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p) (t s : Real) :
    harperTwoHeightTiltBias p t s ^ (2 : Nat) ≤
      256 * (p : Real)⁻¹ := by
  have habs := abs_harperTwoHeightTiltBias_le_sixteen_inv_sqrt
    hp hp16 t s
  have hsqrt0 : 0 ≤ Real.sqrt (p : Real) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt (by exact_mod_cast hp.pos.le)
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (by simpa using! habs) 2
  rw [sq_abs] at hsq
  calc
    harperTwoHeightTiltBias p t s ^ (2 : Nat) ≤
        (16 * (Real.sqrt (p : Real))⁻¹) ^ (2 : Nat) := hsq
    _ = 256 * (p : Real)⁻¹ := by
      rw [mul_pow, inv_pow, hsqrtSq]
      norm_num

/-- Scalar covariance of the exact centered linear block at two observation
heights. -/
noncomputable def harperTwoHeightBlockCoordinateCovariance
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u v : Real) : Real :=
  ∑ p ∈ S,
    harperTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) t s *
      harperTwoHeightPrimeCoefficient p.1 u *
      harperTwoHeightPrimeCoefficient p.1 v

theorem harperTwoHeightPrimeCoefficient_mul
    {p : Nat} (hp : 0 < p) (u v : Real) :
    harperTwoHeightPrimeCoefficient p u *
        harperTwoHeightPrimeCoefficient p v =
      Real.cos (u * Real.log (p : Real)) *
        Real.cos (v * Real.log (p : Real)) * (p : Real)⁻¹ := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt hpR.le
  unfold harperTwoHeightPrimeCoefficient
  field_simp [(Real.sqrt_pos.2 hpR).ne']
  rw [hsqrtSq]
  ring

/-- Removing the two-height bias changes one prime covariance by only
`O(p^{-2})`. -/
theorem abs_harperTwoHeightPrimeCoordinateCovariance_sub_cosine_le
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p)
    (t s u v : Real) :
    |harperTwoHeightCenteredSignVariance p hp t s *
          harperTwoHeightPrimeCoefficient p u *
          harperTwoHeightPrimeCoefficient p v -
        Real.cos (u * Real.log (p : Real)) *
          Real.cos (v * Real.log (p : Real)) * (p : Real)⁻¹| ≤
      256 * (p : Real)⁻¹ ^ (2 : Nat) := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  rw [harperTwoHeightCenteredSignVariance_eq_one_sub_sq, mul_assoc,
    harperTwoHeightPrimeCoefficient_mul hp.pos]
  let q := harperTwoHeightTiltBias p t s
  let c := Real.cos (u * Real.log (p : Real)) *
    Real.cos (v * Real.log (p : Real))
  have hc : |c| ≤ 1 := by
    dsimp [c]
    rw [abs_mul]
    calc
      |Real.cos (u * Real.log (p : Real))| *
          |Real.cos (v * Real.log (p : Real))| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hq := harperTwoHeightTiltBias_sq_le_twoFiftySix_inv
    hp hp16 t s
  have hq0 : 0 ≤ q ^ (2 : Nat) := sq_nonneg _
  have hinv0 : 0 ≤ (p : Real)⁻¹ := by positivity
  change |(1 - q ^ (2 : Nat)) * (c * (p : Real)⁻¹) -
      c * (p : Real)⁻¹| ≤ _
  rw [show (1 - q ^ (2 : Nat)) * (c * (p : Real)⁻¹) -
      c * (p : Real)⁻¹ = -(q ^ (2 : Nat) * c * (p : Real)⁻¹) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg hq0,
    abs_of_pos (inv_pos.mpr hpR)]
  calc
    q ^ (2 : Nat) * |c| * (p : Real)⁻¹ ≤
        (256 * (p : Real)⁻¹) * 1 * (p : Real)⁻¹ := by gcongr
    _ = 256 * (p : Real)⁻¹ ^ (2 : Nat) := by ring

/-- The exact block covariance differs from the bare cosine-product sum by
the scheduled inverse-square mass only. -/
theorem abs_harperTwoHeightBlockCoordinateCovariance_sub_cosineSum_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) (t s u v : Real) :
    |harperTwoHeightBlockCoordinateCovariance y S t s u v -
        ∑ p ∈ S,
          Real.cos (u * Real.log (p.1 : Real)) *
            Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹| ≤
      256 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold harperTwoHeightBlockCoordinateCovariance
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperTwoHeightCenteredSignVariance p.1
              (Nat.prime_of_mem_primesBelow p.property) t s *
            harperTwoHeightPrimeCoefficient p.1 u *
            harperTwoHeightPrimeCoefficient p.1 v -
          Real.cos (u * Real.log (p.1 : Real)) *
            Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹)| ≤
        ∑ p ∈ S,
          |harperTwoHeightCenteredSignVariance p.1
                (Nat.prime_of_mem_primesBelow p.property) t s *
              harperTwoHeightPrimeCoefficient p.1 u *
              harperTwoHeightPrimeCoefficient p.1 v -
            Real.cos (u * Real.log (p.1 : Real)) *
              Real.cos (v * Real.log (p.1 : Real)) *
                (p.1 : Real)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 256 * (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      exact Finset.sum_le_sum fun p hpS ↦
        abs_harperTwoHeightPrimeCoordinateCovariance_sub_cosine_le
          (Nat.prime_of_mem_primesBelow p.property) (h16 p hpS) t s u v
    _ = 256 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      rw [Finset.mul_sum]

theorem cosine_mul_cosine_eq_half_difference_add_sum
    (u v L : Real) :
    Real.cos (u * L) * Real.cos (v * L) =
      (1 / 2 : Real) *
        (Real.cos ((u - v) * L) + Real.cos ((u + v) * L)) := by
  rw [show (u - v) * L = u * L - v * L by ring,
    show (u + v) * L = u * L + v * L by ring]
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Exact product-to-sum decomposition on a scheduled block. -/
theorem sum_scheduled_cosine_mul_cosine_eq
    (y j : Nat) (u v : Real) :
    (∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
        Real.cos (u * Real.log (p.1 : Real)) *
          Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹) =
      (1 / 2 : Real) *
        (Problem520.harperScheduledOscillationMass y j (u - v) +
          Problem520.harperScheduledOscillationMass y j (u + v)) := by
  unfold Problem520.harperScheduledOscillationMass
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [cosine_mul_cosine_eq_half_difference_add_sum]
  ring

/-- Scheduled covariance is the half-sum of the difference and sum frequency
kernels, up to a summable inverse-square correction. -/
theorem abs_harperTwoHeightScheduledCoordinateCovariance_sub_kernels_le
    (y j : Nat) (t s u v : Real) :
    |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u v -
        (1 / 2 : Real) *
          (Problem520.harperScheduledOscillationMass y j (u - v) +
            Problem520.harperScheduledOscillationMass y j (u + v))| ≤
      256 * Problem520.harperScheduledSquareMass y j := by
  rw [← sum_scheduled_cosine_mul_cosine_eq]
  simpa only [Problem520.harperScheduledSquareMass] using!
    abs_harperTwoHeightBlockCoordinateCovariance_sub_cosineSum_le
      y (Problem520.harperScheduledPrimeBlock y j)
      (fun p hpS ↦ Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock
        hpS) t s u v

/-- The explicit output of the strong-PNT oscillatory estimate on scheduled
block `j`. -/
noncomputable def harperScheduledRawOscillationEnvelope
    (c C : Real) (j : Nat) (tau : Real) : Real :=
  (2 / |tau| +
      2 * Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j + 1)) +
      Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j + 1)) *
        (1 + |tau|) *
        Real.log ((Problem520.harperBlockEndpoint (j + 1) : Real) /
          Problem520.harperBlockEndpoint j)) *
    Problem520.invLog (Problem520.harperBlockEndpoint j)

@[simp] theorem harperScheduledOscillationMass_zero
    (y j : Nat) :
    Problem520.harperScheduledOscillationMass y j 0 =
      Problem520.harperScheduledReciprocalMass y j := by
  unfold Problem520.harperScheduledOscillationMass
    Problem520.harperScheduledReciprocalMass
  apply Finset.sum_congr rfl
  intro p hpS
  simp

/-- Diagonal specialization of the exact covariance arithmetic. -/
theorem abs_harperTwoHeightScheduledCoordinateVariance_sub_main_le
    (y j : Nat) (t s u : Real) :
    |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u u -
        (1 / 2 : Real) *
          (Problem520.harperScheduledReciprocalMass y j +
            Problem520.harperScheduledOscillationMass y j (2 * u))| ≤
      256 * Problem520.harperScheduledSquareMass y j := by
  have h :=
    abs_harperTwoHeightScheduledCoordinateCovariance_sub_kernels_le
      y j t s u u
  rw [sub_self, harperScheduledOscillationMass_zero,
    show u + u = 2 * u by ring] at h
  exact h

/-- The sharper variance window needed by the universal finite Gaussian
ballot estimate.  Both exact joint-tilt marginal variances converge uniformly
to `(log 2)/2`, hence eventually lie between `1/3` and `3/8`. -/
theorem exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths :
    ∃ J : Nat, ∀ j : Nat, J ≤ j → ∀ y : Nat,
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            ∀ u ∈ harperLowerVerticalBand,
              (1 / 3 : Real) <
                  harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u ∧
                harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u <
                  (3 / 8 : Real) := by
  obtain ⟨Jmass, hmass⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : Real) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    Problem520.exists_harperScheduledCentralBandOscillation_le_milli
  obtain ⟨c, hc, C, hC, Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      Filter.atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hsquareEventually : ∀ᶠ j : Nat in Filter.atTop,
      Problem520.harperScheduledSquareEnvelope j <
        (1 / 256000 : Real) :=
    (tendsto_order.mp hsquareTendsto).2 _ (by norm_num)
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  refine ⟨max Jmass (max (Josc + 1) (max Jerr Jsquare)), ?_⟩
  intro j hj y hy t ht s hs u hu
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + 1 ≤ j := by omega
  have hjerr : Jerr ≤ j := by omega
  have hjsquare : Jsquare ≤ j := by omega
  have huBand : (1 / 3 : Real) ≤ u ∧ u ≤ 1 / 2 := hu
  have hu0 : 0 ≤ u := by linarith [huBand.1]
  have huabs : |u| = u := abs_of_nonneg hu0
  have huLower : (1 / 2 : Real) ^ (1 + 1) < |u| := by
    rw [huabs]
    norm_num
    linarith [huBand.1]
  have huUpper : |u| ≤ (1 / 2 : Real) ^ (1 : Nat) := by
    rw [huabs]
    norm_num
    exact huBand.2
  have hmassj := hmass j hjmass y hy
  change |Problem520.harperScheduledReciprocalMass y j - Real.log 2| <
    (1 / 1000 : Real) at hmassj
  have hoscj := hosc 1 j y hjosc hy u huLower huUpper
  have hsquarej : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hjerr y hy).2.2
  have hsquareSmall :
      256 * Problem520.harperScheduledSquareMass y j <
        (1 / 1000 : Real) := by
    have hsquare0 : 0 ≤ Problem520.harperScheduledSquareMass y j := by
      unfold Problem520.harperScheduledSquareMass
      positivity
    have hsmall := hsquare j hjsquare
    nlinarith
  have happrox :=
    abs_harperTwoHeightScheduledCoordinateVariance_sub_main_le
      y j t s u
  have hmassLower := neg_lt_of_abs_lt hmassj
  have hmassUpper := lt_of_abs_lt hmassj
  have hoscBounds := abs_le.mp hoscj
  have happroxBounds := abs_le.mp happrox
  constructor <;>
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem harperScheduledDyadicOscillationEnvelope_le_geometric
    {c C : Real} {d j : Nat} (hdj : d ≤ j) :
    Problem520.harperScheduledDyadicOscillationEnvelope d c C j ≤
      4 * (1 / 2 : Real) ^ (j - d) +
        7 * Problem520.harperScheduledThetaEnvelope c C j := by
  unfold Problem520.harperScheduledDyadicOscillationEnvelope
  exact add_le_add
    (Problem520.harperScheduledDyadicBoundary_le_geometric hdj) le_rfl

end

end Problem1144
end Erdos
