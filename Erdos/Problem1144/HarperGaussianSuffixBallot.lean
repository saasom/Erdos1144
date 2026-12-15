module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Erdos.Problem1144.HarperShiftedLatticeSuffix

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# A naturally coherent Gaussian suffix ballot

The translated suffix corridor has upper height `O(d)` after a common prefix
of length `d`.  Its elapsed-time lower guard controls every coordinate of the
first Gaussian path.  Geometrically decaying regression coefficients then
produce only an `O(d)` conditional drift.  Dropping the lower barriers after
this deterministic use reduces the correlated pair to a product of two
ordinary upper-ballot events and gives the required `O((d+1)^2/m)` cost.
-/

/-- The one-unit relaxed suffix guard bounds each increment at its elapsed
time scale. -/
theorem abs_coordinate_le_of_relaxed_suffix_partialSum_guard
    {d n : Nat} (omega : Fin n → Real)
    (hlower : ∀ k : Fin n,
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 64 * (d : Real) + 2)
    (i : Fin n) :
    |omega i| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
  have habsSum (k : Fin n) :
      |Problem520.harperPathPartialSum omega k| ≤
        64 * ((d + k.val + 1 : Nat) : Real) + 3 := by
    rw [abs_le]
    constructor
    · linarith [hlower k]
    · have hdleNat : d ≤ d + k.val + 1 := by omega
      have hdle : (d : Real) ≤ ((d + k.val + 1 : Nat) : Real) := by
        exact_mod_cast hdleNat
      linarith [hupper k]
  by_cases hi : i.val = 0
  · have hset : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hji
        apply Fin.eq_of_val_eq
        have hj0 : j.val = 0 := by omega
        exact hj0.trans hi.symm
      · rintro rfl
        exact le_rfl
    have hiBound := habsSum i
    unfold Problem520.harperPathPartialSum at hiBound
    rw [hset, Finset.sum_singleton] at hiBound
    nlinarith
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hset : Finset.Iic i = insert i (Finset.Iic p) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          change j.val ≤ p.val
          dsimp only [p]
          have hne : j.val ≠ i.val := by
            intro heq
            exact hji (Fin.eq_of_val_eq heq)
          omega
      · rintro (rfl | hj)
        · exact le_rfl
        · exact hj.trans (by
            change p.val ≤ i.val
            dsimp only [p]
            omega)
    have hinot : i ∉ Finset.Iic p := by
      simp only [Finset.mem_Iic]
      change ¬ i.val ≤ p.val
      dsimp only [p]
      omega
    have hsplit :
        Problem520.harperPathPartialSum omega i =
          omega i + Problem520.harperPathPartialSum omega p := by
      unfold Problem520.harperPathPartialSum
      rw [hset, Finset.sum_insert hinot]
    have hcoord : omega i =
        Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p := by
      linarith
    rw [hcoord]
    calc
      |Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p| ≤
          |Problem520.harperPathPartialSum omega i| +
            |Problem520.harperPathPartialSum omega p| := abs_sub _ _
      _ ≤ (64 * ((d + i.val + 1 : Nat) : Real) + 3) +
          (64 * ((d + p.val + 1 : Nat) : Real) + 3) := by
        exact add_le_add (habsSum i) (habsSum p)
      _ ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
        have hp : d + p.val + 1 ≤ d + i.val + 1 := by
          dsimp only [p]
          omega
        exact_mod_cast (show
          (64 * (d + i.val + 1) + 3) +
              (64 * (d + p.val + 1) + 3) ≤
            128 * (d + i.val + 1) + 6 by omega)

/-- The elapsed-time coordinate envelope and geometric regression decay give
an `O(d)` bound for every partial conditional drift. -/
theorem abs_partialSum_mul_le_of_relaxed_suffix_guard
    {d n : Nat} (lambda omega : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hlower : ∀ k : Fin n,
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 64 * (d : Real) + 2)
    (k : Fin n) :
    |Problem520.harperPathPartialSum (fun i ↦ lambda i * omega i) k| ≤
      536 * L * ((d + 1 : Nat) : Real) := by
  unfold Problem520.harperPathPartialSum
  calc
    |∑ i ∈ Finset.Iic k, lambda i * omega i| ≤
        ∑ i ∈ Finset.Iic k, |lambda i * omega i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Iic k,
        (134 * L * ((d + 1 : Nat) : Real)) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val) := by
      gcongr with i hi
      rw [abs_mul]
      have homega := abs_coordinate_le_of_relaxed_suffix_partialSum_guard
        omega hlower hupper i
      have hpow : 0 ≤ (1 / 2 : Real) ^ i.val := by positivity
      have hdOne : (1 : Real) ≤ ((d + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 ≤ d + 1 by omega)
      have hiOne : (1 : Real) ≤ ((i.val + 1 : Nat) : Real) := by
        exact_mod_cast (show 1 ≤ i.val + 1 by omega)
      have helapsed :
          ((d + i.val + 1 : Nat) : Real) ≤
            ((d + 1 : Nat) : Real) * ((i.val + 1 : Nat) : Real) := by
        exact_mod_cast (show d + i.val + 1 ≤ (d + 1) * (i.val + 1) by
          nlinarith)
      have hcoord :
          128 * ((d + i.val + 1 : Nat) : Real) + 6 ≤
            134 * ((d + 1 : Nat) : Real) *
              ((i.val + 1 : Nat) : Real) := by
        nlinarith
      calc
        |lambda i| * |omega i| ≤
            (L * (1 / 2 : Real) ^ i.val) *
              (128 * ((d + i.val + 1 : Nat) : Real) + 6) := by
          exact mul_le_mul (hlambda i) homega (abs_nonneg _)
            (mul_nonneg hL hpow)
        _ ≤ (L * (1 / 2 : Real) ^ i.val) *
              (134 * ((d + 1 : Nat) : Real) *
                ((i.val + 1 : Nat) : Real)) := by
          exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg hL hpow)
        _ = (134 * L * ((d + 1 : Nat) : Real)) *
            (((i.val + 1 : Nat) : Real) *
              (1 / 2 : Real) ^ i.val) := by ring
    _ = (134 * L * ((d + 1 : Nat) : Real)) *
        (∑ i ∈ Finset.range (k.val + 1),
          (((i + 1 : Nat) : Real) * (1 / 2 : Real) ^ i)) := by
      rw [Finset.mul_sum]
      change Problem520.harperPathPartialSum
          (fun i : Fin n ↦
            (134 * L * ((d + 1 : Nat) : Real)) *
              ((((i.val + 1 : Nat) : Real)) *
                (1 / 2 : Real) ^ i.val)) k = _
      rw [Problem520.harperPathPartialSum_eq_sum_prefix]
      change (∑ i : Fin (k.val + 1),
        (134 * L * ((d + 1 : Nat) : Real)) *
          ((((i.val + 1 : Nat) : Real)) *
            (1 / 2 : Real) ^ i.val)) = _
      exact Fin.sum_univ_eq_sum_range
        (fun i : Nat ↦
          (134 * L * ((d + 1 : Nat) : Real)) *
            ((((i + 1 : Nat) : Real)) * (1 / 2 : Real) ^ i))
        (k.val + 1)
    _ ≤ (134 * L * ((d + 1 : Nat) : Real)) * 4 := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_succ_mul_half_pow_le_four (k.val + 1))
        (mul_nonneg (mul_nonneg (by positivity) hL) (by positivity))
    _ = 536 * L * ((d + 1 : Nat) : Real) := by ring

/-- The relaxed scalar suffix corridor. -/
def harperRelaxedSuffixGuardPathEvent
    (d n : Nat) : Set (Fin n → Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k ↦ -64 * ((d + k.val + 1 : Nat) : Real) - 3)
    (fun _ ↦ 64 * (d : Real) + 2)

theorem measurableSet_harperRelaxedSuffixGuardPathEvent (d n : Nat) :
    MeasurableSet (harperRelaxedSuffixGuardPathEvent d n) := by
  exact Problem520.measurableSet_harperPartialSumBarrierSet _ _

/-- On the relaxed suffix guard, triangular regression is contained in two
independent upper-ballot events with heights `O(d)`. -/
theorem preimage_regression_relaxedSuffixGuard_subset_survival_product
    {d n : Nat} (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val) :
    harperGaussianRegressionMap lambda ⁻¹'
        (harperRelaxedSuffixGuardPathEvent d n ×ˢ
          harperRelaxedSuffixGuardPathEvent d n) ⊆
      Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2) ×ˢ
        Problem520.gaussianWalkSurvivalSet n
          (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real)) := by
  intro z hz
  have hx : z.1 ∈ harperRelaxedSuffixGuardPathEvent d n := hz.1
  have hy : (fun i ↦ lambda i * z.1 i + z.2 i) ∈
      harperRelaxedSuffixGuardPathEvent d n := hz.2
  constructor
  · change Problem520.gaussianWalkSurvives n (64 * (d : Real) + 2) z.1
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
    intro k
    exact (Problem520.mem_harperPartialSumBarrierSet.mp hx k).2
  · change Problem520.gaussianWalkSurvives n
      (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real)) z.2
    rw [gaussianWalkSurvives_iff_harperPathPartialSum_le]
    intro k
    have hxlower : ∀ j : Fin n,
        -64 * ((d + j.val + 1 : Nat) : Real) - 3 ≤
          Problem520.harperPathPartialSum z.1 j := fun j ↦
      (Problem520.mem_harperPartialSumBarrierSet.mp hx j).1
    have hxupper : ∀ j : Fin n,
        Problem520.harperPathPartialSum z.1 j ≤ 64 * (d : Real) + 2 :=
      fun j ↦ (Problem520.mem_harperPartialSumBarrierSet.mp hx j).2
    have hyupper :=
      (Problem520.mem_harperPartialSumBarrierSet.mp hy k).2
    have hdrift := abs_partialSum_mul_le_of_relaxed_suffix_guard
      lambda z.1 L hL hlambda hxlower hxupper k
    have hsplit :
        Problem520.harperPathPartialSum
            (fun i ↦ lambda i * z.1 i + z.2 i) k =
          Problem520.harperPathPartialSum
              (fun i ↦ lambda i * z.1 i) k +
            Problem520.harperPathPartialSum z.2 k := by
      unfold Problem520.harperPathPartialSum
      rw [Finset.sum_add_distrib]
    rw [hsplit] at hyupper
    have hdriftLower :
        -(536 * L * ((d + 1 : Nat) : Real)) ≤
          Problem520.harperPathPartialSum
            (fun i ↦ lambda i * z.1 i) k := by
      rw [abs_le] at hdrift
      exact hdrift.1
    linarith

/-- A summably correlated Gaussian pair in the relaxed translated suffix
guard pays `O((d+1)^2/n)`, with an explicit constant. -/
theorem harperRegressedGaussianTwoWalk_relaxedSuffixGuard_probability_le
    {d n : Nat} (hn : 0 < n)
    (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |lambda i| ≤ L * (1 / 2 : Real) ^ i.val)
    (hvarianceLower : ∀ i, (1 / 4 : NNReal) ≤ variance i)
    (hvarianceUpper : ∀ i, variance i ≤ (1 / 2 : NNReal))
    (hresidualLower : ∀ i, (1 / 4 : NNReal) ≤ residualVariance i)
    (hresidualUpper : ∀ i, residualVariance i ≤ (1 / 2 : NNReal)) :
    (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda).real
      (harperRelaxedSuffixGuardPathEvent d n ×ˢ
        harperRelaxedSuffixGuardPathEvent d n) ≤
      (4096 * 68 * (536 * L + 68)) *
        (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (n : Real)⁻¹ := by
  let P := Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))
  let Q := Measure.pi
    (fun i : Fin n ↦ gaussianReal 0 (residualVariance i))
  let G := harperRelaxedSuffixGuardPathEvent d n
  let H₁ := Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2)
  let H₂ := Problem520.gaussianWalkSurvivalSet n
    (64 * (d : Real) + 2 + 536 * L * ((d + 1 : Nat) : Real))
  have hGmeas : MeasurableSet G :=
    measurableSet_harperRelaxedSuffixGuardPathEvent d n
  have hpairMeas : MeasurableSet (G ×ˢ G) := hGmeas.prod hGmeas
  have hmap :
      (harperRegressedGaussianTwoWalkMeasure
          variance residualVariance lambda).real (G ×ˢ G) =
        (P.prod Q).real
          (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) := by
    unfold harperRegressedGaussianTwoWalkMeasure
      harperGaussianRegressionSource
    exact map_measureReal_apply
      (measurable_harperGaussianRegressionMap lambda) hpairMeas
  have hsubset :
      harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G) ⊆ H₁ ×ˢ H₂ := by
    simpa only [G, H₁, H₂] using!
      preimage_regression_relaxedSuffixGuard_subset_survival_product
        (d := d) lambda L hL hlambda
  have hx₁ : 0 ≤ 64 * (d : Real) + 2 := by positivity
  have hx₂ :
      0 ≤ 64 * (d : Real) + 2 +
        536 * L * ((d + 1 : Nat) : Real) := by positivity
  have hfirst : P.real H₁ ≤
      (64 * 68 * ((d + 1 : Nat) : Real)) / Real.sqrt (n : Real) := by
    have hbase :=
      Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        n hn variance hx₁ hvarianceLower hvarianceUpper
    have hd0 : 0 ≤ (d : Real) := by positivity
    dsimp only [P, H₁]
    calc
      (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
          (Problem520.gaussianWalkSurvivalSet n (64 * (d : Real) + 2)) ≤
        64 * (64 * (d : Real) + 2 + 2) /
          Real.sqrt (n : Real) := hbase
      _ ≤ (64 * 68 * ((d + 1 : Nat) : Real)) /
          Real.sqrt (n : Real) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        norm_num only [Nat.cast_add, Nat.cast_one]
        nlinarith
  have hsecond : Q.real H₂ ≤
      (64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
        Real.sqrt (n : Real) := by
    have hbase :=
      Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin
        n hn residualVariance hx₂ hresidualLower hresidualUpper
    have hd0 : 0 ≤ (d : Real) := by positivity
    dsimp only [Q, H₂]
    calc
      (Measure.pi
          (fun i : Fin n ↦ gaussianReal 0 (residualVariance i))).real
          (Problem520.gaussianWalkSurvivalSet n
            (64 * (d : Real) + 2 +
              536 * L * ((d + 1 : Nat) : Real))) ≤
        64 *
            (64 * (d : Real) + 2 +
              536 * L * ((d + 1 : Nat) : Real) + 2) /
          Real.sqrt (n : Real) := hbase
      _ ≤ (64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
          Real.sqrt (n : Real) := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        norm_num only [Nat.cast_add, Nat.cast_one]
        nlinarith
  have hproduct : (P.prod Q).real (H₁ ×ˢ H₂) =
      P.real H₁ * Q.real H₂ := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  change (harperRegressedGaussianTwoWalkMeasure
      variance residualVariance lambda).real (G ×ˢ G) ≤ _
  rw [hmap]
  calc
    (P.prod Q).real
        (harperGaussianRegressionMap lambda ⁻¹' (G ×ˢ G)) ≤
      (P.prod Q).real (H₁ ×ˢ H₂) := measureReal_mono hsubset
    _ = P.real H₁ * Q.real H₂ := hproduct
    _ ≤
        ((64 * 68 * ((d + 1 : Nat) : Real)) / Real.sqrt (n : Real)) *
          ((64 * (536 * L + 68) * ((d + 1 : Nat) : Real)) /
            Real.sqrt (n : Real)) :=
      mul_le_mul hfirst hsecond measureReal_nonneg (by positivity)
    _ = (4096 * 68 * (536 * L + 68)) *
        (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (n : Real)⁻¹ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (n : Real)),
        Real.sq_sqrt hnR.le]
      field_simp
      ring

/-- Paired-path form of the coarse relaxed translated suffix guard. -/
def harperPairedRelaxedSuffixGuardPathEvent
    (d n : Nat) : Set (Fin n → Real × Real) :=
  harperPairPathUnzipCLM n ⁻¹'
    (harperRelaxedSuffixGuardPathEvent d n ×ˢ
      harperRelaxedSuffixGuardPathEvent d n)

theorem measurableSet_harperPairedRelaxedSuffixGuardPathEvent (d n : Nat) :
    MeasurableSet (harperPairedRelaxedSuffixGuardPathEvent d n) := by
  exact ((measurableSet_harperRelaxedSuffixGuardPathEvent d n).prod
    (measurableSet_harperRelaxedSuffixGuardPathEvent d n)).preimage
      (harperPairPathUnzipCLM n).measurable

/-- Relaxing an `O(d)` translated suffix corridor by one unit places it in
the coarse paired suffix guard used by the regression estimate. -/
theorem harperPairedRelaxedPartialSumBarrierSet_subset_suffixGuard
    {d n : Nat} (lower upper : Fin n → Real)
    (hlower : ∀ k,
      -64 * ((d + k.val + 1 : Nat) : Real) - 2 ≤ lower k)
    (hupper : ∀ k, upper k ≤ 64 * (d : Real) + 1) :
    harperPairedRelaxedPartialSumBarrierSet lower upper ⊆
      harperPairedRelaxedSuffixGuardPathEvent d n := by
  intro x hx
  have hxPair :
      (fun k ↦ (x k).1) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
        (fun k ↦ (x k).2) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := hx
  change
    (fun k ↦ (x k).1) ∈ harperRelaxedSuffixGuardPathEvent d n ∧
      (fun k ↦ (x k).2) ∈ harperRelaxedSuffixGuardPathEvent d n
  constructor
  · unfold harperRelaxedSuffixGuardPathEvent
    rw [Problem520.mem_harperPartialSumBarrierSet]
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k
    exact ⟨by linarith [hlower k], by linarith [hupper k]⟩
  · unfold harperRelaxedSuffixGuardPathEvent
    rw [Problem520.mem_harperPartialSumBarrierSet]
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k
    exact ⟨by linarith [hlower k], by linarith [hupper k]⟩

/-! ## Scheduled natural-coherence consequence -/

/-- Removing a one-unit cumulative centering drift places a literal suffix
continuation in a one-unit relaxed centered corridor; paths in that corridor
still have the required elapsed-time coordinate envelope. -/
theorem abs_coordinates_le_of_mem_harperPairedRelaxedSuffix_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (x : Fin m → Real × Real)
    (hx : x ∈ harperPairedRelaxedPartialSumBarrierSet
      (harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u)
      (harperPairedSuffixUpper
        (harper1144LogBallotUpperBarrier (d + m)) u))
    (i : Fin m) :
    |(x i).1| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 ∧
      |(x i).2| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 6 := by
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier start (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  have hxPair :
      (fun k ↦ (x k).1) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
        (fun k ↦ (x k).2) ∈ Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := hx
  have hlower (k : Fin m) :
      -64 * ((d + k.val + 1 : Nat) : Real) - 3 ≤ lower k - 1 := by
    linarith
      [neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
        hd u v hfull k]
  have hupper (k : Fin m) :
      upper k + 1 ≤ 64 * (d : Real) + 2 := by
    linarith [harperPairedSuffixUpper_logBallot_le hd u v hfull k]
  constructor
  · apply abs_coordinate_le_of_relaxed_suffix_partialSum_guard
      (fun k ↦ (x k).1)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).2.trans
        (hupper k)
  · apply abs_coordinate_le_of_relaxed_suffix_partialSum_guard
      (fun k ↦ (x k).2)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).2.trans
        (hupper k)

private theorem scheduled_moderate_relaxed_suffix_nat_bound (i : Nat) :
    (4096 * (i + 1) + 272) ^ 2 ≤ 2 ^ (31 + i) := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num
  · have hi2 : 2 ≤ i := by omega
    induction i, hi2 using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
        have hgrowth :
            (4096 * (i + 1 + 1) + 272) ^ 2 ≤
              2 * (4096 * (i + 1) + 272) ^ 2 := by
          nlinarith
        calc
          (4096 * (i + 1 + 1) + 272) ^ 2 ≤
              2 * (4096 * (i + 1) + 272) ^ 2 := hgrowth
          _ ≤ 2 * 2 ^ (31 + i) := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (31 + (i + 1)) := by
            rw [show 31 + (i + 1) = (31 + i) + 1 by omega, pow_succ]
            omega

theorem harperScheduled_relaxedSuffixEnvelope_le_moderateWindow
    {baseStart : Nat} (hstart : 31 ≤ baseStart) (i : Nat) :
    256 * (((i + 1 : Nat) : Real)) + 17 ≤
      (1 / 16 : Real) *
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
  have hnatBase := scheduled_moderate_relaxed_suffix_nat_bound i
  have hexponent : 31 + i ≤ baseStart + i := by omega
  have hnatPow : 2 ^ (31 + i) ≤ 2 ^ (baseStart + i) :=
    Nat.pow_le_pow_right (by norm_num) hexponent
  have hnat : (4096 * (i + 1) + 272) ^ 2 ≤ 2 ^ (baseStart + i) :=
    hnatBase.trans hnatPow
  have hreal :
      ((4096 * (i + 1) + 272 : Nat) : Real) ^ 2 ≤
        ((2 ^ (baseStart + i) : Nat) : Real) := by exact_mod_cast hnat
  have hsqrt :
      (16 : Real) * (256 * (((i + 1 : Nat) : Real)) + 17) ≤
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
    apply Real.le_sqrt_of_sq_le
    convert! hreal using 1; push_cast; ring
  nlinarith

end

end Problem1144
end Erdos
