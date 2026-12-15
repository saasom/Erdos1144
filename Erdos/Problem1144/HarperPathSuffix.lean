module

public import Erdos.Problem1144.HarperFiniteCoordinateReplacement

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Prefix/suffix sections of the paired Harper ballot

This module supplies the exact deterministic and product-measure split used
by the overlap-shell argument.  Once a prefix of a paired path is fixed, the
remaining ballot constraints are literally a paired partial-sum corridor
whose barriers are translated by the two exposed prefix sums.
-/

private theorem map_split_Iic_natAdd
    {d m : Nat} (k : Fin m) :
    (Finset.univ.map (Fin.castAddEmb m)) ∪
        ((Finset.Iic k).map (Fin.natAddEmb d)) =
      Finset.Iic (Fin.natAdd d k) := by
  ext q
  refine Fin.addCases ?_ ?_ q
  · intro i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.castAddEmb_apply, Finset.mem_Iic]
    constructor
    · intro _h
      change i.val ≤ d + k.val
      omega
    · intro _h
      exact Or.inl ⟨i, rfl⟩
  · intro i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Finset.mem_Iic]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj, hji⟩)
      · have hval := congrArg Fin.val hj
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · have hval := congrArg Fin.val hji
        simp only [Fin.val_natAdd] at hval
        change d + i.val ≤ d + k.val
        omega
    · intro hi
      right
      refine ⟨i, ?_, rfl⟩
      change d + i.val ≤ d + k.val at hi
      exact Fin.le_iff_val_le_val.mpr (by omega)

private theorem map_Iic_castAdd_general
    {d m : Nat} (k : Fin d) :
    (Finset.Iic k).map (Fin.castAddEmb m) =
      Finset.Iic (Fin.castAdd m k) := by
  ext q
  refine Fin.addCases ?_ ?_ q
  · intro i
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, hj, hji⟩
      have hji' : j = i := by
        apply Fin.ext
        have hval := congrArg Fin.val hji
        simpa only [Fin.val_castAdd] using! hval
      simpa only [hji'] using! hj
    · intro hi
      refine ⟨i, ?_, rfl⟩
      exact_mod_cast hi
  · intro i
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, _hj, hji⟩
      have hval := congrArg Fin.val hji
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · intro hi
      have hval : d + i.val ≤ k.val := by
        exact_mod_cast hi
      omega

/-- Prefix partial sums are unchanged when a suffix is concatenated. -/
theorem harperPathPartialSum_addCases_castAdd
    {d m : Nat} (u : Fin d → Real) (v : Fin m → Real) (k : Fin d) :
    Problem520.harperPathPartialSum (Fin.addCases u v) (Fin.castAdd m k) =
      Problem520.harperPathPartialSum u k := by
  unfold Problem520.harperPathPartialSum
  rw [← map_Iic_castAdd_general k, Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.addCases_left]

/-- Exact partial-sum decomposition after concatenating two finite paths. -/
theorem harperPathPartialSum_addCases_natAdd
    {d m : Nat} (u : Fin d → Real) (v : Fin m → Real) (k : Fin m) :
    Problem520.harperPathPartialSum (Fin.addCases u v) (Fin.natAdd d k) =
      (∑ i, u i) + Problem520.harperPathPartialSum v k := by
  unfold Problem520.harperPathPartialSum
  rw [← map_split_Iic_natAdd k]
  have hdisj : Disjoint
      (Finset.univ.map (Fin.castAddEmb m))
      ((Finset.Iic k).map (Fin.natAddEmb d)) := by
    rw [Finset.disjoint_left]
    intro q hleft hright
    obtain ⟨i, _hi, hiq⟩ := Finset.mem_map.mp hleft
    obtain ⟨j, _hj, hjq⟩ := Finset.mem_map.mp hright
    have hval := congrArg Fin.val (hiq.trans hjq.symm)
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
    Fin.addCases_left, Fin.addCases_right]

theorem harperPairFirstPath_addCases
    {d m : Nat} (u : Fin d → Real × Real) (v : Fin m → Real × Real) :
    harperPairFirstPath (Fin.addCases u v) =
      Fin.addCases (harperPairFirstPath u) (harperPairFirstPath v) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairFirstPath, Fin.addCases_left]
  · intro j
    simp only [harperPairFirstPath, Fin.addCases_right]

theorem harperPairSecondPath_addCases
    {d m : Nat} (u : Fin d → Real × Real) (v : Fin m → Real × Real) :
    harperPairSecondPath (Fin.addCases u v) =
      Fin.addCases (harperPairSecondPath u) (harperPairSecondPath v) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairSecondPath, Fin.addCases_left]
  · intro j
    simp only [harperPairSecondPath, Fin.addCases_right]

/-- The two exposed terminal prefix sums of a paired path. -/
def harperPairedPrefixTerminalSum
    {d : Nat} (u : Fin d → Real × Real) : Real × Real :=
  (∑ i, (u i).1, ∑ i, (u i).2)

/-- Split a paired path into consecutive prefix and suffix vectors. -/
def harperPairFinSplit
    {d m : Nat} (v : Fin (d + m) → Real × Real) :
    (Fin d → Real × Real) × (Fin m → Real × Real) :=
  (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd d j))

theorem harperPairFinSplit_addCases
    {d m : Nat} (v : Fin (d + m) → Real × Real) :
    Fin.addCases (harperPairFinSplit v).1 (harperPairFinSplit v).2 = v := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairFinSplit, Fin.addCases_left]
  · intro j
    simp only [harperPairFinSplit, Fin.addCases_right]

/-- Consecutive splitting preserves an arbitrary finite product of paired
probability laws. -/
theorem measurePreserving_harperPairFinSplit
    (d m : Nat) (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)] :
    MeasurePreserving (harperPairFinSplit (d := d) (m := m))
      (Measure.pi M)
      ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
        (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))) := by
  let E : (Fin d ⊕ Fin m → Real × Real) ≃ᵐ
      (Fin (d + m) → Real × Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (d + m) ↦ Real × Real)
      (finSumFinEquiv (m := d) (n := m))
  have hcongr := measurePreserving_piCongrLeft M
    (finSumFinEquiv (m := d) (n := m))
  have hsum := measurePreserving_sumPiEquivProdPi
    (fun sigma : Fin d ⊕ Fin m ↦ M (finSumFinEquiv sigma))
  exact hsum.comp (hcongr.symm E)

theorem measurable_finAddCases_pair (d m : Nat) :
    Measurable
      (fun z : (Fin d → Real × Real) × (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases
    (motive := fun i ↦ Measurable
      (fun z : (Fin d → Real × Real) × (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real) i))
    ?_ ?_ i
  · intro j
    simpa only [Fin.addCases_left] using!
      (measurable_pi_apply j).comp measurable_fst
  · intro j
    simpa only [Fin.addCases_right] using!
      (measurable_pi_apply j).comp measurable_snd

/-- Exact transport of a measurable path event to prefix/suffix product
coordinates. -/
theorem pi_real_eq_prefixSuffix_prod_real
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (d + m) → Real × Real)) (hA : MeasurableSet A) :
    (Measure.pi M).real A =
      ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
        (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))).real
          ((fun z : (Fin d → Real × Real) ×
              (Fin m → Real × Real) ↦
                Fin.addCases z.1 z.2) ⁻¹' A) := by
  let split := harperPairFinSplit (d := d) (m := m)
  let join := fun z : (Fin d → Real × Real) ×
      (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)
  let B := join ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage (measurable_finAddCases_pair d m)
  have hsplit := measurePreserving_harperPairFinSplit d m M
  have hpre : split ⁻¹' B = A := by
    ext v
    simp only [split, B, join, Set.mem_preimage]
    rw [harperPairFinSplit_addCases]
  have hmap := map_measureReal_apply (μ := Measure.pi M)
    hsplit.measurable hB
  rw [hsplit.map_eq] at hmap
  change
    ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))).real B =
        (Measure.pi M).real (split ⁻¹' B) at hmap
  rw [hpre] at hmap
  simpa only [B, join] using! hmap.symm

/-- Refined prefix/suffix Fubini bound.  If a full event forces its exposed
prefix into `E` and every suffix fiber above `E` has mass at most `C`, then
the full product mass is at most `P(prefix in E) * C`. -/
theorem pi_real_le_prefixEvent_mul_of_suffix_fiberwise
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (d + m) → Real × Real)) (hA : MeasurableSet A)
    (E : Set (Fin d → Real × Real)) (hE : MeasurableSet E)
    (C : Real)
    (hprefix : ∀ u : Fin d → Real × Real,
      ∀ v : Fin m → Real × Real, Fin.addCases u v ∈ A → u ∈ E)
    (hfiber : ∀ u ∈ E,
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))).real
        {v | Fin.addCases u v ∈ A} ≤ C) :
    (Measure.pi M).real A ≤
      (Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).real E * C := by
  let R : Measure (Fin d → Real × Real) :=
    Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))
  let mu : Measure (Fin m → Real × Real) :=
    Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))
  let B : Set ((Fin d → Real × Real) ×
      (Fin m → Real × Real)) :=
    (fun z ↦ (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)) ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage (measurable_finAddCases_pair d m)
  have hBint : Integrable (B.indicator
      (1 : ((Fin d → Real × Real) ×
        (Fin m → Real × Real)) → Real)) (R.prod mu) :=
    (integrable_const (1 : Real)).indicator hB
  have hrepr : (R.prod mu).real B =
      ∫ u, (mu.real (Prod.mk u ⁻¹' B)) ∂ R := by
    rw [← integral_indicator_one (μ := R.prod mu) hB,
      integral_prod _ hBint]
    apply integral_congr_ae
    exact ae_of_all R fun u ↦ by
      change (∫ v, B.indicator
          (1 : ((Fin d → Real × Real) ×
            (Fin m → Real × Real)) → Real) (u, v) ∂mu) =
        mu.real (Prod.mk u ⁻¹' B)
      rw [← integral_indicator_one (μ := mu) (measurable_prodMk_left hB)]
      rfl
  have hsourceIntegrable : Integrable
      (fun u ↦ mu.real (Prod.mk u ⁻¹' B)) R :=
    Measure.integrable_measure_prodMk_left hB
      (measure_ne_top (R.prod mu) B)
  have htargetIntegrable : Integrable
      (fun u ↦ C * E.indicator (1 : (Fin d → Real × Real) → Real) u) R :=
    ((integrable_const (1 : Real)).indicator hE).const_mul C
  have hpoint (u : Fin d → Real × Real) :
      mu.real (Prod.mk u ⁻¹' B) ≤
        C * E.indicator (1 : (Fin d → Real × Real) → Real) u := by
    by_cases hu : u ∈ E
    · simp only [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
      have hfu := hfiber u hu
      change mu.real (Prod.mk u ⁻¹' B) ≤ C at hfu
      exact hfu
    · simp only [Set.indicator_of_notMem hu, mul_zero]
      have hempty : Prod.mk u ⁻¹' B = ∅ := by
        ext v
        constructor
        · intro hv
          exact False.elim (hu (hprefix u v hv))
        · intro hv
          exact False.elim hv
      rw [hempty, measureReal_empty]
  have htransport := pi_real_eq_prefixSuffix_prod_real M A hA
  rw [htransport, hrepr]
  calc
    (∫ u, (mu.real (Prod.mk u ⁻¹' B)) ∂ R) ≤
        ∫ u, (C * E.indicator
          (1 : (Fin d → Real × Real) → Real) u) ∂ R := by
      exact integral_mono hsourceIntegrable htargetIntegrable hpoint
    _ = C * R.real E := by
      rw [integral_const_mul, integral_indicator_one hE]
    _ = R.real E * C := by ring

/-- Common lower suffix barrier obtained by translating separately by the
two exposed prefix sums and then taking the weaker of the two constraints. -/
def harperPairedSuffixLower
    {d m : Nat} (lower : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (k : Fin m) : Real :=
  min
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)

/-- Common upper suffix barrier obtained by translating separately by the
two exposed prefix sums and then taking the weaker of the two constraints. -/
def harperPairedSuffixUpper
    {d m : Nat} (upper : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (k : Fin m) : Real :=
  max
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)

/-- Fixing a paired prefix turns every admissible full continuation into the
literal translated suffix corridor.  No probabilistic argument enters this
step. -/
theorem mem_harperPairedSuffixBarrier_of_addCases_mem
    {d m : Nat} (lower upper : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈
      harperPairedPartialSumBarrierSet lower upper) :
    v ∈ harperPairedPartialSumBarrierSet
      (harperPairedSuffixLower lower u)
      (harperPairedSuffixUpper upper u) := by
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet lower upper at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet lower upper at hsecond
  rw [harperPairFirstPath_addCases] at hfirst
  rw [harperPairSecondPath_addCases] at hsecond
  rw [Problem520.mem_harperPartialSumBarrierSet] at hfirst hsecond
  change
    harperPairFirstPath v ∈ Problem520.harperPartialSumBarrierSet
        (harperPairedSuffixLower lower u)
        (harperPairedSuffixUpper upper u) ∧
      harperPairSecondPath v ∈ Problem520.harperPartialSumBarrierSet
        (harperPairedSuffixLower lower u)
        (harperPairedSuffixUpper upper u)
  rw [Problem520.mem_harperPartialSumBarrierSet,
    Problem520.mem_harperPartialSumBarrierSet]
  constructor
  · intro k
    have hf := hfirst (Fin.natAdd d k)
    have hsum := harperPathPartialSum_addCases_natAdd
      (harperPairFirstPath u) (harperPairFirstPath v) k
    rw [hsum] at hf
    constructor
    · exact (min_le_left _ _).trans (by
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairFirstPath] at hf ⊢
        linarith [hf.1])
    · exact (by
        apply le_max_of_le_left
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairFirstPath] at hf ⊢
        linarith [hf.2])
  · intro k
    have hs := hsecond (Fin.natAdd d k)
    have hsum := harperPathPartialSum_addCases_natAdd
      (harperPairSecondPath u) (harperPairSecondPath v) k
    rw [hsum] at hs
    constructor
    · exact (min_le_right _ _).trans (by
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairSecondPath] at hs ⊢
        linarith [hs.1])
    · exact (by
        apply le_max_of_le_right
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairSecondPath] at hs ⊢
        linarith [hs.2])

/-- Every extendable nonempty prefix of the final logarithmic ballot has both
terminal sums in the coarse interval `[-64d, 1]`. -/
theorem harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m))) :
    -64 * (d : Real) ≤ (harperPairedPrefixTerminalSum u).1 ∧
      (harperPairedPrefixTerminalSum u).1 ≤ 1 ∧
      -64 * (d : Real) ≤ (harperPairedPrefixTerminalSum u).2 ∧
      (harperPairedPrefixTerminalSum u).2 ≤ 1 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let fullLast : Fin (d + m) := Fin.castAdd m last
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hsecond
  rw [harperPairFirstPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hfirst
  rw [harperPairSecondPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hsecond
  have hf := hfirst fullLast
  have hs := hsecond fullLast
  have hsumFirst := harperPathPartialSum_addCases_castAdd
    (harperPairFirstPath u) (harperPairFirstPath v) last
  have hsumSecond := harperPathPartialSum_addCases_castAdd
    (harperPairSecondPath u) (harperPairSecondPath v) last
  change Problem520.harperPathPartialSum
      (Fin.addCases (harperPairFirstPath u) (harperPairFirstPath v))
        fullLast = _ at hsumFirst
  change Problem520.harperPathPartialSum
      (Fin.addCases (harperPairSecondPath u) (harperPairSecondPath v))
        fullLast = _ at hsumSecond
  rw [hsumFirst] at hf
  rw [hsumSecond] at hs
  have hIic : Finset.Iic last = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    apply Fin.le_iff_val_le_val.mpr
    dsimp only [last]
    omega
  unfold Problem520.harperPathPartialSum at hf hs
  rw [hIic] at hf hs
  have hlower := le_max_right
    (harperScheduledAutomaticLowerBarrier start (d + m) fullLast)
    (-64 * ((fullLast.val + 1 : Nat) : Real))
  have hfullLastVal : fullLast.val + 1 = d := by
    dsimp only [fullLast, last]
    simp only [Fin.val_castAdd]
    omega
  have hupper := harper1144LogBallotUpperBarrier_le_one (d + m) fullLast
  dsimp only [harperPairedPrefixTerminalSum, harperPairFirstPath,
    harperPairSecondPath]
  rw [hfullLastVal] at hlower
  simp only [harper1144LogBallotLowerBarrier] at hf hs
  rw [hfullLastVal] at hf hs
  simp only [harperPairFirstPath, harperPairSecondPath] at hf hs
  exact ⟨hlower.trans hf.1, hf.2.trans hupper,
    hlower.trans hs.1, hs.2.trans hupper⟩

/-- On an extendable prefix of length `d`, every translated suffix upper
barrier is at most `64d`. -/
theorem harperPairedSuffixUpper_logBallot_le
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    harperPairedSuffixUpper (harper1144LogBallotUpperBarrier (d + m)) u k ≤
      64 * (d : Real) := by
  have hb := harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    hd u v hfull
  dsimp only [harperPairedPrefixTerminalSum] at hb
  have helapsedNat : 2 ≤ d + k.val + 1 := by omega
  have helapsed : (2 : Real) ≤ ((d + k.val + 1 : Nat) : Real) := by
    exact_mod_cast helapsedNat
  have hlog : Real.log 2 ≤ Real.log ((d + k.val + 1 : Nat) : Real) :=
    Real.log_le_log (by norm_num) helapsed
  have hupperZero :
      harper1144LogBallotUpperBarrier (d + m) (Fin.natAdd d k) ≤ 0 := by
    unfold harper1144LogBallotUpperBarrier
    simp only [Fin.val_natAdd]
    nlinarith [Real.log_two_gt_d9]
  unfold harperPairedSuffixUpper
  apply max_le
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.1]
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.2.1]

/-- Pointwise form of the translated suffix lower bound.  At suffix time
`k`, the automatic full-path guard has only descended to
`-64(d+k+1)`, and each exposed prefix endpoint is at most one.  Retaining
this elapsed-time dependence is what keeps the natural post-coherence
shifted-lattice cells inside their moderate boxes. -/
theorem neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    -64 * ((d + k.val + 1 : Nat) : Real) - 1 ≤
      harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u k := by
  have hb := harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    hd u v hfull
  dsimp only [harperPairedPrefixTerminalSum] at hb
  have hlower :
      -64 * ((d + k.val + 1 : Nat) : Real) ≤
        harper1144LogBallotLowerBarrier start (d + m)
          (Fin.natAdd d k) := by
    exact le_max_right _ _
  unfold harperPairedSuffixLower
  apply le_min
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.1]
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.2.2]

/-! ## Replacement with a cutoff scale larger than the suffix length -/

/-! ## The exact logarithmic suffix bound -/

/-- The paired event consisting of exactly the first `d` constraints of a
full logarithmic path of length `d+m`. -/
def harperPairedLogBallotPrefixSet
    (start d m : Nat) : Set (Fin d → Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
      (Fin.castAdd m k))
    (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
      (Fin.castAdd m k))

theorem harperScheduledAutomaticLowerBarrier_castAdd
    (start d m : Nat) (k : Fin d) :
    harperScheduledAutomaticLowerBarrier start (d + m) (Fin.castAdd m k) =
      harperScheduledAutomaticLowerBarrier start d k := by
  unfold harperScheduledAutomaticLowerBarrier
    Problem520.harperCumulativeCellWidth
  have hmoderate :
      (∑ i ∈ Finset.Iic (Fin.castAdd m k),
          Problem520.harperScheduledModerateRadius start (d + m) i) =
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start d i := by
    rw [← map_Iic_castAdd_general k, Finset.sum_map]
    rfl
  have hwidth :
      (∑ i ∈ Finset.Iic (Fin.castAdd m k),
          Problem520.harperScheduledRelativeCellWidth start (d + m) i) =
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledRelativeCellWidth start d i := by
    rw [← map_Iic_castAdd_general k, Finset.sum_map]
    rfl
  rw [hmoderate, hwidth]

theorem harper1144LogBallotLowerBarrier_castAdd
    (start d m : Nat) (k : Fin d) :
    harper1144LogBallotLowerBarrier start (d + m) (Fin.castAdd m k) =
      harper1144LogBallotLowerBarrier start d k := by
  unfold harper1144LogBallotLowerBarrier
  rw [harperScheduledAutomaticLowerBarrier_castAdd]
  rfl

theorem harperPairedLogBallotPrefixSet_eq
    (start d m : Nat) :
    harperPairedLogBallotPrefixSet start d m =
      harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d) := by
  unfold harperPairedLogBallotPrefixSet
  congr 1
  · funext k
    exact harper1144LogBallotLowerBarrier_castAdd start d m k

theorem measurableSet_harperPairedLogBallotPrefixSet
    (start d m : Nat) :
    MeasurableSet (harperPairedLogBallotPrefixSet start d m) := by
  exact measurableSet_harperPairedPartialSumBarrierSet _ _

theorem mem_harperPairedLogBallotPrefixSet_of_addCases_mem
    {start d m : Nat} (u : Fin d → Real × Real)
    (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m))) :
    u ∈ harperPairedLogBallotPrefixSet start d m := by
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hsecond
  rw [harperPairFirstPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hfirst
  rw [harperPairSecondPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hsecond
  change
    harperPairFirstPath u ∈ Problem520.harperPartialSumBarrierSet
        (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
          (Fin.castAdd m k))
        (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
          (Fin.castAdd m k)) ∧
      harperPairSecondPath u ∈ Problem520.harperPartialSumBarrierSet
        (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
          (Fin.castAdd m k))
        (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
          (Fin.castAdd m k))
  rw [Problem520.mem_harperPartialSumBarrierSet,
    Problem520.mem_harperPartialSumBarrierSet]
  constructor
  · intro k
    have hk := hfirst (Fin.castAdd m k)
    rw [harperPathPartialSum_addCases_castAdd] at hk
    exact hk
  · intro k
    have hk := hsecond (Fin.castAdd m k)
    rw [harperPathPartialSum_addCases_castAdd] at hk
    exact hk

end
end Problem1144
end Erdos
