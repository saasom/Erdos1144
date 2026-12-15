module

public import Erdos.Problem1144.HarperTwoHeightDriftedBlock

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Finite coordinate replacement for two-height ballot paths

The one-block comparison is useful only after it is lifted through the other
independent blocks.  This file begins that lift with the exact Fubini lemma:
a pointwise comparison of all coordinate sections integrates to the same
comparison under an arbitrary outer probability law, with the additive error
paid once.
-/

/-- First scalar path carried by a path of increment pairs. -/
def harperPairFirstPath {n : Nat} (v : Fin n → Real × Real) :
    Fin n → Real := fun k ↦ (v k).1

/-- Second scalar path carried by a path of increment pairs. -/
def harperPairSecondPath {n : Nat} (v : Fin n → Real × Real) :
    Fin n → Real := fun k ↦ (v k).2

/-- The event that both coordinates of a paired-increment path stay in the
same two-sided partial-sum corridor. -/
def harperPairedPartialSumBarrierSet
    {n : Nat} (lower upper : Fin n → Real) :
    Set (Fin n → Real × Real) :=
  harperPairFirstPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper ∩
    harperPairSecondPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper

theorem measurable_harperPairFirstPath {n : Nat} :
    Measurable (harperPairFirstPath (n := n)) := by
  unfold harperPairFirstPath
  fun_prop

theorem measurable_harperPairSecondPath {n : Nat} :
    Measurable (harperPairSecondPath (n := n)) := by
  unfold harperPairSecondPath
  fun_prop

theorem measurableSet_harperPairedPartialSumBarrierSet
    {n : Nat} (lower upper : Fin n → Real) :
    MeasurableSet (harperPairedPartialSumBarrierSet lower upper) := by
  exact
    ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).preimage
      measurable_harperPairFirstPath).inter
    ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).preimage
      measurable_harperPairSecondPath)



/-- Coordinatewise deterministic translation of a paired increment path. -/
def harperPairPathTranslate
    {n : Nat} (d z : Fin n → Real × Real) : Fin n → Real × Real :=
  fun i ↦ harperPairTranslate (d i) (z i)

theorem measurable_harperPairPathTranslate
    {n : Nat} (d : Fin n → Real × Real) :
    Measurable (harperPairPathTranslate d) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_harperPairTranslate (d i)).comp
    (measurable_pi_apply i)

/-- A finite product of translated block laws is the pushforward of the
untranslated product by coordinatewise path translation. -/
theorem map_pi_harperPairPathTranslate
    {n : Nat} (G : Fin n → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (G i)]
    (d : Fin n → Real × Real) :
    Measure.map (harperPairPathTranslate d) (Measure.pi G) =
      Measure.pi (fun i ↦ Measure.map (harperPairTranslate (d i)) (G i)) := by
  simpa only [harperPairPathTranslate] using!
    (Measure.pi_map_pi
      (μ := G)
      (f := fun i ↦ harperPairTranslate (d i))
      (fun i ↦ (measurable_harperPairTranslate (d i)).aemeasurable))

theorem harperPathPartialSum_pairPathTranslate_first
    {n : Nat} (d z : Fin n → Real × Real) (k : Fin n) :
    Problem520.harperPathPartialSum
        (harperPairFirstPath (harperPairPathTranslate d z)) k =
      Problem520.harperPathPartialSum (harperPairFirstPath z) k +
        ∑ i ∈ Finset.Iic k, (d i).1 := by
  unfold Problem520.harperPathPartialSum harperPairFirstPath
    harperPairPathTranslate harperPairTranslate
  rw [← Finset.sum_add_distrib]

theorem harperPathPartialSum_pairPathTranslate_second
    {n : Nat} (d z : Fin n → Real × Real) (k : Fin n) :
    Problem520.harperPathPartialSum
        (harperPairSecondPath (harperPairPathTranslate d z)) k =
      Problem520.harperPathPartialSum (harperPairSecondPath z) k +
        ∑ i ∈ Finset.Iic k, (d i).2 := by
  unfold Problem520.harperPathPartialSum harperPairSecondPath
    harperPairPathTranslate harperPairTranslate
  rw [← Finset.sum_add_distrib]

/-- If both cumulative deterministic drifts are bounded by `D`, removing the
drift enlarges each side of the paired path corridor by at most `D`. -/
theorem preimage_harperPairPathTranslate_pairedBarrier_subset_relaxed
    {n : Nat} (lower upper : Fin n → Real)
    (d : Fin n → Real × Real) (D : Real)
    (hfirst : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).1| ≤ D)
    (hsecond : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).2| ≤ D) :
    harperPairPathTranslate d ⁻¹'
        harperPairedPartialSumBarrierSet lower upper ⊆
      harperPairedPartialSumBarrierSet
        (fun k ↦ lower k - D) (fun k ↦ upper k + D) := by
  intro z hz
  rcases hz with ⟨hzfirst, hzsecond⟩
  constructor
  · apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hzfirst k
    rw [harperPathPartialSum_pairPathTranslate_first] at hk
    have habs := abs_le.mp (hfirst k)
    constructor <;> linarith
  · apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hk := Problem520.mem_harperPartialSumBarrierSet.mp hzsecond k
    rw [harperPathPartialSum_pairPathTranslate_second] at hk
    have habs := abs_le.mp (hsecond k)
    constructor <;> linarith

/-- Mass form of deterministic drift removal for a product of translated
block laws. -/
theorem pi_translated_pairedBarrier_real_le_relaxed
    {n : Nat} (G : Fin n → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (G i)]
    (d : Fin n → Real × Real)
    (lower upper : Fin n → Real) (D : Real)
    (hfirst : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).1| ≤ D)
    (hsecond : ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (d i).2| ≤ D) :
    (Measure.pi (fun i ↦
        Measure.map (harperPairTranslate (d i)) (G i))).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi G).real
        (harperPairedPartialSumBarrierSet
          (fun k ↦ lower k - D) (fun k ↦ upper k + D)) := by
  have hE := measurableSet_harperPairedPartialSumBarrierSet lower upper
  have hmap := map_measureReal_apply
    (μ := Measure.pi G) (measurable_harperPairPathTranslate d) hE
  rw [map_pi_harperPairPathTranslate] at hmap
  rw [hmap]
  exact measureReal_mono
    (preimage_harperPairPathTranslate_pairedBarrier_subset_relaxed
      lower upper d D hfirst hsecond)
    (measure_ne_top (Measure.pi G) _)

end

end Problem1144
end Erdos
