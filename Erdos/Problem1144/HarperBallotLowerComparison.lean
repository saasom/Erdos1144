module

public import Erdos.Problem520.HarperCentralBandBarrier

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem1144

/-!
# Lower Gaussian comparison for Harper's scheduled blocks

The Problem 520 development only needed upper comparison, but its
doubly-exponential smoothing error is already smaller than a summable
fraction of every moderate Gaussian lattice cell.  The same absolute CDF
estimate therefore gives the reverse comparison needed for a ballot lower
bound.
-/

/-! ## Uniform product-cell lower comparison -/

theorem harperScheduledRelativeIntervalWidth_le_reciprocalDifference
    {j : Nat} (hj : 0 < j) :
    Problem520.harperScheduledRelativeIntervalWidth j <=
      1 / (j : Real) - 1 / ((j + 1 : Nat) : Real) := by
  unfold Problem520.harperScheduledRelativeIntervalWidth
  have hjpos : (0 : Real) < j := by exact_mod_cast hj
  have hsuccpos : (0 : Real) < j + 1 := by positivity
  push_cast
  calc
    (((j : Real) + 1) ^ 2)⁻¹ <=
        ((j : Real) * ((j : Real) + 1))⁻¹ := by
      simpa only [one_div] using!
        one_div_le_one_div_of_le (mul_pos hjpos hsuccpos) (by nlinarith)
    _ = 1 / (j : Real) - 1 / ((j : Real) + 1) := by
      field_simp
      ring

/-- The tail of the scheduled cell widths is at most `1/start`. -/
theorem sum_fin_harperScheduledRelativeIntervalWidth_le_inv
    (start n : Nat) (hstart : 0 < start) :
    (∑ i : Fin n,
      Problem520.harperScheduledRelativeIntervalWidth
        (start + (i : Nat))) <= 1 / (start : Real) := by
  have hstrong : ∀ m : Nat,
      (∑ i ∈ Finset.range m,
        Problem520.harperScheduledRelativeIntervalWidth (start + i)) <=
          1 / (start : Real) - 1 / ((start + m : Nat) : Real) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hindex : 0 < start + m := by omega
        have hcell :=
          harperScheduledRelativeIntervalWidth_le_reciprocalDifference hindex
        calc
          (∑ i ∈ Finset.range m,
              Problem520.harperScheduledRelativeIntervalWidth (start + i)) +
                Problem520.harperScheduledRelativeIntervalWidth (start + m) <=
              (1 / (start : Real) -
                1 / ((start + m : Nat) : Real)) +
                (1 / ((start + m : Nat) : Real) -
                  1 / ((start + m + 1 : Nat) : Real)) :=
            add_le_add ih hcell
          _ = 1 / (start : Real) -
                1 / ((start + (m + 1) : Nat) : Real) := by ring
  calc
    (∑ i : Fin n,
        Problem520.harperScheduledRelativeIntervalWidth
          (start + (i : Nat))) =
        ∑ i ∈ Finset.range n,
          Problem520.harperScheduledRelativeIntervalWidth (start + i) :=
      Fin.sum_univ_eq_sum_range
        (fun i => Problem520.harperScheduledRelativeIntervalWidth
          (start + i)) n
    _ <= 1 / (start : Real) - 1 / ((start + n : Nat) : Real) :=
      hstrong n
    _ <= 1 / (start : Real) := sub_le_self _ (by positivity)

/-- Elementary finite product lower bound used to multiply the reverse local
comparisons. -/
theorem one_sub_sum_le_prod_one_sub
    {ι : Type*} (s : Finset ι) (a : ι -> Real)
    (ha0 : ∀ i ∈ s, 0 <= a i) (ha1 : ∀ i ∈ s, a i <= 1) :
    1 - ∑ i ∈ s, a i <= ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hai0 : 0 <= a i := ha0 i (Finset.mem_insert_self i s)
      have hai1 : a i <= 1 := ha1 i (Finset.mem_insert_self i s)
      have hsum0 : 0 <= ∑ j ∈ s, a j :=
        Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
      have hih : 1 - ∑ j ∈ s, a j <= ∏ j ∈ s, (1 - a j) :=
        ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
          (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
      calc
        1 - (a i + ∑ j ∈ s, a j) <=
            (1 - a i) * (1 - ∑ j ∈ s, a j) := by
          nlinarith [mul_nonneg hai0 hsum0]
        _ <= (1 - a i) * ∏ j ∈ s, (1 - a j) :=
          mul_le_mul_of_nonneg_left hih (by linarith)

/-- Starting at block `4`, multiplying every reverse local loss still keeps
at least three quarters of the Gaussian product mass. -/
theorem three_fourths_le_prod_one_sub_harperScheduledRelativeIntervalWidth
    (start n : Nat) (hstart : 4 <= start) :
    (3 / 4 : Real) <=
      ∏ i : Fin n, (1 -
        Problem520.harperScheduledRelativeIntervalWidth
          (start + (i : Nat))) := by
  let a : Fin n -> Real := fun i =>
    Problem520.harperScheduledRelativeIntervalWidth (start + (i : Nat))
  have hsum : (∑ i : Fin n, a i) <= 1 / (start : Real) := by
    simpa only [a] using!
      sum_fin_harperScheduledRelativeIntervalWidth_le_inv start n (by omega)
  have hstartReal : (4 : Real) <= start := by exact_mod_cast hstart
  have hinv : 1 / (start : Real) <= 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) hstartReal
  have hprod := one_sub_sum_le_prod_one_sub Finset.univ a
    (fun i _hi =>
      (Problem520.harperScheduledRelativeIntervalWidth_pos _).le)
    (fun i _hi =>
      Problem520.harperScheduledRelativeIntervalWidth_le_one _)
  calc
    (3 / 4 : Real) <= 1 - ∑ i : Fin n, a i := by
      linarith [hsum.trans hinv]
    _ <= ∏ i : Fin n, (1 - a i) := by
      simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using! hprod
    _ = _ := rfl

/-! ## Reverse finite slicing for path barriers -/

/-- A cellwise lower comparison passes exactly to a finite disjoint union. -/
theorem const_mul_measureReal_biUnion_finset_le_of_cellwise
    {Omega Iota : Type*} [MeasurableSpace Omega]
    (P Q : Measure Omega) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : Real) (s : Finset Iota) (cell : Iota -> Set Omega)
    (hdisj : Set.PairwiseDisjoint (↑s : Set Iota) cell)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i))
    (hcell : ∀ i ∈ s, C * Q.real (cell i) <= P.real (cell i)) :
    C * Q.real (⋃ i ∈ s, cell i) <=
      P.real (⋃ i ∈ s, cell i) := by
  calc
    C * Q.real (⋃ i ∈ s, cell i) =
        C * ∑ i ∈ s, Q.real (cell i) := by
      rw [measureReal_biUnion_finset hdisj hmeas]
    _ = ∑ i ∈ s, C * Q.real (cell i) := by rw [Finset.mul_sum]
    _ <= ∑ i ∈ s, P.real (cell i) := Finset.sum_le_sum hcell
    _ = P.real (⋃ i ∈ s, cell i) := by
      rw [measureReal_biUnion_finset hdisj hmeas]

/-- Reverse finite slicing: Gaussian paths in the cumulatively contracted
barrier and moderate box are covered by cells lying wholly inside the target
barrier. -/
theorem const_mul_measureReal_inter_contractedBarrier_box_le_barrier
    {n : Nat} (P Q : Measure (Fin n -> Real))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : Real) (hC : 0 <= C)
    {delta R lower upper : Fin n -> Real}
    (hdelta : ∀ i, 0 < delta i)
    (hcell : ∀ z ∈ Problem520.harperBarrierBoxLatticeSlice delta R
        (fun k => lower k + Problem520.harperCumulativeCellWidth delta k)
        (fun k => upper k - Problem520.harperCumulativeCellWidth delta k),
      C * Q.real (Problem520.harperLatticeIocCell delta z) <=
        P.real (Problem520.harperLatticeIocCell delta z)) :
    C * Q.real
        (Problem520.harperPartialSumBarrierSet
            (fun k => lower k +
              Problem520.harperCumulativeCellWidth delta k)
            (fun k => upper k -
              Problem520.harperCumulativeCellWidth delta k) ∩
          Problem520.harperCoordinateBox R) <=
      P.real (Problem520.harperPartialSumBarrierSet lower upper) := by
  let lower' : Fin n -> Real := fun k =>
    lower k + Problem520.harperCumulativeCellWidth delta k
  let upper' : Fin n -> Real := fun k =>
    upper k - Problem520.harperCumulativeCellWidth delta k
  let s : Finset (Fin n -> Int) :=
    Problem520.harperBarrierBoxLatticeSlice delta R lower' upper'
  let U : Set (Fin n -> Real) :=
    ⋃ z ∈ s, Problem520.harperLatticeIocCell delta z
  have hdisj : Set.PairwiseDisjoint (↑s : Set (Fin n -> Int))
      (Problem520.harperLatticeIocCell delta) := by
    intro z _hz w _hw hzw
    exact Problem520.pairwiseDisjoint_harperLatticeIocCell hdelta hzw
  have hmeas : ∀ z ∈ s,
      MeasurableSet (Problem520.harperLatticeIocCell delta z) :=
    fun z _hz => Problem520.measurableSet_harperLatticeIocCell delta z
  have hunion := const_mul_measureReal_biUnion_finset_le_of_cellwise
    P Q C s (Problem520.harperLatticeIocCell delta) hdisj hmeas (by
      intro z hz
      exact hcell z (by simpa only [s, lower', upper'] using! hz))
  have hcover :
      Problem520.harperPartialSumBarrierSet lower' upper' ∩
          Problem520.harperCoordinateBox R ⊆ U := by
    simpa only [U, s] using!
      (Problem520.inter_barrier_box_subset_biUnion_activeLatticeSlice
        (delta := delta) (R := R) (lower := lower') (upper := upper') hdelta)
  have hexpanded :
      Problem520.harperExpandedPartialSumBarrierSet lower' upper' delta =
        Problem520.harperPartialSumBarrierSet lower upper := by
    ext omega
    change
      (∀ k,
        lower' k - Problem520.harperCumulativeCellWidth delta k <=
            Problem520.harperPathPartialSum omega k ∧
          Problem520.harperPathPartialSum omega k <=
            upper' k + Problem520.harperCumulativeCellWidth delta k) ↔
      ∀ k, lower k <= Problem520.harperPathPartialSum omega k ∧
        Problem520.harperPathPartialSum omega k <= upper k
    simp only [lower', upper']
    constructor <;> intro h k
    · have hk := h k
      constructor <;> linarith
    · have hk := h k
      constructor <;> linarith
  have hinside : U ⊆
      Problem520.harperPartialSumBarrierSet lower upper := by
    rw [← hexpanded]
    simpa only [U, s] using!
      (Problem520.biUnion_activeLatticeSlice_subset_expandedBarrier
        (delta := delta) (R := R) (lower := lower') (upper := upper'))
  calc
    C * Q.real
        (Problem520.harperPartialSumBarrierSet
            (fun k => lower k +
              Problem520.harperCumulativeCellWidth delta k)
            (fun k => upper k -
              Problem520.harperCumulativeCellWidth delta k) ∩
          Problem520.harperCoordinateBox R) =
        C * Q.real
          (Problem520.harperPartialSumBarrierSet lower' upper' ∩
            Problem520.harperCoordinateBox R) := by rfl
    _ <= C * Q.real U :=
      mul_le_mul_of_nonneg_left
        (measureReal_mono hcover (measure_ne_top Q _)) hC
    _ <= P.real U := by simpa only [U] using! hunion
    _ <= P.real (Problem520.harperPartialSumBarrierSet lower upper) :=
      measureReal_mono hinside (measure_ne_top P _)

end Problem1144
end Erdos
