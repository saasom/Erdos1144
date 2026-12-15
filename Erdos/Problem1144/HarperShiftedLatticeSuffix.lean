module

public import Erdos.Problem1144.HarperShiftedLatticeAveraging
public import Erdos.Problem1144.HarperPathSuffix

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Shifted-lattice comparison for translated suffix corridors

The overlap-shell argument exposes a common prefix and leaves a suffix whose
partial-sum barriers have been translated by the two prefix endpoints.  This
module specializes the shifted-lattice path lift to arbitrary such corridors.
The first theorem below is deliberately geometric: a one-unit total
coordinate enlargement sends any paired corridor into the same corridor with
both barriers relaxed by one.
-/

/-- The paired partial-sum corridor obtained by adding one unit of room on
both sides. -/
def harperPairedRelaxedPartialSumBarrierSet {n : Nat}
    (lower upper : Fin n → Real) : Set (Fin n → Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ lower k - 1) (fun k ↦ upper k + 1)

/-- A coordinatewise perturbation whose total size is at most one sends an
arbitrary paired partial-sum corridor into its one-unit relaxation. -/
theorem coordinateNeighborhood_pairedBarrier_subset_relaxed
    {n : Nat} (lower upper epsilon : Fin n → Real)
    (hepsilon : ∀ i, 0 ≤ epsilon i)
    (hsum : (∑ i, epsilon i) ≤ 1) :
    harperPairPathCoordinateNeighborhood
        (harperPairedPartialSumBarrierSet lower upper) epsilon ⊆
      harperPairedRelaxedPartialSumBarrierSet lower upper := by
  intro y hy
  obtain ⟨x, hx, hcoordinate⟩ := hy
  have hxPair :
      (fun i ↦ (x i).1) ∈
          Problem520.harperPartialSumBarrierSet lower upper ∧
        (fun i ↦ (x i).2) ∈
          Problem520.harperPartialSumBarrierSet lower upper := hx
  have hinside (b : Bool) :
      (fun i ↦ if b then (y i).2 else (y i).1) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := by
    let xp : Fin n → Real := fun i ↦ if b then (x i).2 else (x i).1
    let yp : Fin n → Real := fun i ↦ if b then (y i).2 else (y i).1
    have hxp : xp ∈ Problem520.harperPartialSumBarrierSet lower upper := by
      cases b with
      | false => simpa only [xp, ite_false] using! hxPair.1
      | true => simpa only [xp, ite_true] using! hxPair.2
    have hcoord : ∀ i, |yp i - xp i| ≤ epsilon i := by
      intro i
      cases b with
      | false => simpa only [yp, xp, ite_false] using! (hcoordinate i).1
      | true => simpa only [yp, xp, ite_true] using! (hcoordinate i).2
    intro k
    have hdiff := abs_harperPathPartialSum_sub_le_total_of_coordinatewise
      hepsilon hcoord k
    have hdiff' :
        |Problem520.harperPathPartialSum yp k -
            Problem520.harperPathPartialSum xp k| ≤ 1 :=
      hdiff.trans hsum
    have hxbounds :=
      Problem520.mem_harperPartialSumBarrierSet.mp hxp k
    have hdiffBounds := abs_le.mp hdiff'
    change
      lower k - 1 ≤ Problem520.harperPathPartialSum yp k ∧
        Problem520.harperPathPartialSum yp k ≤ upper k + 1
    constructor <;> linarith
  change
    (fun i ↦ (y i).1) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
      (fun i ↦ (y i).2) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1)
  exact ⟨by simpa using! hinside false, by simpa using! hinside true⟩

/-! ## The literal translated logarithmic suffix geometry -/

end

end Problem1144
end Erdos
