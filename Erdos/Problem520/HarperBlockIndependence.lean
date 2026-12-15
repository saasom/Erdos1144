module

public import Erdos.Problem520.HarperBlockLaw

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Measure ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Independence of disjoint scheduled blocks

The tilted cube is a product over prime coordinates.  We first record the
general fact that an independent family remains independent after its
coordinates are grouped into dependent-indexed tuples.  Scheduled prime
blocks are disjoint, so their centered sums are then mutually independent,
not merely pairwise independent.
-/

/-- Curry an independent family into independent groups.  This is the
reverse direction to Mathlib's `iIndepFun_uncurry` and follows by transporting
the joint product law through `MeasurableEquiv.piCurry`. -/
theorem iIndepFun_piCurry_of_iIndepFun
    {Ω ι : Type*} {β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ι → Type*}
    (Z : (p : (i : ι) × κ i) → Ω → β)
    (hZmeas : ∀ p, Measurable (Z p))
    (hZ : iIndepFun Z P) :
    iIndepFun (fun i omega j ↦ Z ⟨i, j⟩ omega) P := by
  let jointZ : Ω → ((p : (i : ι) × κ i) → β) :=
    fun omega p ↦ Z p omega
  let groupedZ : (i : ι) → Ω → (κ i → β) :=
    fun i omega j ↦ Z ⟨i, j⟩ omega
  let jointGroupedZ : Ω → ((i : ι) → κ i → β) :=
    fun omega i j ↦ Z ⟨i, j⟩ omega
  let B : (i : ι) → κ i → Type := fun _i _j ↦ β
  let e := MeasurableEquiv.piCurry B
  let marginal : (p : (i : ι) × κ i) → Measure β :=
    fun p ↦ P.map (Z p)
  have hjointMeas : Measurable jointZ := by
    exact measurable_pi_iff.mpr hZmeas
  have hgroupMeas : ∀ i, Measurable (groupedZ i) := by
    intro i
    exact measurable_pi_iff.mpr fun j ↦ hZmeas ⟨i, j⟩
  have hmarginal : ∀ p, IsProbabilityMeasure (marginal p) := by
    intro p
    infer_instance
  let (p : (i : ι) × κ i) : IsProbabilityMeasure (marginal p) :=
    hmarginal p
  have hjointLaw : P.map jointZ = infinitePi marginal := by
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZmeas).mp hZ
  have hgroupLaw (i : ι) :
      P.map (groupedZ i) =
        infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j)) := by
    have hinj : Function.Injective (fun j : κ i ↦ Sigma.mk i j) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hi : iIndepFun (fun j : κ i ↦ Z (Sigma.mk i j)) P :=
      iIndepFun.precomp hinj hZ
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j ↦ hZmeas (Sigma.mk i j))).mp hi
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hgroupMeas]
  change P.map jointGroupedZ = infinitePi (fun i ↦ P.map (groupedZ i))
  calc
    P.map jointGroupedZ = (P.map jointZ).map
        e := by
      rw [Measure.map_map e.measurable hjointMeas]
      apply Measure.map_congr
      exact ae_of_all P fun omega ↦ by
        ext i j
        rfl
    _ = (infinitePi marginal).map
        e := by
      rw [hjointLaw]
    _ = infinitePi (fun i ↦
          infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j))) := by
      exact infinitePi_map_piCurry
        (X := B) (fun i j ↦ marginal (Sigma.mk i j))
    _ = infinitePi (fun i ↦ P.map (groupedZ i)) := by
      congr 1
      funext i
      exact (hgroupLaw i).symm

end Problem520
end Erdos
