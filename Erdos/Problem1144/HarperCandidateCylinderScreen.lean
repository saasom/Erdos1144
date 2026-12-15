module

public import Erdos.Problem1144.HarperCandidateEnvelope
public import Erdos.Problem1144.HarperCandidateScreen

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Erdos.Problem1144

/-- A fixed assignment is unchanged by flips outside its coordinate set. -/
theorem candidateCylinder_freshSignFlip_preimage
    (s t : Finset ℕ) (η : s → Bool) (hst : Disjoint s t) :
    freshSignFlip t ⁻¹' candidateCylinder s η = candidateCylinder s η := by
  have hrestrict (ω : Omega) : s.restrict (freshSignFlip t ω) = s.restrict ω := by
    funext p
    have hp : (p : ℕ) ∉ t := fun ht => Finset.disjoint_left.mp hst p.property ht
    simp only [Finset.restrict_def, freshSignFlip, ite_eq_right hp]
  ext ω
  change s.restrict (freshSignFlip t ω) ∈ ({η} : Set (s → Bool)) ↔
    s.restrict ω ∈ ({η} : Set (s → Bool))
  rw [hrestrict]

/-- Fresh flips preserve the normalized law of every disjoint assignment. -/
theorem candidateCylinderLaw_freshSignFlip
    (s t : Finset ℕ) (η : s → Bool) (hst : Disjoint s t) :
    MeasurePreserving (freshSignFlip t) (candidateCylinderLaw s η)
      (candidateCylinderLaw s η) := by
  have h := candidate_measurePreserving_restrict_of_invariant
    (measurePreserving_freshSignFlip t) (measurableSet_candidateCylinder s η)
    (candidateCylinder_freshSignFlip_preimage s t η hst)
  refine ⟨measurable_freshSignFlip t, ?_⟩
  unfold candidateCylinderLaw ProbabilityTheory.cond
  rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

/-- Once the old cutoff contains a fixed assignment, the common grid flip
preserves its conditional law. No fresh coordinate is included in conditioning. -/
theorem candidateCylinderLaw_gridFreshFlip
    {ι : Type*} [Fintype ι] (s : Finset ℕ) (η : s → Bool)
    (X : ℕ) (N : ι → ℕ) (hs : ∀ p ∈ s, p ≤ X) :
    MeasurePreserving (freshSignFlip (candidateGridFreshPrimes X N))
      (candidateCylinderLaw s η) (candidateCylinderLaw s η) := by
  apply candidateCylinderLaw_freshSignFlip
  apply Finset.disjoint_left.mpr
  intro p hp ht
  exact (not_lt_of_ge (hs p hp)) (candidateGridFreshPrimes_above X N p ht)

end Erdos.Problem1144
