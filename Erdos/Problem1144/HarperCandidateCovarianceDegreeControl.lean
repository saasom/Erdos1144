module

public import Erdos.Problem1144.HarperCandidateCovarianceRawDegree

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

/-- One common near/far event controls all retained rows and all row origins.
The degree budget is a real number, to permit later rounded cardinal bounds. -/
def candidateCovarianceDegreeControlEvent (start stop a : ℕ) (W h M T B d : ℝ)
    (k N : ℕ) (τ b : ℝ) : Set Problem520.Omega :=
  {ω | candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω ≤ τ / 2 ∧
    candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ≤ b * (τ / 2) ^ (2 * k)}

/-- Membership in the same event bounds the actual bad degree simultaneously
for every retained set, row time, and grid origin. -/
theorem candidate_rawCovariance_bad_degree_le_of_control
    (start stop a : ℕ) (W h M d : ℝ) {T B τ b : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hτ : 0 < τ) (N k : ℕ)
    {ω : Problem520.Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W h M T B d k N τ b)
    (u v : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hret : S ⊆ candidateCovarianceScreenedHeightSet
      start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω)
    (hann : ∀ t ∈ S, h ≤ |t|) :
    (((range N).filter fun j : ℕ => τ ≤ ‖candidateEulerBandRawCovariance
      (Problem520.harperBlockEndpoint stop) ω T B u (v + j * (2 * Real.pi)) S‖).card : ℝ) ≤ b := by
  exact (candidate_rawCovariance_bad_degree_le start stop a ω W h M d u v hT hTB hτ
    N k hS hret hann hω.1).trans
      ((div_le_iff₀ (pow_pos (by positivity : 0 < τ / 2) _)).mpr hω.2)

/-- The cylinder failure probability pays one near and one far Markov bound,
with no row-count union. Both moments are the actual proved random envelopes. -/
theorem candidate_degreeControl_cylinder_failure_le (s : Finset ℕ) (η : s → Bool)
    (start stop a : ℕ) (hst : start ≤ stop) (W h M d : ℝ)
    {T B τ b : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hτ : 0 < τ) (hb : 0 < b)
    (k N : ℕ) :
    (candidateCylinderLaw s η).real
      (candidateCovarianceDegreeControlEvent start stop a W h M T B d k N τ b)ᶜ ≤
      ((∫ ω, candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω ∂Problem520.μ) /
          (b * (τ / 2) ^ (2 * k)) +
        (∫ ω, candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
          T B h M d ω ∂Problem520.μ) / (τ / 2)) /
        Problem520.μ.real (candidateCylinder s η) := by
  let nearBad := {ω | b * (τ / 2) ^ (2 * k) ≤
    candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω}
  let farBad := {ω | τ / 2 ≤
    candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω}
  have hsub : (candidateCovarianceDegreeControlEvent
      start stop a W h M T B d k N τ b)ᶜ ⊆ nearBad ∪ farBad := by
    intro ω hω
    change ¬ (_ ∧ _) at hω
    by_cases hf : candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
        T B h M d ω ≤ τ / 2
    · exact Or.inl (le_of_lt (lt_of_not_ge fun hn => hω ⟨hf, hn⟩))
    · exact Or.inr (le_of_lt (lt_of_not_ge hf))
  have hN := candidate_nearRowEnvelope_cylinder_markov_le s η start stop a hst
    W M T B d k N (b * (τ / 2) ^ (2 * k))
  have hF := candidate_farMass_cylinder_markov_le s η
    (Problem520.harperBlockEndpoint stop) hT hTB h M d (τ / 2)
  have hNp : 0 < b * (τ / 2) ^ (2 * k) := by positivity
  have hFp : 0 < τ / 2 := by positivity
  have hN' := (le_div_iff₀' hNp).mpr hN
  have hF' := (le_div_iff₀' hFp).mpr hF
  change (candidateCylinderLaw s η).real farBad ≤
    (∫ ω, candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
      T B h M d ω ∂Problem520.μ) / Problem520.μ.real (candidateCylinder s η) / (τ / 2) at hF'
  apply (measureReal_mono hsub).trans ((measureReal_union_le nearBad farBad).trans
    ((add_le_add hN' hF').trans_eq ?_))
  ring

end
end Erdos.Problem1144
