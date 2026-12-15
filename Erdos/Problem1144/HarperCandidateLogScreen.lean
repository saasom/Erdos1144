module

public import Erdos.Problem1144.HarperCandidateCylinderScreen
public import Erdos.Problem1144.HarperCandidateLogProcess

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144

/-!
# The candidate's literal log-time cylinder screen

Both the old selector and the fresh crossing use `exp(t / 2)` normalization.
The deterministic floor correction is retained in every finite-grid field;
no comparison at a randomly selected endpoint is needed.
-/

/-- The old contribution with the candidate's literal logarithmic normalization. -/
noncomputable def harperCandidateLogOld (ω : Omega) (X : ℕ) (t : ℝ) : ℝ :=
  smoothProcess ω X ⌊Real.exp t⌋₊ * harperCandidateLogNormalization t

/-- The fresh contribution with the candidate's literal logarithmic normalization. -/
noncomputable def harperCandidateLogFresh (ω : Omega) (X : ℕ) (t : ℝ) : ℝ :=
  largePrimeProcess ω X ⌊Real.exp t⌋₊ * harperCandidateLogNormalization t

/-- The finite-grid fields split the candidate's exact real-time process. -/
theorem harperCandidateLogProcess_eq_logOld_add_logFresh
    (ω : Omega) {X : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hcut : ⌊Real.exp t⌋₊ < X ^ 2) :
    harperCandidateLogProcess ω t =
      harperCandidateLogOld ω X t + harperCandidateLogFresh ω X t := by
  rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
    cutoffNormSum_eq_smoothProcess_add_largePrimeProcess ω hcut, add_mul]
  rfl

theorem measurable_harperCandidateLogOld (X : ℕ) (t : ℝ) :
    Measurable fun ω => harperCandidateLogOld ω X t :=
  (measurable_smoothProcess X ⌊Real.exp t⌋₊).mul_const _

/-- Joint measurability permits averaging old-negative probabilities over
deterministic blocks and shifts. -/
theorem measurable_harperCandidateLogOld_joint (X : ℕ) :
    Measurable fun z : Omega × ℝ => harperCandidateLogOld z.1 X z.2 := by
  have hA : Measurable fun z : Omega × ℕ => smoothProcess z.1 X z.2 :=
    measurable_from_prod_countable_left (measurable_smoothProcess X)
  exact (hA.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).mul
    (measurable_harperCandidateLogNormalization.comp measurable_snd)

/-- The deterministic normalization leaves the old field fixed by a common
fresh flip across all grid coordinates. -/
theorem harperCandidateLogOld_gridFreshFlip
    {ι : Type*} [Fintype ι] (X : ℕ) (t : ι → ℝ) (ω : Omega) (i : ι) :
    harperCandidateLogOld
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      harperCandidateLogOld ω X (t i) := by
  unfold harperCandidateLogOld
  rw [smoothProcess_freshSignFlip_eq_of_above _ ω X _
    (candidateGridFreshPrimes_above X (fun i => ⌊Real.exp (t i)⌋₊))]

/-- The same common flip negates every literal log-time fresh coordinate. -/
theorem harperCandidateLogFresh_gridFreshFlip
    {ι : Type*} [Fintype ι] (X : ℕ) (t : ι → ℝ)
    (hcut : ∀ i, ⌊Real.exp (t i)⌋₊ < X ^ 2) (ω : Omega) (i : ι) :
    harperCandidateLogFresh
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      -harperCandidateLogFresh ω X (t i) := by
  unfold harperCandidateLogFresh
  rw [largePrimeProcess_candidateGridFreshFlip_eq_neg X _ hcut ω i, neg_mul]

/-- Literal log-time finite-screen exclusion, under any probability law
preserved by the common fresh flip. A natural endpoint upper envelope bounds
all the real log-time endpoints because its height is nonnegative. -/
theorem candidate_measureReal_log_envelope_le_of_absolute_crossing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure Omega} [IsProbabilityMeasure ν]
    (X : ℕ) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hcut : ∀ i, ⌊Real.exp (t i)⌋₊ < X ^ 2)
    (hν : MeasurePreserving
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊))) ν ν)
    (M : ℕ) (b ρ p B : ℝ) (hρ : ρ < 1)
    (hbudget : (∑ i, ν.real {ω | harperCandidateLogOld ω X (t i) < -b}) ≤
      B * Fintype.card ι)
    (hcross : p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices
      (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
      (M : ℝ) + b < |harperCandidateLogFresh ω X (t i)|}) :
    ν.real (candidateUpperEnvelope M) ≤ 1 - p / 2 + B / (1 - ρ) := by
  apply candidate_measureReal_envelope_le_of_absolute_crossing
    (fun ω i => harperCandidateLogOld ω X (t i))
    (fun ω i => harperCandidateLogFresh ω X (t i))
    (fun i => measurable_harperCandidateLogOld X (t i))
    _ hν (harperCandidateLogOld_gridFreshFlip X t)
    (harperCandidateLogFresh_gridFreshFlip X t hcut)
    M b ρ p B hρ hbudget hcross (measurableSet_candidateUpperEnvelope M)
  intro ω hω i
  rw [← harperCandidateLogProcess_eq_logOld_add_logFresh ω (ht i) (hcut i)]
  exact harperCandidateLogProcess_le_of_normSum_le ω (Nat.cast_nonneg M) hω (t i)

end Erdos.Problem1144
