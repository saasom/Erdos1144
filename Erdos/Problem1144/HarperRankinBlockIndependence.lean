module

public import Erdos.Problem1144.HarperRankinScheduledCDF
public import Erdos.Problem1144.HarperGaussianFixedStart

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Exact block independence under the Rankin tilt

The shifted tilted cube remains a product measure.  Hence centered sums over
disjoint scheduled prime blocks are independent, and their path vector has
exactly the product law used by the Gaussian ballot comparison.
-/

/-- Scheduled vector of shifted centered block increments. -/
noncomputable def harperRankinScheduledCenteredBlockVector
    (y start n : ℕ) (a t : ℝ) :
    Problem520.HarperPrimeCube y → (Fin n → ℝ) :=
  fun eta i =>
    harperRankinCenteredLinearPrimeBlockSum y
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      a t t eta

/-- Shifted centered sums on disjoint scheduled blocks are mutually
independent under the shifted tilted cube. -/
theorem iIndepFun_harperRankinScheduledCenteredBlockSums
    (y start n : ℕ) (a t : ℝ) :
    iIndepFun
      (fun i : Fin n ↦
        harperRankinCenteredLinearPrimeBlockSum y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t)
      (harperRankinTiltedCubeLaw y a t) := by
  let κ : Fin n → Type := fun i ↦
    {p : Problem520.HarperPrimeIndex y //
      p ∈ Problem520.harperScheduledPrimeBlock y (start + (i : ℕ))}
  let embed : (p : (i : Fin n) × κ i) → Problem520.HarperPrimeIndex y :=
    fun p ↦ p.2.1
  have hblocks : Pairwise fun i j : Fin n ↦
      Disjoint
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        (Problem520.harperScheduledPrimeBlock y (start + (j : ℕ))) := by
    intro i j hij
    apply Problem520.disjoint_harperScheduledPrimeBlock y
    intro hs
    apply hij
    apply Fin.ext
    omega
  have hembed : Function.Injective embed := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    change p.1 = q.1 at hpq
    by_cases hij : i = j
    · subst j
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hpq))
    · exfalso
      apply (Finset.disjoint_left.mp (hblocks hij)) p.2
      rw [hpq]
      exact q.2
  have hflat : iIndepFun
      (fun p : (i : Fin n) × κ i ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta (embed p))
      (harperRankinTiltedCubeLaw y a t) :=
    iIndepFun.precomp hembed
      (iIndepFun_harperRankinTiltedCube_coordinates y a t)
  have hgroup : iIndepFun
      (fun i : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        fun p : κ i ↦ eta p.1)
      (harperRankinTiltedCubeLaw y a t) := by
    simpa only [embed] using!
      Problem520.iIndepFun_piCurry_of_iIndepFun
        (fun p : (i : Fin n) × κ i ↦
          fun eta : Problem520.HarperPrimeCube y ↦ eta (embed p))
        (fun _p ↦ measurable_of_finite _) hflat
  let blockSum : (i : Fin n) → (κ i → Bool) → ℝ :=
    fun i z ↦ ∑ p : κ i,
      harperRankinCenteredLinearPrimeIncrement p.1.1 a t t (z p)
  have hsum := hgroup.comp blockSum
    (fun _i ↦ measurable_of_finite _)
  apply hsum.congr
  intro i
  exact ae_of_all (harperRankinTiltedCubeLaw y a t) fun eta ↦ by
    change blockSum i (fun p : κ i ↦ eta p.1) =
      harperRankinCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        a t t eta
    unfold blockSum harperRankinCenteredLinearPrimeBlockSum
    exact Finset.sum_coe_sort
      (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
      (fun p ↦ harperRankinCenteredLinearPrimeIncrement p.1 a t t (eta p))

/-- Exact pushforward law of the shifted centered scheduled vector. -/
theorem map_harperRankinScheduledCenteredBlockVector_eq_pi
    (y start n : ℕ) (a t : ℝ) :
    Measure.map
        (harperRankinScheduledCenteredBlockVector y start n a t)
        (harperRankinTiltedCubeLaw y a t) =
      Measure.pi (fun i : Fin n ↦
        harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t) := by
  have hmeas : ∀ i : Fin n, Measurable
      (harperRankinCenteredLinearPrimeBlockSum y
        (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
        a t t) := fun _i ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (hmeas i).aemeasurable)).mp
      (iIndepFun_harperRankinScheduledCenteredBlockSums y start n a t)
  simpa only [harperRankinScheduledCenteredBlockVector,
    harperRankinCenteredLinearBlockLaw] using! h

theorem measurable_harperRankinScheduledCenteredBlockVector
    (y start n : ℕ) (a t : ℝ) :
    Measurable (harperRankinScheduledCenteredBlockVector y start n a t) := by
  exact measurable_of_finite _

/-- Every measurable path event has identical probability under the shifted
cube and the product of its shifted block marginals. -/
theorem harperRankinTiltedCubeLaw_real_preimage_centeredBlockVector_eq_pi
    (y start n : ℕ) (a t : ℝ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    (harperRankinTiltedCubeLaw y a t).real
        ((harperRankinScheduledCenteredBlockVector y start n a t) ⁻¹' A) =
      (Measure.pi (fun i : Fin n ↦
        harperRankinCenteredLinearBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + (i : ℕ)))
          a t t)).real A := by
  have hmap := map_measureReal_apply
    (μ := harperRankinTiltedCubeLaw y a t)
    (measurable_harperRankinScheduledCenteredBlockVector y start n a t) hA
  rw [map_harperRankinScheduledCenteredBlockVector_eq_pi] at hmap
  exact hmap.symm

/-- Literal shifted-cube logarithmic ballot event. -/
def harperRankinLogBallotCubeEvent
    (y start n : ℕ) (a t : ℝ) :
    Set (Problem520.HarperPrimeCube y) :=
  (harperRankinScheduledCenteredBlockVector y start n a t) ⁻¹'
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start n)
      (harper1144LogBallotUpperBarrier n)

end

end Problem1144
end Erdos
