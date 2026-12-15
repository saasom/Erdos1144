module

public import Erdos.Problem1144.HarperTwoHeightDeterministic

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# The Gaussian terminal-cap estimate

A surviving walk which nevertheless misses the negative terminal cap is
controlled by two independent half-ballots.  The first half stays below the
original upper barrier.  Read backwards with signs reversed, the second half
stays below the terminal distance.  Sharp one-sided ballot upper bounds then
make the exceptional slice `O(log n / n)`.
-/

/-- Survival below a flat barrier is equivalent to the corresponding family
of partial-sum inequalities. -/
theorem gaussianWalkSurvives_iff_harperPathPartialSum_le
    (n : Nat) (x : Real) (omega : Fin n -> Real) :
    Problem520.gaussianWalkSurvives n x omega ↔
      ∀ k, Problem520.harperPathPartialSum omega k <= x := by
  constructor
  · intro h k
    exact harperPathPartialSum_le_of_gaussianWalkSurvives n x omega h k
  · intro h
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
        constructor
        · simpa only [Problem520.harperPathPartialSum_zero] using! h 0
        · apply ih (x - omega 0) (fun i => omega i.succ)
          intro k
          have hk := h k.succ
          rw [Problem520.harperPathPartialSum_succ] at hk
          linarith

/-- Reverse the order of a finite increment vector and negate every
coordinate. -/
def harperReverseNegate {n : Nat} (omega : Fin n -> Real) : Fin n -> Real :=
  fun i => -omega i.rev

/-- A prefix of the reverse-negated vector is the negative of the
corresponding terminal suffix of the original vector. -/
theorem harperPathPartialSum_reverseNegate
    {n : Nat} (omega : Fin n -> Real) (k : Fin n) :
    Problem520.harperPathPartialSum (harperReverseNegate omega) k =
      -∑ i ∈ Finset.Ici k.rev, omega i := by
  unfold Problem520.harperPathPartialSum harperReverseNegate
  rw [Finset.sum_neg_distrib]
  congr 1
  calc
    (∑ i ∈ Finset.Iic k, omega i.rev) =
        ∑ i ∈ (Finset.Iic k).map Fin.revPerm.toEmbedding, omega i := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [show Fin.revPerm.toEmbedding i = i.rev by
        exact Fin.revPerm_apply i]
    _ = ∑ i ∈ Finset.Ici k.rev, omega i := by
      rw [Fin.map_revPerm_Iic]

/-- Split a vector of length `m+n` into its consecutive pieces. -/
def harperFinSplit {m n : Nat} (omega : Fin (m + n) -> Real) :
    (Fin m -> Real) × (Fin n -> Real) :=
  (fun i => omega (Fin.castAdd n i), fun j => omega (Fin.natAdd m j))

/-- Exact decomposition of the terminal sum at the midpoint. -/
theorem sum_harperFinSplit
    {m n : Nat} (omega : Fin (m + n) -> Real) :
    (∑ i, omega i) =
      (∑ i, (harperFinSplit omega).1 i) +
        ∑ j, (harperFinSplit omega).2 j := by
  simpa only [harperFinSplit] using! Fin.sum_univ_add omega

/-- Splitting a finite Gaussian vector into consecutive coordinate blocks is
measure preserving from the full product law to the product of the two block
laws. -/
theorem measurePreserving_harperFinSplit
    (m n : Nat) (variance : Fin (m + n) -> NNReal) :
    MeasurePreserving (harperFinSplit (m := m) (n := n))
      (Measure.pi (fun i : Fin (m + n) => gaussianReal 0 (variance i)))
      ((Measure.pi (fun i : Fin m =>
          gaussianReal 0 (variance (Fin.castAdd n i)))).prod
        (Measure.pi (fun j : Fin n =>
          gaussianReal 0 (variance (Fin.natAdd m j))))) := by
  let laws : Fin (m + n) -> Measure Real :=
    fun i => gaussianReal 0 (variance i)
  let E : (Fin m ⊕ Fin n -> Real) ≃ᵐ (Fin (m + n) -> Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => Real)
      (finSumFinEquiv (m := m) (n := n))
  have hcongr := measurePreserving_piCongrLeft laws
    (finSumFinEquiv (m := m) (n := n))
  have hsum := measurePreserving_sumPiEquivProdPi
    (fun sigma : Fin m ⊕ Fin n => laws (finSumFinEquiv sigma))
  exact hsum.comp (hcongr.symm E)

/-- Reversal followed by coordinatewise negation preserves a centered
Gaussian product law, up to reversing its variance vector. -/
theorem measurePreserving_harperReverseNegate
    (n : Nat) (variance : Fin n -> NNReal) :
    MeasurePreserving (harperReverseNegate (n := n))
      (Measure.pi (fun i : Fin n => gaussianReal 0 (variance i)))
      (Measure.pi (fun j : Fin n => gaussianReal 0 (variance j.rev))) := by
  have hcoordinate : ∀ i : Fin n,
      MeasurePreserving (MeasurableEquiv.neg Real)
        (gaussianReal 0 (variance i))
        (gaussianReal 0 (variance (Fin.revPerm i).rev)) := by
    intro i
    constructor
    · exact (MeasurableEquiv.neg Real).measurable
    · simpa only [Fin.revPerm_apply, Fin.rev_rev, neg_zero] using!
        (gaussianReal_map_neg (μ := (0 : Real)) (v := variance i))
  exact measurePreserving_arrowCongr'
    (fun i : Fin n => gaussianReal 0 (variance i))
    (fun j : Fin n => gaussianReal 0 (variance j.rev))
    Fin.revPerm (MeasurableEquiv.neg Real) hcoordinate

/-- Walks which survive below `x` but finish within terminal distance `r` of
that upper barrier.  This is the exceptional slice removed by the negative
terminal cap. -/
def gaussianWalkTerminalNearSet (n : Nat) (x r : Real) :
    Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n x ∩
    {omega | Problem520.gaussianWalkTerminalDistance n x omega <= r}

theorem measurableSet_gaussianWalkTerminalNearSet
    (n : Nat) {x r : Real} (hx : 0 <= x) :
    MeasurableSet (gaussianWalkTerminalNearSet n x r) := by
  apply (Problem520.measurableSet_gaussianWalkSurvivalSet n hx).inter
  unfold Problem520.gaussianWalkTerminalDistance
  exact measurableSet_le
    (measurable_const.sub
      (Finset.measurable_sum _ fun i _hi => measurable_pi_apply i))
    measurable_const

/-- A prefix indexed by the last coordinate is the full terminal sum. -/
theorem harperPathPartialSum_eq_terminal_sum
    {n : Nat} (omega : Fin n -> Real) (k : Fin n)
    (hk : k.val + 1 = n) :
    Problem520.harperPathPartialSum omega k = ∑ i, omega i := by
  unfold Problem520.harperPathPartialSum
  have hIic : Finset.Iic k = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    apply Fin.le_iff_val_le_val.mpr
    omega
  rw [hIic]

end
end Problem1144
end Erdos
