module

public import Erdos.Problem1144.HarperProcess
public import Erdos.Problem1144.RademacherConcentration

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open scoped BigOperators

namespace Erdos
namespace Problem1144

/-!
# An independent middle-prime screen for the Harper fresh walk

If `N < X * Y`, then every coefficient of the fresh-prime process cut at `X`
has quotient cutoff below `Y`.  This file turns that arithmetic observation
into pointwise invariance under flipping any finite set of prime coordinates
in the middle range `(Y, X]`.

The statements are deliberately pointwise.  Together with
`measurePreserving_freshSignFlip`, they are the exact finite-coordinate input
for conditioning or reflection arguments which expose the middle-prime screen
after the fresh coefficient cloud has been selected.
-/

/-- Flipping coordinates disjoint from the squarefree kernel of `n` leaves
`f(n)` unchanged. -/
theorem f_freshSignFlip_eq_of_disjoint_sfKernel
    (s : Finset ℕ) (omega : Omega) (n : ℕ)
    (hdisj : Disjoint s (sfKernel n)) :
    f (freshSignFlip s omega) n = f omega n := by
  classical
  unfold f
  apply Finset.prod_congr rfl
  intro q hq
  apply eps_freshSignFlip_of_notMem
  intro hqs
  exact Finset.disjoint_left.mp hdisj hqs hq

/-- Every coordinate in the squarefree kernel is a prime factor. -/
theorem sfKernel_subset_primeFactors (n : ℕ) :
    sfKernel n ⊆ n.primeFactors := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

/-- A `Y`-smooth integer has squarefree kernel disjoint from coordinates
strictly above `Y`. -/
theorem disjoint_sfKernel_of_isXSmooth_of_above
    {Y n : ℕ} (hn : IsXSmooth Y n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Y < q) :
    Disjoint s (sfKernel n) := by
  rw [Finset.disjoint_left]
  intro q hqs hqker
  have hqY : q ≤ Y := hn q (sfKernel_subset_primeFactors n hqker)
  exact (not_lt_of_ge hqY) (hs q hqs)

/-- A finite flip supported strictly above `Y` leaves the whole `Y`-smooth
partial sum unchanged. -/
theorem smoothSum_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) (Y N : ℕ)
    (hs : ∀ q ∈ s, Y < q) :
    smoothSum (freshSignFlip s omega) Y N = smoothSum omega Y N := by
  classical
  unfold smoothSum
  apply Finset.sum_congr rfl
  intro n hn
  have hsmooth : IsXSmooth Y n := (Finset.mem_filter.mp hn).2
  exact f_freshSignFlip_eq_of_disjoint_sfKernel s omega n
    (disjoint_sfKernel_of_isXSmooth_of_above hsmooth s hs)

/-- Every fresh coefficient is invariant under a finite screen flip supported
above the smaller coefficient cutoff `Y`. -/
theorem largePrimeCoeff_freshSignFlip_eq_of_above
    (s : Finset ℕ) (omega : Omega) {X Y N p : ℕ}
    (hN : N < X * Y) (hp : p ∈ largePrimeInterval X N)
    (hs : ∀ q ∈ s, Y < q) :
    largePrimeCoeff (freshSignFlip s omega) X N p =
      largePrimeCoeff omega X N p := by
  rw [largePrimeCoeff_eq_smallerSmoothSum
      (freshSignFlip s omega) hN hp,
    largePrimeCoeff_eq_smallerSmoothSum omega hN hp,
    smoothSum_freshSignFlip_eq_of_above s omega Y (N / p) hs]

/-! ## The exact `X^(1/3)` split on the power-of-two schedule -/

end Problem1144
end Erdos
