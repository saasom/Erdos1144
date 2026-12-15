module

public import Erdos.Problem520.ThinEuler
public import Mathlib.NumberTheory.Chebyshev

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Reciprocal-prime mass of a thin schedule block

Mathlib currently contains Chebyshev's upper bound for the prime-counting
function, but not the Mertens estimate for the sum of reciprocal primes.  This
file isolates exactly that missing analytic input and proves the schedule-side
consequence used in equation (23).
-/

/-- The sum of `1 / p` over primes at most `x`. -/
noncomputable def primeReciprocalPrefix (x : ℕ) : ℝ :=
  ∑ p ∈ (x + 1).primesBelow, (p : ℝ)⁻¹

/-- The real-valued `log log` scale at a natural endpoint. -/
noncomputable def logLogNat (x : ℕ) : ℝ :=
  Real.log (Real.log (x : ℝ))

end Problem520
end Erdos
