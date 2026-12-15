module

public import Erdos.Problem520.FreshExpansion
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520

/-- Reciprocal-prime mass of the thin block `(a,b]`. -/
noncomputable def freshReciprocalSum (a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b, (p : ℝ)⁻¹

end Problem520
end Erdos
