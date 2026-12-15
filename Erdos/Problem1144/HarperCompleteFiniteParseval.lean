module

public import Erdos.Problem1144.HarperLogBallotCertificate
public import Erdos.Problem1144.AbsoluteTail
public import Erdos.Problem1144.HarperFreshCoefficientScreen
public import Mathlib.Algebra.Order.Chebyshev
public import Erdos.Problem1144.HarperTrackBFiniteBlock

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem1144

/-!
# Finite complete-model Harman--Parseval

The complete Euler product has an infinite smooth Dirichlet-series expansion.
This file isolates the wholly finite part of that statement: truncate by the
integer carried by the Dirichlet coefficient, expand the squared norm, and
apply the already-verified finite Harman--Parseval theorem.  No limit or
interchange of infinite sums occurs here.
-/

theorem mem_smoothNumbers_succ_iff_isXSmooth
    {y n : ℕ} (hn : n ≠ 0) :
    n ∈ (y + 1).smoothNumbers ↔ IsXSmooth y n := by
  constructor
  · intro hsmooth p hp
    have hpBelow := Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth hp
    exact Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hpBelow).1
  · intro hsmooth
    apply Nat.mem_smoothNumbers_of_primeFactors_subset hn
    intro p hp
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hsmooth p hp)

end Problem1144
end Erdos
