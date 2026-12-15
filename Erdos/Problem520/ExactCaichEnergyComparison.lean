module

public import Erdos.Problem520.ExactEnergySmall

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Comparison of the exact and Caich energy normalizations

The exact martingale energy is `H / Z(y)`, where `Z(y)` is the finite Euler
product `primeEnergyNormalizer y`.  Caich's Parseval-side energy is

`2π * damping * H / log y`.

Consequently the two normalizations are comparable as soon as the relevant
upper or lower Mertens product inequality is supplied.  Those deterministic
inequalities remain explicit arguments in this file.
-/

/-- At the initial cutoff the damping factor is exactly one. -/
theorem caichNormalizedEnergy_initial_eq
    (ell K y₀ : ℕ) (hy₀ : 1 < y₀) (omega : Omega) :
    caichNormalizedEnergy ell K y₀ y₀ omega =
      (2 * Real.pi) * smoothEnergy omega y₀ /
        Real.log (y₀ : ℝ) := by
  have hlog : Real.log (y₀ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hy₀)).ne'
  unfold caichNormalizedEnergy
  rw [div_self hlog, Real.log_one, neg_zero, zero_div, Real.exp_zero]
  ring

/-! ## Transfer of Harper's low fractional moment -/

end Problem520
end Erdos
