module

public import Erdos.Problem520.NormalizedEnergy

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520

/-!
# An exactly normalized Parseval energy martingale

The deterministic normalizer used here is the finite Euler product

`Z(y) = ∏_{p ≤ y} (1 + 1 / p)`.

Unlike normalization by `log y`, this makes the conditional evolution of the
inverse-square smooth energy exact.  No Mertens asymptotic is involved in the
martingale identity itself.
-/

/-! ## Exact finite Walsh Parseval -/

/-! ## Euler normalizers -/

/-- Exact deterministic second-moment normalizer through prime cutoff `y`. -/
noncomputable def primeEnergyNormalizer (y : ℕ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, (1 + (p : ℝ)⁻¹)

/-- The corresponding normalizer for a fresh block `(a,b]`. -/
noncomputable def freshPrimeEnergyNormalizer (a b : ℕ) : ℝ :=
  ∏ p ∈ freshPrimes a b, (1 + (p : ℝ)⁻¹)

theorem primeEnergyNormalizer_pos (y : ℕ) :
    0 < primeEnergyNormalizer y := by
  unfold primeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity

theorem freshPrimeEnergyNormalizer_pos (a b : ℕ) :
    0 < freshPrimeEnergyNormalizer a b := by
  unfold freshPrimeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity

theorem primeEnergyNormalizer_factor {a b : ℕ} (hab : a ≤ b) :
    primeEnergyNormalizer b =
      primeEnergyNormalizer a * freshPrimeEnergyNormalizer a b := by
  unfold primeEnergyNormalizer freshPrimeEnergyNormalizer
  rw [primesBelow_succ_eq_union_freshPrimes hab]
  exact Finset.prod_union (primesBelow_succ_disjoint_freshPrimes a b)

/-! ## Exact fresh-fiber second moments -/

/-! ## Exactly normalized energy -/

end Problem520
end Erdos
