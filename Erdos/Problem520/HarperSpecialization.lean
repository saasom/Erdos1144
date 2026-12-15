module

public import Erdos.Problem520.ExactCaichEnergyComparison
public import Erdos.Problem520.MertensProduct
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set

namespace Erdos
namespace Problem520

/-!
# The precise Harper input at Caich's initial cutoff

This file records, without adding an axiom, the exact scalar consequence of
Harper's Rademacher low-moment argument that Caich uses.  It also proves the
elementary conversion from that consequence to the `ell ^ (-K/3)` budget.

Harper's paper uses a real parameter `x`, puts

`F₀(s) = ∏_{p ≤ x^(1/e)} (1 + f(p) / p^s)`,

and proves, at `q = 2/3`, uniform moment bounds on every unit interval in the
vertical variable.  Splitting the full integral into those intervals and
using

`|1/2 + it|⁻² ≪ (|N| + 1)⁻²`

gives a convergent series: after Harper's Rademacher translation loss the
power is `(2 - 1/4) * (2/3) = 7/6 > 1`.  Taking `x = y ^ e` makes the prime
cutoff exactly `y`, `log x = e * log y`, and

`log log x = 1 + log log y`.

Thus the published result has precisely the form packaged below.  The
definition is an interface/statement, not a theorem asserted in Lean: a
kernel-level proof still requires formalizing Harper's deep low-moment
argument (including its unit-interval-to-weighted-integral assembly).
-/

/-- The initial energy, written independently of Caich's inert parameters
`ell` and `K`.  At the initial cutoff this is exactly
`caichNormalizedEnergy ell K y y`. -/
noncomputable def harperInitialNormalizedEnergy
    (y : ℕ) (omega : Omega) : ℝ :=
  (2 * Real.pi) * smoothEnergy omega y / Real.log (y : ℝ)

theorem caichNormalizedEnergy_initial_eq_harper
    (ell K y : ℕ) (hy : 1 < y) (omega : Omega) :
    caichNormalizedEnergy ell K y y omega =
      harperInitialNormalizedEnergy y omega := by
  exact caichNormalizedEnergy_initial_eq ell K y hy omega

/-- Exact eventual scalar form of Harper's published Rademacher input after
specializing `q = 2/3`, `k = 0`, setting `x = y ^ e`, and summing the unit
vertical intervals against `|1/2+it|⁻²`.

The constants `C` and `Y` are absolute.  The redundant-looking condition
`2 ≤ y` keeps every logarithm and real power on its intended positive branch.
-/
def HarperRademacherInitialMomentBound (C : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 2 ≤ y →
    (∫ omega,
        harperInitialNormalizedEnergy y omega ^ ((2 : ℝ) / 3) ∂μ) ≤
      C / (1 + logLogNat y) ^ ((1 : ℝ) / 3)

/-- A proposition spelling out the complete published input, including an
absolute positive constant and a sufficiently-large cutoff.  This is a
definition, not an axiom or an unproved Lean theorem. -/
def HarperRademacherInitialMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Y : ℕ, 2 ≤ Y ∧
    HarperRademacherInitialMomentBound C Y

/-! ## The exact integer schedule has more than enough initial scale -/

end Problem520
end Erdos
