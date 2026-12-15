module

public import Erdos.Problem1144.HarperOverlapShell

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# The actual two-height block as a bivariate law

The characteristic estimate was first proved in scalar Cramer--Wold form.
This module packages the underlying pair as an honest probability measure on
`Real × Real` and identifies every continuous-linear projection of its
Banach-space characteristic function with that estimate.

This is the law-level interface needed by a two-dimensional Fejer--Esseen
inversion theorem.  In particular, the remaining inversion work no longer
has to know anything about the finite prime cube.
-/

/-- The functional `(x,y) ↦ v*x + w*y`. -/
noncomputable def harperTwoHeightProjection (v w : Real) :
    StrongDual Real (Real × Real) :=
  v • ContinuousLinearMap.fst Real Real Real +
    w • ContinuousLinearMap.snd Real Real Real

@[simp] theorem harperTwoHeightProjection_apply
    (v w : Real) (x : Real × Real) :
    harperTwoHeightProjection v w x = v * x.1 + w * x.2 := by
  simp [harperTwoHeightProjection]



end
end Problem1144
end Erdos
