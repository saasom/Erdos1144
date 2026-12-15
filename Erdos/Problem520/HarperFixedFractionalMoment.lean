module

public import Erdos.Problem520.HarperWeightedAssembly

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set

namespace Erdos
namespace Problem520

/-!
# The fixed `2/3` good--bad moment split

This file records the direct good--bad algebra at the target exponent.  It is
a useful endpoint once the bad event is polynomially small.  In the sharp
Harper route the fair-measure bad event is only exponentially small in the
barrier parameter, so `HarperFractionalRecursion` supplies the genuine
iteration through exponents tending to one.
-/

theorem integral_rpow_twoThird_le_rpow_integral
    {alpha : Type*} [MeasurableSpace alpha] {nu : Measure alpha}
    [IsProbabilityMeasure nu] {Z : alpha -> Real}
    (hZ : Integrable Z nu) (hZnonneg : forall omega, 0 <= Z omega) :
    (integral nu (fun omega => Z omega ^ harperTwoThird)) <=
      (integral nu Z) ^ harperTwoThird := by
  let g : Real -> Real := fun x => x ^ harperTwoThird
  have hZq : Integrable (g ∘ Z) nu := by
    simpa only [g, Function.comp_apply] using!
      integrable_rpow_of_integrable_nonneg hZ hZnonneg
        (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
  have hJ :=
    (Real.concaveOn_rpow
      (by norm_num [harperTwoThird])
      (by norm_num [harperTwoThird])).le_map_integral
      (Real.continuous_rpow_const
        (by norm_num [harperTwoThird])).continuousOn
      isClosed_Ici (ae_of_all nu hZnonneg) hZ hZq
  simpa only [g, Function.comp_apply] using! hJ

end Problem520
end Erdos
