module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic
public import Erdos.Problem520.SmoothMartingale
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Function.Floor

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520

/-!
# Real cutoffs for smooth sums

The paper integrates the step function `z ↦ Ψ(z,y)` over the positive real
axis.  The arithmetic development uses natural cutoffs, so this file supplies
the exact bridge via the natural floor.
-/

/-- Smooth partial sum with a real cutoff.  Negative cutoffs give the empty
positive sum because `Nat.floor` is zero there. -/
noncomputable def ΨReal (omega : Omega) (z : ℝ) (y : ℕ) : ℝ :=
  Ψ omega ⌊z⌋₊ y

/-- For fixed signs, the real-cutoff smooth sum is measurable in the cutoff. -/
theorem measurable_ΨReal_cutoff (omega : Omega) (y : ℕ) :
    Measurable fun z : ℝ => ΨReal omega z y := by
  unfold ΨReal
  exact (measurable_of_countable fun n : ℕ => Ψ omega n y).comp
    Nat.measurable_floor

set_option maxHeartbeats 0 in
/-- Joint measurability in the real cutoff and the sign configuration. -/
theorem measurable_ΨReal_joint (y : ℕ) :
    Measurable fun x : ℝ × Omega => ΨReal x.2 x.1 y := by
  have hNat : Measurable fun x : ℕ × Omega => Ψ x.2 x.1 y := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((stronglyMeasurable_Ψ_filtration n y).mono
      (εFiltration.le y)).measurable
  exact hNat.comp
    ((Nat.measurable_floor.comp measurable_fst).prodMk measurable_snd)

end Problem520
end Erdos
