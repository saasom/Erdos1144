module

public import Erdos.Problem520.Bonami
public import Erdos.Problem520.FreshExpansion
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520

open Filtration

lemma measurable_restrict_piFinset (s : Finset ℕ) :
    Measurable[piFinset s] (s.restrict : Omega → (s → Bool)) := by
  rw [piFinset_eq_comap_restrict]
  exact Measurable.of_comap_le le_rfl

/-- A real-valued function depending on finitely many Boolean coordinates is
automatically integrable under the fair infinite product law. -/
theorem integrable_of_stronglyMeasurable_piFinset {s : Finset ℕ}
    {F : Omega → ℝ} (hF : StronglyMeasurable[piFinset s] F) :
    Integrable F μ := by
  let base : Omega := fun _ => false
  let C : ℝ := ∑ eta : s → Bool,
    |F (Function.updateFinset base s eta)|
  have hdep : DependsOn F (s : Set ℕ) :=
    hF.dependsOn_of_piFinset
  have hbound : ∀ omega : Omega, ‖F omega‖ ≤ C := by
    intro omega
    have heq : F omega =
        F (Function.updateFinset base s (s.restrict omega)) := by
      apply hdep
      intro i hi
      have hi' : i ∈ s := hi
      simp [Function.updateFinset, hi']
    rw [heq, Real.norm_eq_abs]
    exact Finset.single_le_sum
      (fun eta _heta => abs_nonneg
        (F (Function.updateFinset base s eta)))
      (Finset.mem_univ (s.restrict omega))
  apply Integrable.of_bound
    ((hF.mono (piFinset.le s)).aestronglyMeasurable) C
  exact ae_of_all μ hbound

end Problem520
end Erdos
