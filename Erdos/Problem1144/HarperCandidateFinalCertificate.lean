module

public import Erdos.Problem1144.HarperCandidateScheduledCompleteWhite
public import Erdos.Problem1144.HarperCandidateScheduledWhiteAssembly

/-!
# Admissible schedules for the Gaussian crossing certificate

The probability lower bound can be chosen before selecting the window or
retained fraction. The condition on κ below is sharp for the simultaneous
window and extension inequalities used in this proof.
-/

namespace Erdos.Problem1144

/-- One positive crossing mass works for all admissible schedules.
The onset of the estimate can still depend on the parameters. -/
public theorem candidate_scheduledGaussianRobustCrossing_uniform :
    ∃ p : ℝ, 0 < p ∧ ∀ α β κ ρ : ℝ,
      1 < α → α < β → β < 4 / 3 → 0 < κ → 0 < ρ → ρ ≤ 1 →
      2 < (α - 1) * κ → CandidateScheduledGaussianRobustCrossingStatement α β κ ρ p := by
  obtain ⟨p, hp, hwhite⟩ := candidate_exists_scheduled_completeWhite_crossing
  refine ⟨p, hp, ?_⟩
  intro α β κ ρ ha hab hb hk hr hr' hgap
  exact candidateScheduledGaussianRobustCrossing_of_completeWhite hab.le (ha.trans hab).le hk
    (hwhite α β κ ρ ha hab hb hk hr hr' hgap)

/-- A schedule satisfying both strict geometric requirements exists precisely
for κ above six. This characterizes the parameter range of the argument only. -/
public theorem candidate_admissible_window_iff (κ : ℝ) :
    (∃ α β : ℝ, 1 < α ∧ α < β ∧ β < 4 / 3 ∧ 2 < (α - 1) * κ) ↔ 6 < κ := by
  constructor
  · rintro ⟨α, β, ha, hab, hb, hgap⟩
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h)]
  · intro h
    have hk : 0 < κ := by linarith
    have hroom : 1 + 2 / κ < 4 / 3 := by
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ hk]
      linarith
    obtain ⟨α, ha, ha'⟩ := exists_between hroom
    obtain ⟨β, hab, hb⟩ := exists_between ha'
    exact ⟨α, β, (lt_add_of_pos_right _ (by positivity : 0 < 2 / κ)).trans ha,
      hab, hb, (div_lt_iff₀ hk).mp (by linarith)⟩

/-- Recover the original four parameters as a specialization. -/
public theorem candidate_scheduledGaussianRobustCrossing_certificate :
    ∃ p : ℝ, 0 < p ∧
      CandidateScheduledGaussianRobustCrossingStatement (7 / 6) (5 / 4) 18 (1 / 2) p := by
  obtain ⟨p, hp, h⟩ := candidate_scheduledGaussianRobustCrossing_uniform
  exact ⟨p, hp, h _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Erdos.Problem1144
