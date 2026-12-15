module

public import Erdos.Problem1144.HarperCandidateTranslationDiscrete

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

/-!
# Expected-square envelopes inside logarithmic bins

All interval comparisons below are comparisons of expectations. Nonnegative
complete-model pair correlations make the expected square of an interval
sum monotone under enlargement, even though the signed sums themselves need
not be monotone.
-/

theorem candidate_integral_finset_f_sq (s : Finset ℕ)
    (hs : ∀ n ∈ s, 1 ≤ n) :
    (∫ ω, (∑ n ∈ s, f ω n) ^ 2 ∂mu) =
      ∑ m ∈ s, ∑ n ∈ s, squareIndicator (m * n) := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      exact integral_f_mul_f_eq_squareIndicator (hs m hm) (hs n hn)
    · intro n _
      exact integrable_f_mul_f m n
  · intro m _
    exact integrable_finsetSum _ fun n _ ↦ integrable_f_mul_f m n

theorem candidate_integral_finset_f_sq_mono {s t : Finset ℕ}
    (hst : s ⊆ t) (ht : ∀ n ∈ t, 1 ≤ n) :
    (∫ ω, (∑ n ∈ s, f ω n) ^ 2 ∂mu) ≤
      ∫ ω, (∑ n ∈ t, f ω n) ^ 2 ∂mu := by
  rw [candidate_integral_finset_f_sq s (fun n hn ↦ ht n (hst hn)),
    candidate_integral_finset_f_sq t ht]
  calc
    _ ≤ ∑ m ∈ s, ∑ n ∈ t, squareIndicator (m * n) := by
      apply Finset.sum_le_sum
      intro m _
      exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun n _ _ ↦ squareIndicator_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun m _ _ ↦ Finset.sum_nonneg fun n _ ↦ squareIndicator_nonneg _)

theorem candidate_S_sub_eq_sum_Ioc (ω : Omega) {M N : ℕ} (hMN : M ≤ N) :
    S ω N - S ω M = ∑ n ∈ Finset.Ioc M N, f ω n := by
  have hd : Finset.Icc 1 N \ Finset.Icc 1 M = Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hs := Finset.sum_sdiff (s₁ := Finset.Icc 1 M) (f := f ω) (Finset.Icc_subset_Icc_right hMN)
  rw [hd] at hs
  unfold S
  linarith

/-- Enlarging a natural-number interval enlarges its expected squared sum. -/
theorem candidate_integral_S_sub_sq_mono {A M N B : ℕ}
    (hAM : A ≤ M) (hMN : M ≤ N) (hNB : N ≤ B) :
    (∫ ω, (S ω N - S ω M) ^ 2 ∂mu) ≤
      ∫ ω, (S ω B - S ω A) ^ 2 ∂mu := by
  simp_rw [candidate_S_sub_eq_sum_Ioc _ hMN,
    candidate_S_sub_eq_sum_Ioc _ (hAM.trans (hMN.trans hNB))]
  exact candidate_integral_finset_f_sq_mono (Finset.Ioc_subset_Ioc hAM hNB)
    (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega)

/-- The normalization may also be moved to the earlier enclosing endpoint. -/
theorem candidateLogWindowSecondMoment_mono {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    candidateLogWindowSecondMoment u v ≤ candidateLogWindowSecondMoment a b := by
  unfold candidateLogWindowSecondMoment
  simp_rw [div_pow, integral_div]
  have hmono := candidate_integral_S_sub_sq_mono
    (Nat.floor_mono (Real.exp_le_exp.mpr hau))
    (Nat.floor_mono (Real.exp_le_exp.mpr huv))
    (Nat.floor_mono (Real.exp_le_exp.mpr hvb))
  apply div_le_div₀ (integral_nonneg (fun _ ↦ sq_nonneg _)) hmono
    (sq_pos_of_pos (Real.exp_pos _))
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) 2

theorem candidate_integrable_S_sub_sq (M N : ℕ) :
    Integrable (fun ω ↦ (S ω N - S ω M) ^ 2) mu := by
  have hN := (memLp_two_iff_integrable_sq (measurable_S N).aestronglyMeasurable).mpr
    (integrable_S_sq N)
  have hM := (memLp_two_iff_integrable_sq (measurable_S M).aestronglyMeasurable).mpr
    (integrable_S_sq M)
  exact (hN.sub hM).integrable_sq

/-- A uniform normalized-process replacement bound anywhere inside one
logarithmic window. This includes the jump at zero. -/
theorem candidate_logProcess_difference_sq_le_window {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (∫ ω, (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2 ∂mu) ≤
      2 * candidateLogWindowSecondMoment a b + (b - a) ^ 2 / 2 * candidateLogSecondMoment u := by
  let r := Real.exp (-(v - u) / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrd : 1 - r ≤ (v - u) / 2 := by
    have he := Real.add_one_le_exp (-(v - u) / 2)
    dsimp only [r]
    linarith
  have hsq : (r - 1) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    have hlen : 0 ≤ b - a := by linarith
    have hsub : 0 ≤ 1 - r := by linarith
    have hmax : 1 - r ≤ (b - a) / 2 := by linarith
    nlinarith [sq_nonneg ((b - a) / 2 - (1 - r))]
  let J : Omega → ℝ := fun ω ↦
    (S ω ⌊Real.exp v⌋₊ - S ω ⌊Real.exp u⌋₊) / Real.exp (u / 2)
  have hid (ω : Omega) :
      harperCandidateLogProcess ω v - harperCandidateLogProcess ω u =
        r * J ω + (r - 1) * harperCandidateLogProcess ω u := by
    simp only [candidate_logProcess_eq_S_div_exp, J, r]
    have he : Real.exp (-(v - u) / 2) * Real.exp (v / 2) = Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [neg_div] at he
    field_simp
    rw [← he]
    ring
  have hp (ω : Omega) :
      (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2 ≤
        2 * J ω ^ 2 + (b - a) ^ 2 / 2 * harperCandidateLogProcess ω u ^ 2 := by
    rw [hid]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hJ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (J ω))
    have hA := mul_le_mul_of_nonneg_right hsq (sq_nonneg (harperCandidateLogProcess ω u))
    nlinarith [sq_nonneg (r * J ω - (r - 1) * harperCandidateLogProcess ω u)]
  have hJi : Integrable (fun ω ↦ J ω ^ 2) mu := by
    simp only [J, div_pow]
    exact (candidate_integrable_S_sub_sq _ _).div_const _
  have hAi := candidate_integrable_logProcess_sq u
  have hDi : Integrable (fun ω ↦
      (harperCandidateLogProcess ω v - harperCandidateLogProcess ω u) ^ 2) mu := by
    simpa only [show u + (v - u) = v by ring] using!
      candidate_integrable_logProcess_translation_sq (v - u) u
  have hi := integral_mono hDi ((hJi.const_mul 2).add (hAi.const_mul ((b - a) ^ 2 / 2))) hp
  change _ ≤ ∫ ω, 2 * J ω ^ 2 + (b - a) ^ 2 / 2 * harperCandidateLogProcess ω u ^ 2 ∂mu at hi
  rw [integral_add (hJi.const_mul 2) (hAi.const_mul ((b - a) ^ 2 / 2)),
    integral_const_mul, integral_const_mul] at hi
  have hwin := candidateLogWindowSecondMoment_mono hau huv hvb
  change (∫ ω, J ω ^ 2 ∂mu) ≤ candidateLogWindowSecondMoment a b at hwin
  change _ ≤ 2 * candidateLogWindowSecondMoment a b + (b - a) ^ 2 / 2 * (∫ ω, _ ∂mu)
  linarith

end Erdos.Problem1144
