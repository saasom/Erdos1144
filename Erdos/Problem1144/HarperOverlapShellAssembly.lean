module

public import Erdos.Problem1144.HarperGaussianSuffixBallot

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Rooted overlap-shell assembly

This module combines the two genuinely different prefix scales in Harper's
separated-height argument.  On shell `q`, the rooted-density pinch is taken
after `q+1` common-history blocks.  The two-walk suffix may begin later, after
`d` blocks, leaving an unrestricted oscillatory buffer between the two.
-/

/-! ## Natural-coherence shell bound -/

/-- Shell integration cancels the natural rooted factor `2^(q+1)` against
the dyadic shell width, without changing the suffix factor. -/
theorem integral_harper1144OverlapShell_le_of_naturalRooted_bound
    (q start d m : Nat) (C : Real) (hC : 0 <= C)
    (f : Real × Real -> Real) (hfNonneg : ∀ ts, 0 <= f ts)
    (hpoint : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q ->
        f ts <= C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) :
    (∫ ts in harper1144OverlapShell q, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
      (2 * C / 3) * (4 : Real) ^ start /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  let M : Real := C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
    ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu (harper1144OverlapShell q) < ∞ :=
    measure_lt_top _ _
  have hnorm :
      ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ <=
        M * mu.real (harper1144OverlapShell q) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hpoint ts hts
  have hintegralNonneg :
      0 <= ∫ ts in harper1144OverlapShell q, f ts ∂mu :=
    integral_nonneg_of_ae (ae_of_all _ fun ts => hfNonneg ts)
  have hmeasure := measureReal_harper1144OverlapShell_le q
  have hMnonneg : 0 <= M := by
    dsimp only [M]
    positivity
  calc
    (∫ ts in harper1144OverlapShell q, f ts ∂
        (volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts in harper1144OverlapShell q, f ts ∂mu := by rfl
    _ <= ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hintegralNonneg]
    _ <= M * mu.real (harper1144OverlapShell q) := hnorm
    _ <= M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [mu, nu] using! hmeasure)
        hMnonneg
    _ = (2 * C / 3) * (4 : Real) ^ start /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      dsimp only [M]
      have hpow : (2 : Real) ^ q ≠ 0 := by positivity
      rw [pow_succ]
      field_simp

/-- The elementary choice `d=q+1`, `m=n-(q+1)` converts the natural suffix
factor into the summable overlap-shell weight, away from the final shell. -/
theorem harper1144_naturalShell_numeric_le_weight
    {n q : Nat} (hq : q + 2 <= n) :
    (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
          ((n - (q + 1) : Nat) : Real)⁻¹) <=
      8 * harper1144OverlapShellWeight n q := by
  let a : Real := ((q + 1 : Nat) : Real)
  let m : Real := ((n - (q + 1) : Nat) : Real)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hmNat : 0 < n - (q + 1) := by omega
  have hm : 0 < m := by
    change (0 : Real) < ((n - (q + 1) : Nat) : Real)
    exact_mod_cast hmNat
  have hmOne : 1 <= m := by
    change (1 : Real) <= ((n - (q + 1) : Nat) : Real)
    exact_mod_cast hmNat
  have hqLinear : ((q + 2 : Nat) : Real) <= 2 * a := by
    dsimp only [a]
    exact_mod_cast (show q + 2 <= 2 * (q + 1) by omega)
  have hqSquare :
      (((q + 2 : Nat) : Real) ^ (2 : Nat)) <= 4 * a ^ (2 : Nat) := by
    nlinarith [sq_nonneg (((q + 2 : Nat) : Real)), sq_nonneg a]
  have htailNat : n - q + 1 = (n - (q + 1)) + 2 := by omega
  have htail : ((n - q + 1 : Nat) : Real) = m + 2 := by
    dsimp only [m]
    exact_mod_cast htailNat
  have hmInvLe : m⁻¹ <= 1 := (inv_le_one₀ hm).2 hmOne
  have hinvTail : m⁻¹ <= 3 * (m + 2)⁻¹ := by
    rw [show 3 * (m + 2)⁻¹ = 3 / (m + 2) by
      rw [div_eq_mul_inv]]
    apply (le_div_iff₀ (by linarith : 0 < m + 2)).2
    have hmne : m ≠ 0 := ne_of_gt hm
    have hid : m⁻¹ * (m + 2) = 1 + 2 * m⁻¹ := by
      field_simp
    rw [hid]
    linarith
  unfold harper1144OverlapShellWeight
  calc
    (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
          ((n - (q + 1) : Nat) : Real)⁻¹) <=
        (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((4 * (((q + 1 : Nat) : Real) ^ (2 : Nat))) *
          (3 * ((((n - q + 1 : Nat) : Real)))⁻¹)) := by
      have hleft : 0 <= (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) := by positivity
      apply mul_le_mul_of_nonneg_left _ hleft
      apply mul_le_mul hqSquare (by simpa only [htail] using! hinvTail)
        (by positivity) (by positivity)
    _ = 8 *
        ((((q + 1 : Nat) : Real) ^ (2 : Nat)) *
          (((n - (q + 1) : Nat) : Real) + 2))⁻¹ := by
      rw [htail]
      field_simp
      ring
    _ = 8 *
        ((((q + 1 : Nat) : Real) ^ (2 : Nat)) *
          ((n - q + 1 : Nat) : Real))⁻¹ := by rw [htail]

/-- Integrating a uniform nonnegative pointwise bound over one dyadic shell
costs only the shell's explicit width. -/
theorem integral_harper1144OverlapShell_le_of_bound
    (q : Nat) (M : Real) (hM : 0 <= M)
    (f : Real × Real -> Real) (hfNonneg : ∀ ts, 0 <= f ts)
    (hpoint : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q -> f ts <= M) :
    (∫ ts in harper1144OverlapShell q, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
      M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu (harper1144OverlapShell q) < ∞ :=
    measure_lt_top _ _
  have hnorm :
      ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ <=
        M * mu.real (harper1144OverlapShell q) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hpoint ts hts
  have hintegralNonneg :
      0 <= ∫ ts in harper1144OverlapShell q, f ts ∂mu :=
    integral_nonneg_of_ae (ae_of_all _ fun ts => hfNonneg ts)
  have hmeasure := measureReal_harper1144OverlapShell_le q
  calc
    (∫ ts in harper1144OverlapShell q, f ts ∂
        (volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts in harper1144OverlapShell q, f ts ∂mu := by rfl
    _ <= ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hintegralNonneg]
    _ <= M * mu.real (harper1144OverlapShell q) := hnorm
    _ <= M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mu, nu] using! hmeasure) hM

end

end Problem1144
end Erdos
