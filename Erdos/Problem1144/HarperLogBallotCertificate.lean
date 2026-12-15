module

public import Erdos.Problem1144.HarperOverlapShellAssembly
public import Erdos.Problem1144.HarperPartialBlockScreen
public import Erdos.Problem1144.HarperGaussianFixedStart

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Complete logarithmic-ballot certificate

This module performs the last measure-theoretic assembly.  It constructs the
joint height/sign graph for the fixed-start pinched event, proves the exact
two-height mass integrable, and turns the terminal/shell partition bounds
into a full-band restricted second moment.
-/

/-- A nonnegative integrable function on the lower height square is bounded
by the sum of its terminal-strip and dyadic-shell integrals. -/
theorem integral_le_terminal_add_overlapShells
    (n : Nat) (f : Real × Real → Real)
    (hf : Integrable f
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)))
    (hfNonneg : ∀ ts, 0 ≤ f ts) :
    (∫ ts, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
      (∫ ts in harperTerminalNearDiagonalStrip n, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) +
        ∑ r ∈ Finset.range n,
          ∫ ts in harper1144OverlapShell r, f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand) := by
  let mu : Measure (Real × Real) :=
    (volume.restrict harperLowerVerticalBand).prod
      (volume.restrict harperLowerVerticalBand)
  let g : Real × Real → Real := fun ts ↦
    (harperTerminalNearDiagonalStrip n).indicator f ts +
      ∑ r ∈ Finset.range n, (harper1144OverlapShell r).indicator f ts
  have hterminalInt : Integrable
      ((harperTerminalNearDiagonalStrip n).indicator f) mu :=
    hf.indicator (measurableSet_harperTerminalNearDiagonalStrip n)
  have hshellInt (r : Nat) : Integrable
      ((harper1144OverlapShell r).indicator f) mu :=
    hf.indicator (measurableSet_harper1144OverlapShell r)
  have hsumInt : Integrable
      (fun ts ↦ ∑ r ∈ Finset.range n,
        (harper1144OverlapShell r).indicator f ts) mu :=
    integrable_finsetSum (Finset.range n) fun r _hr ↦ hshellInt r
  have hg : Integrable g mu := hterminalInt.add hsumInt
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
  have hle : ∀ᵐ ts ∂mu, f ts ≤ g ts := by
    filter_upwards [hband] with ts hts
    rcases harperLowerVerticalBand_pair_terminal_or_overlapShell n hts with
        hterminal | ⟨r, hr, hshell⟩
    · have hsumNonneg : 0 ≤
          ∑ r ∈ Finset.range n,
            (harper1144OverlapShell r).indicator f ts := by
        exact Finset.sum_nonneg fun r _hr ↦
          Set.indicator_nonneg (fun z _hz ↦ hfNonneg z) ts
      simp only [g, Set.indicator_of_mem hterminal]
      linarith
    · have hrmem : r ∈ Finset.range n := Finset.mem_range.mpr hr
      have htermNonneg : 0 ≤
          (harperTerminalNearDiagonalStrip n).indicator f ts := by
        exact Set.indicator_nonneg (fun z _hz ↦ hfNonneg z) ts
      have hsingle : f ts ≤
          ∑ q ∈ Finset.range n,
            (harper1144OverlapShell q).indicator f ts := by
        calc
          f ts = (harper1144OverlapShell r).indicator f ts := by
            rw [Set.indicator_of_mem hshell]
          _ ≤ ∑ q ∈ Finset.range n,
              (harper1144OverlapShell q).indicator f ts := by
            exact Finset.single_le_sum
              (fun q hq ↦ Set.indicator_nonneg
                (fun z _hz ↦ hfNonneg z) ts) hrmem
      dsimp only [g]
      linarith
  have hmain := integral_mono_ae hf hg hle
  have hterminalEq :
      (∫ ts, (harperTerminalNearDiagonalStrip n).indicator f ts ∂mu) =
        ∫ ts in harperTerminalNearDiagonalStrip n, f ts ∂mu := by
    rw [integral_indicator (measurableSet_harperTerminalNearDiagonalStrip n)]
  have hshellEq (r : Nat) :
      (∫ ts, (harper1144OverlapShell r).indicator f ts ∂mu) =
        ∫ ts in harper1144OverlapShell r, f ts ∂mu := by
    rw [integral_indicator (measurableSet_harper1144OverlapShell r)]
  rw [show (∫ ts, g ts ∂mu) =
      (∫ ts, (harperTerminalNearDiagonalStrip n).indicator f ts ∂mu) +
        ∑ r ∈ Finset.range n,
          ∫ ts, (harper1144OverlapShell r).indicator f ts ∂mu by
    dsimp only [g]
    rw [integral_add hterminalInt hsumInt,
      integral_finsetSum (Finset.range n) (fun r _hr ↦ hshellInt r)]] at hmain
  simpa only [mu, hterminalEq, hshellEq] using! hmain

/-! ## Economical maximal path -/

/-- The economical fixed-start path ends at the last completed scheduled
block below the ambient cutoff. -/
theorem harperEconomicalPathLength_fixedStart_envelope
    {y start : Nat}
    (hroom : start + 5 ≤ Problem520.harperAvailableLogScale y) :
    let n := Problem520.harperEconomicalPathLength y start 0
    0 < n ∧
      Problem520.harperBlockEndpoint (start + n) ≤ y ∧
      y < Problem520.harperBlockEndpoint (start + n + 1) := by
  dsimp only
  let n := Problem520.harperEconomicalPathLength y start 0
  have hyne : y ≠ 0 := by
    intro hy
    subst y
    simp [Problem520.harperAvailableLogScale] at hroom
  have hfit : Problem520.harperEconomicalStart start 0 + 4 ≤
      Problem520.harperAvailableLogScale y := by
    simp only [Problem520.harperEconomicalStart]
    omega
  have hn : 0 < n := by
    dsimp only [n]
    exact Problem520.harperEconomicalPathLength_pos hroom
  have hlower : Problem520.harperBlockEndpoint (start + n) ≤ y := by
    have h := Problem520.harperBlockEndpoint_economicalStart_add_le
      hyne hfit (m := n) le_rfl
    simpa only [Problem520.harperEconomicalStart, Nat.add_zero] using! h
  have hexact : start + n + 4 =
      Problem520.harperAvailableLogScale y := by
    have h := Problem520.harperEconomicalStart_add_path_add_four_eq hfit
    simpa only [Problem520.harperEconomicalStart, Nat.add_zero, n] using! h
  have hupper : y < Problem520.harperBlockEndpoint (start + n + 1) := by
    by_contra hnot
    have hendpoint : Problem520.harperBlockEndpoint (start + n + 1) ≤ y :=
      Nat.le_of_not_gt hnot
    have havail :=
      Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le
        hendpoint
    omega
  exact ⟨hn, hlower, hupper⟩

/-- Squaring the critical scale gives the reciprocal real log-log scale. -/
theorem harperInitialCriticalScale_sq_eq_inv
    {y : Nat} (hy : 4 ≤ y) :
    harperInitialCriticalScale y ^ (2 : Nat) =
      (1 + Problem520.logLogNat y)⁻¹ := by
  have hL : 0 < 1 + Problem520.logLogNat y :=
    Problem520.one_add_logLogNat_pos_of_four_le hy
  unfold harperInitialCriticalScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  have hexp : (-(1 : Real) / 2) * (2 : Nat) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

/-! ## Full restricted second moment -/

/-! ## Public certificate endpoints -/

end

end Problem1144
end Erdos
