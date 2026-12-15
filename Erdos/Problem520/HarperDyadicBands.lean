module

public import Erdos.Problem520.HarperRestrictedVerticalSet
public import Mathlib.Data.Nat.Log

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520

/-!
# Dyadic decomposition of the central Rademacher shell

At height `|t|` the Rademacher Gaussian comparison must discard a number of
early prime blocks proportional to `log (1 / |t|)`.  Dyadic bands expose the
compensating length `2^-d`; the finite weighted geometric bounds below make
the total cost uniform.
-/

/-- Radius of the `d`-th nested central interval.  Thus radius zero is
`1/2`, the edge of the central unit shell. -/
noncomputable def harperDyadicRadius (d : Nat) : Real :=
  1 / (2 : Real) ^ (d + 1)

/-- One signed dyadic annulus between consecutive radii. -/
noncomputable def harperSignedDyadicBand
    (positive : Bool) (d : Nat) : Set Real :=
  if positive then Ioc (harperDyadicRadius (d + 1)) (harperDyadicRadius d)
  else Ico (-harperDyadicRadius d) (-harperDyadicRadius (d + 1))

theorem measurableSet_harperSignedDyadicBand
    (positive : Bool) (d : Nat) :
    MeasurableSet (harperSignedDyadicBand positive d) := by
  cases positive <;> simp [harperSignedDyadicBand]

theorem harperDyadicRadius_pos (d : Nat) :
    0 < harperDyadicRadius d := by
  unfold harperDyadicRadius
  positivity

theorem harperDyadicRadius_succ (d : Nat) :
    harperDyadicRadius (d + 1) = harperDyadicRadius d / 2 := by
  unfold harperDyadicRadius
  rw [pow_succ]
  ring

theorem harperDyadicRadius_succ_le (d : Nat) :
    harperDyadicRadius (d + 1) ≤ harperDyadicRadius d := by
  rw [harperDyadicRadius_succ]
  have h := harperDyadicRadius_pos d
  linarith

/-- Each signed band has exactly the next dyadic radius as its length. -/
theorem volume_real_harperSignedDyadicBand
    (positive : Bool) (d : Nat) :
    volume.real (harperSignedDyadicBand positive d) =
      harperDyadicRadius (d + 1) := by
  cases positive with
  | false =>
      simp only [harperSignedDyadicBand, Bool.false_eq_true, ite_false,
        Measure.real, Real.volume_Ico]
      rw [ENNReal.toReal_ofReal]
      rw [harperDyadicRadius_succ]
      ring
      have h := harperDyadicRadius_succ_le d
      linarith
  | true =>
      simp only [harperSignedDyadicBand, ite_true, Measure.real,
        Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal]
      rw [harperDyadicRadius_succ]
      ring
      exact sub_nonneg.mpr (harperDyadicRadius_succ_le d)

theorem harperSignedDyadicBand_finite
    (positive : Bool) (d : Nat) :
    volume (harperSignedDyadicBand positive d) ≠ ∞ := by
  cases positive <;>
    simp [harperSignedDyadicBand, Real.volume_Ioc, Real.volume_Ico]

/-- The unresolved interval after the first `m` signed dyadic bands. -/
noncomputable def harperDyadicCore (m : Nat) : Set Real :=
  Icc (-harperDyadicRadius m) (harperDyadicRadius m)

theorem measurableSet_harperDyadicCore (m : Nat) :
    MeasurableSet (harperDyadicCore m) := by
  exact measurableSet_Icc

theorem harperDyadicCore_finite (m : Nat) :
    volume (harperDyadicCore m) ≠ ∞ := by
  simp [harperDyadicCore, Real.volume_Icc]

theorem volume_real_harperDyadicCore (m : Nat) :
    volume.real (harperDyadicCore m) = 2 * harperDyadicRadius m := by
  simp only [harperDyadicCore, Measure.real, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal]
  · ring
  · have h := harperDyadicRadius_pos m
    linarith

/-- The unresolved central core has exactly dyadic length `2^-m`. -/
theorem volume_real_harperDyadicCore_eq_inv_two_pow (m : Nat) :
    volume.real (harperDyadicCore m) = 1 / (2 : Real) ^ m := by
  rw [volume_real_harperDyadicCore]
  unfold harperDyadicRadius
  rw [pow_succ]
  ring

/-- Stopping at the binary ceiling logarithm leaves a core of length at
most `1 / n`.  The stronger `clog n` cutoff makes the final Jensen remainder
harmless. -/
theorem volume_real_harperDyadicCore_clog_le_inv
    {n : Nat} (hn : 1 ≤ n) :
    volume.real (harperDyadicCore (Nat.clog 2 n)) ≤ 1 / (n : Real) := by
  rw [volume_real_harperDyadicCore_eq_inv_two_pow]
  have hnPowNat : n ≤ 2 ^ Nat.clog 2 n :=
    Nat.le_pow_clog (by norm_num) n
  have hnPowReal : (n : Real) ≤ (2 : Real) ^ Nat.clog 2 n := by
    exact_mod_cast hnPowNat
  exact one_div_le_one_div_of_le (by exact_mod_cast hn) hnPowReal

/-- Refining the unresolved core by one scale gives exactly the two next
signed bands and the next core, with the half-open conventions assigning
every boundary once. -/
theorem harperDyadicCore_split (d : Nat) :
    harperDyadicCore d =
      harperSignedDyadicBand false d ∪
        harperDyadicCore (d + 1) ∪
          harperSignedDyadicBand true d := by
  ext t
  simp only [harperDyadicCore, harperSignedDyadicBand,
    Bool.false_eq_true, ite_false, ite_true,
    Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, Set.mem_union]
  rw [harperDyadicRadius_succ]
  have hr := harperDyadicRadius_pos d
  constructor
  · intro ht
    by_cases hleft : t < -(harperDyadicRadius d / 2)
    · exact Or.inl (Or.inl ⟨ht.1, hleft⟩)
    · by_cases hright : t ≤ harperDyadicRadius d / 2
      · exact Or.inl (Or.inr ⟨by linarith, hright⟩)
      · exact Or.inr ⟨by linarith, ht.2⟩
  · rintro ((ht | ht) | ht)
    · exact ⟨ht.1, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, ht.2⟩

/-- Finite geometric mass, in the normalization naturally supplied by the
two signed bands. -/
theorem sum_range_inv_two_pow_le_two (m : Nat) :
    (∑ d ∈ Finset.range m, (1 / 2 : Real) ^ d) ≤ 2 := by
  exact sum_le_hasSum (Finset.range m)
    (fun d _hd => by positivity) hasSum_geometric_two

end Problem520
end Erdos
