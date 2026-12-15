module

public import Erdos.Problem520.HarperFiniteSlicing

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem520

/-!
# Summable relative errors for scheduled product cells

The absolute strong-frequency replacement error is not merely smaller than
the Gaussian mass of a moderate lattice cell.  It is smaller by another
factor equal to the cell width `(j+1)⁻²`.  These relative losses are
summable, so their product is bounded by `exp 2`, independently of the path
length.  This is the constant-strength form needed by finite slicing.
-/

private theorem eventually_const_mul_pow_le_exp_quarter_nat_product
    (A : ℝ) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      A * (j : ℝ) ^ d ≤ Real.exp ((j : ℝ) / 4) := by
  have ht : Tendsto
      (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x) / x ^ (d : ℝ))
      atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (d : ℝ) (1 / 4 : ℝ) (by norm_num)
  have htNat := ht.comp tendsto_natCast_atTop_atTop
  filter_upwards [htNat.eventually (eventually_ge_atTop A),
      eventually_ge_atTop (1 : ℕ)] with j hj hjOne
  have hjPos : (0 : ℝ) < j := by positivity
  have hden : 0 < (j : ℝ) ^ d := by positivity
  change A ≤ Real.exp ((1 / 4 : ℝ) * (j : ℝ)) /
    (j : ℝ) ^ (d : ℝ) at hj
  rw [Real.rpow_natCast] at hj
  rw [le_div_iff₀ hden] at hj
  calc
    A * (j : ℝ) ^ d ≤ Real.exp ((1 / 4 : ℝ) * (j : ℝ)) := hj
    _ = Real.exp ((j : ℝ) / 4) := by
      congr 1
      ring

/-- The replacement budget is eventually at most one cell-width times the
elementary Gaussian lower bound. -/
theorem eventually_harperScheduledStrongBudget_le_width_mul_relativeGaussianMass :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℝ,
      |a| + 1 ≤ (1 / 4 : ℝ) * Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
        260 / harperScheduledStrongComparisonFrequency j ≤
          harperScheduledRelativeIntervalWidth j *
            ((harperScheduledRelativeIntervalWidth j / 2) *
              Real.exp (-2 * (|a| + 1) ^ 2)) := by
  have hpoly :=
    eventually_const_mul_pow_le_exp_quarter_nat_product (8320 : ℝ) 4
  filter_upwards [hpoly, eventually_ge_atTop (1 : ℕ)] with j hpolyJ hjOne
  intro a ha
  let n : ℝ := ((2 ^ j : ℕ) : ℝ)
  let D : ℝ := (((j + 1 : ℕ) : ℝ) ^ 2)
  let q : ℝ := 2 * (|a| + 1) ^ 2
  let T : ℝ := harperScheduledStrongComparisonFrequency j
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hnPos : 0 < n := by dsimp [n]; positivity
  have hDPos : 0 < D := by dsimp [D]; positivity
  have hTPos : 0 < T := by
    dsimp [T]
    exact harperScheduledStrongComparisonFrequency_pos j
  have hjCast : ((j : ℝ) + 1) ≤ 2 * (j : ℝ) := by
    exact_mod_cast (show j + 1 ≤ 2 * j by omega)
  have hpoly' : 520 * D ^ 2 ≤ Real.exp ((j : ℝ) / 4) := by
    calc
      520 * D ^ 2 = 520 * (((j : ℝ) + 1) ^ 4) := by
        dsimp [D]
        push_cast
        ring
      _ ≤ 520 * (2 * (j : ℝ)) ^ 4 := by gcongr
      _ = 8320 * (j : ℝ) ^ 4 := by ring
      _ ≤ Real.exp ((j : ℝ) / 4) := hpolyJ
  have hjnNat : j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
  have hjn : (j : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hjnNat
  have hpolyN : 520 * D ^ 2 ≤ Real.exp (n / 4) :=
    hpoly'.trans (Real.exp_le_exp.mpr (by linarith))
  have hsqrtSq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  have haNonneg : 0 ≤ |a| + 1 := by positivity
  have hrightNonneg : 0 ≤ (1 / 4 : ℝ) * Real.sqrt n := by positivity
  have haSq : (|a| + 1) ^ 2 ≤
      ((1 / 4 : ℝ) * Real.sqrt n) ^ 2 :=
    (sq_le_sq₀ haNonneg hrightNonneg).2 (by simpa only [n] using! ha)
  have hq : q ≤ n / 8 := by
    dsimp [q]
    nlinarith
  have hexpQ : Real.exp q ≤ Real.exp (n / 8) :=
    Real.exp_le_exp.mpr hq
  have hlog : (3 / 8 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt ((by norm_num : (3 / 8 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9)
  have hTexp : Real.exp (Real.log 2 * n) = T := by
    dsimp [n, T, harperScheduledStrongComparisonFrequency]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hcross : 520 * D ^ 2 * Real.exp q ≤ T := by
    calc
      520 * D ^ 2 * Real.exp q ≤
          Real.exp (n / 4) * Real.exp q := by gcongr
      _ ≤ Real.exp (n / 4) * Real.exp (n / 8) := by gcongr
      _ = Real.exp ((3 / 8 : ℝ) * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (Real.log 2 * n) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hn0)
      _ = T := hTexp
  have hdenPos : 0 < 2 * D ^ 2 * Real.exp q := by positivity
  have hdiv : 260 / T ≤ 1 / (2 * D ^ 2 * Real.exp q) := by
    apply (div_le_div_iff₀ hTPos hdenPos).2
    convert! hcross using 1 <;> ring
  calc
    260 / harperScheduledStrongComparisonFrequency j = 260 / T := rfl
    _ ≤ 1 / (2 * D ^ 2 * Real.exp q) := hdiv
    _ = harperScheduledRelativeIntervalWidth j *
        ((harperScheduledRelativeIntervalWidth j / 2) *
          Real.exp (-2 * (|a| + 1) ^ 2)) := by
      dsimp only [harperScheduledRelativeIntervalWidth, D, q]
      rw [show -2 * (|a| + 1) ^ 2 = -(2 * (|a| + 1) ^ 2) by ring,
        Real.exp_neg]
      field_simp [Real.exp_ne_zero]

theorem sum_range_harperScheduledRelativeIntervalWidth_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, harperScheduledRelativeIntervalWidth j) ≤ 2 := by
  have hstrong : ∀ m : ℕ, m ≠ 0 →
      (∑ j ∈ Finset.range m,
        harperScheduledRelativeIntervalWidth j) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => exact (hm rfl).elim
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst m
          norm_num [harperScheduledRelativeIntervalWidth]
        · have ihm := ih hm0
          rw [Finset.sum_range_succ]
          have hmpos : (0 : ℝ) < m := by positivity
          have hsuccpos : (0 : ℝ) < m + 1 := by positivity
          have hcell : harperScheduledRelativeIntervalWidth m ≤
              1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            unfold harperScheduledRelativeIntervalWidth
            push_cast
            calc
              (((m : ℝ) + 1) ^ 2)⁻¹ ≤
                  ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
                simpa only [one_div] using!
                  one_div_le_one_div_of_le (mul_pos hmpos hsuccpos)
                    (by nlinarith)
              _ = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
                field_simp
                ring
          calc
            (∑ j ∈ Finset.range m,
                harperScheduledRelativeIntervalWidth j) +
                  harperScheduledRelativeIntervalWidth m ≤
                (2 - 1 / (m : ℝ)) +
                  (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
              add_le_add ihm hcell
            _ = 2 - 1 / (((m + 1 : ℕ) : ℝ)) := by ring
  by_cases hn : n = 0
  · subst n
    simp
  exact (hstrong n hn).trans (sub_le_self _ (by positivity))

theorem sum_fin_harperScheduledRelativeIntervalWidth_le_two
    (start n : ℕ) :
    (∑ i : Fin n, harperScheduledRelativeIntervalWidth (start + (i : ℕ))) ≤ 2 := by
  have hsplit := Finset.sum_range_add harperScheduledRelativeIntervalWidth start n
  have hfirst : 0 ≤ ∑ j ∈ Finset.range start,
      harperScheduledRelativeIntervalWidth j :=
    Finset.sum_nonneg fun j _ ↦ (harperScheduledRelativeIntervalWidth_pos j).le
  calc
    (∑ i : Fin n,
        harperScheduledRelativeIntervalWidth (start + (i : ℕ))) =
        ∑ i ∈ Finset.range n,
          harperScheduledRelativeIntervalWidth (start + i) :=
      Fin.sum_univ_eq_sum_range
        (fun i ↦ harperScheduledRelativeIntervalWidth (start + i)) n
    _ ≤ (∑ j ∈ Finset.range start,
          harperScheduledRelativeIntervalWidth j) +
          ∑ i ∈ Finset.range n,
            harperScheduledRelativeIntervalWidth (start + i) :=
      le_add_of_nonneg_left hfirst
    _ = ∑ j ∈ Finset.range (start + n),
        harperScheduledRelativeIntervalWidth j := hsplit.symm
    _ ≤ 2 := sum_range_harperScheduledRelativeIntervalWidth_le_two _

/-- The product of all one-block relative losses is uniformly bounded,
independently of the starting block and the number of coordinates. -/
theorem prod_one_add_harperScheduledRelativeIntervalWidth_le_exp_two
    (start n : ℕ) :
    (∏ i : Fin n,
      (1 + harperScheduledRelativeIntervalWidth (start + (i : ℕ)))) ≤
        Real.exp 2 := by
  calc
    (∏ i : Fin n,
        (1 + harperScheduledRelativeIntervalWidth (start + (i : ℕ)))) ≤
        ∏ i : Fin n,
          Real.exp (harperScheduledRelativeIntervalWidth (start + (i : ℕ))) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact add_nonneg zero_le_one
          (harperScheduledRelativeIntervalWidth_pos
            (start + (i : ℕ))).le
      · intro i hi
        simpa only [add_comm] using!
          Real.add_one_le_exp
            (harperScheduledRelativeIntervalWidth (start + (i : ℕ)))
    _ = Real.exp (∑ i : Fin n,
        harperScheduledRelativeIntervalWidth (start + (i : ℕ))) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr
      (sum_fin_harperScheduledRelativeIntervalWidth_le_two start n)

end Problem520
end Erdos
