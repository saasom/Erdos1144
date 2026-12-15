module

public import Erdos.Problem520.FreshExpansion
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Probability.Independence.Integration

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal symmDiff

namespace Erdos
namespace Problem520

/-!
# Orthogonality and finite maximal inequalities

This file develops the unconditional `L²` input available for interpolation
of the squarefree Rademacher partial sums.  It deliberately uses only exact
orthogonality, and therefore also records the quantitative limit of what this
method can supply on a sparse test mesh.
-/

theorem measurable_f (n : ℕ) : Measurable fun omega : Omega => f omega n := by
  by_cases hn : Squarefree n
  · simp only [f, ite_eq_left hn]
    exact Finset.measurable_fun_prod n.primeFactors fun p _ => measurable_ε p
  · simp [f, hn]

theorem integral_freshCharacter_of_nonempty (S : Finset ℕ)
    (hS : S.Nonempty) :
    ∫ omega, freshCharacter omega S ∂μ = 0 := by
  let X : S → Omega → ℝ := fun p omega => ε omega p.1
  have hX : iIndepFun X μ := by
    exact iIndepFun.precomp Subtype.val_injective iIndepFun_ε
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p => (measurable_ε p.1).aestronglyMeasurable)
  have hzero : ∏ p : S, ∫ omega, X p omega ∂μ = 0 := by
    apply Finset.prod_eq_zero (i := ⟨hS.choose, hS.choose_spec⟩)
    · exact Finset.mem_univ _
    · exact integral_ε hS.choose
  calc
    (∫ omega, freshCharacter omega S ∂μ) =
        ∫ omega, ∏ p : S, ε omega p.1 ∂μ := by
      congr 1
      funext omega
      exact (Finset.prod_coe_sort S (fun p => ε omega p)).symm
    _ = ∏ p : S, ∫ omega, X p omega ∂μ := hprod
    _ = 0 := hzero

theorem freshCharacter_mul (omega : Omega) (S T : Finset ℕ) :
    freshCharacter omega S * freshCharacter omega T =
      freshCharacter omega (S ∆ T) := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdS : Disjoint (S \ T) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
  have hdT : Disjoint (T \ S) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).1
  have hdST : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hsymm : S ∆ T = (S \ T) ∪ (T \ S) := rfl
  have hcommon : freshCharacter omega (S ∩ T) ^ 2 = 1 := by
    unfold freshCharacter
    rw [← Finset.prod_pow]
    simp
  have hcharS : freshCharacter omega S =
      freshCharacter omega (S \ T) * freshCharacter omega (S ∩ T) := by
    calc
      freshCharacter omega S =
          freshCharacter omega ((S \ T) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hS
      _ = freshCharacter omega (S \ T) *
          freshCharacter omega (S ∩ T) := by
        unfold freshCharacter
        rw [Finset.prod_union hdS]
  have hcharT : freshCharacter omega T =
      freshCharacter omega (T \ S) * freshCharacter omega (S ∩ T) := by
    calc
      freshCharacter omega T =
          freshCharacter omega ((T \ S) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hT
      _ = freshCharacter omega (T \ S) *
          freshCharacter omega (S ∩ T) := by
        unfold freshCharacter
        rw [Finset.prod_union hdT]
  have hcharSymm : freshCharacter omega (S ∆ T) =
      freshCharacter omega (S \ T) * freshCharacter omega (T \ S) := by
    calc
      freshCharacter omega (S ∆ T) =
          freshCharacter omega ((S \ T) ∪ (T \ S)) :=
        congrArg (freshCharacter omega) hsymm
      _ = freshCharacter omega (S \ T) *
          freshCharacter omega (T \ S) := by
        unfold freshCharacter
        rw [Finset.prod_union hdST]
  rw [hcharS, hcharT, hcharSymm]
  calc
    freshCharacter omega (S \ T) * freshCharacter omega (S ∩ T) *
        (freshCharacter omega (T \ S) * freshCharacter omega (S ∩ T)) =
      freshCharacter omega (S \ T) * freshCharacter omega (T \ S) *
        freshCharacter omega (S ∩ T) ^ 2 := by ring
    _ = freshCharacter omega (S \ T) * freshCharacter omega (T \ S) := by
      rw [hcommon]
      ring

/-- Exact Walsh orthogonality for the squarefree Rademacher model. -/
theorem integral_f_mul_f (m n : ℕ) :
    ∫ omega, f omega m * f omega n ∂μ =
      if Squarefree m ∧ Squarefree n ∧ m = n then 1 else 0 := by
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · simp only [f, ite_eq_left hm, ite_eq_left hn]
      change (∫ omega,
        freshCharacter omega m.primeFactors *
          freshCharacter omega n.primeFactors ∂μ) = _
      simp_rw [freshCharacter_mul]
      by_cases hmn : m = n
      · subst n
        simp [hm, freshCharacter]
      · have hpf : m.primeFactors ≠ n.primeFactors := by
          intro h
          have hprod : (∏ p ∈ m.primeFactors, p) =
              ∏ p ∈ n.primeFactors, p :=
            congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h
          exact hmn ((Nat.prod_primeFactors_of_squarefree hm).symm.trans
            (hprod.trans (Nat.prod_primeFactors_of_squarefree hn)))
        rw [ite_eq_right (by tauto)]
        exact integral_freshCharacter_of_nonempty _
          (Finset.symmDiff_nonempty.mpr hpf)
    · rw [ite_eq_right (by tauto)]
      simp_rw [f_eq_zero_of_not_squarefree _ hn]
      simp
  · rw [ite_eq_right (by tauto)]
    simp_rw [f_eq_zero_of_not_squarefree _ hm]
    simp

theorem integrable_f_mul_f (m n : ℕ) :
    Integrable (fun omega : Omega => f omega m * f omega n) μ := by
  apply Integrable.of_bound
    ((measurable_f m).mul (measurable_f n)).aestronglyMeasurable 1
  filter_upwards [] with omega
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  have hm : |f omega m| ≤ 1 := by
    by_cases h : Squarefree m
    · rw [f_eq_prod_primeFactors_of_squarefree omega h, abs_prod]
      simp
    · simp [f, h]
  have hn : |f omega n| ≤ 1 := by
    by_cases h : Squarefree n
    · rw [f_eq_prod_primeFactors_of_squarefree omega h, abs_prod]
      simp
    · simp [f, h]
  nlinarith [abs_nonneg (f omega m), abs_nonneg (f omega n)]

end Problem520
end Erdos
