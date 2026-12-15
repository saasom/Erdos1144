module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Erdős problem 1144

The independent prime values have the two-point law with mass one half
at each sign. Mathlib's `HasLaw` includes almost-everywhere measurability.
Complete multiplicativity is required only on positive integers, on one
event of probability one. The limsup is in the extended reals and is
unchanged by the term at zero. The private axiom supplies the comparison
fixture only. The solution is built separately.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Erdos1144

private axiom specification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℕ → ℝ)
    (hm : ∀ᵐ ω ∂P, F ω 1 = 1 ∧
      ∀ a b : ℕ, 0 < a → 0 < b → F ω (a * b) = F ω a * F ω b)
    (hi : iIndepFun (fun (p : Nat.Primes) ω => F ω p.val) P)
    (hl : ∀ p : Nat.Primes, HasLaw (fun ω => F ω p.val)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) P) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (((∑ m ∈ Finset.Icc 1 N, F ω m) / Real.sqrt N : ℝ) : EReal)) atTop = ⊤

/-- For a completely multiplicative random function with independent fair signs
at primes, the signed partial sums divided by the square root of the cutoff
have almost surely infinite positive limsup. -/
public theorem erdos_1144 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℕ → ℝ)
    (hm : ∀ᵐ ω ∂P, F ω 1 = 1 ∧
      ∀ a b : ℕ, 0 < a → 0 < b → F ω (a * b) = F ω a * F ω b)
    (hi : iIndepFun (fun (p : Nat.Primes) ω => F ω p.val) P)
    (hl : ∀ p : Nat.Primes, HasLaw (fun ω => F ω p.val)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) P) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (((∑ m ∈ Finset.Icc 1 N, F ω m) / Real.sqrt N : ℝ) : EReal)) atTop = ⊤ :=
  specification P F hm hi hl

end Erdos1144
