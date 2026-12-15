module

public import Erdos.Problem1144.Final
public import Erdos.Problem1144.PrimeLaw

/-!
# Erdős problem 1144 on an arbitrary probability space

Apply the prime-law transfer to the unconditional fair-coin theorem.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Erdos1144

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
  Erdos.Problem1144.transfer_prime_law Erdos.Problem1144.erdos1144 hm hi hl

end Erdos1144
