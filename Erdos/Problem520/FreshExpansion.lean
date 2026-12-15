module

public import Erdos.Problem520.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sups
public import Mathlib.NumberTheory.SmoothNumbers

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520

/-- Primes in the half-open arithmetic block `(a, b]`. -/
def freshPrimes (a b : ℕ) : Finset ℕ :=
  (b + 1).primesBelow.filter fun p => a < p

theorem mem_freshPrimes {a b p : ℕ} :
    p ∈ freshPrimes a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp [freshPrimes, Nat.mem_primesBelow,
    and_comm, and_left_comm, and_assoc]

theorem primesBelow_succ_eq_union_freshPrimes {a b : ℕ} (hab : a ≤ b) :
    (b + 1).primesBelow = (a + 1).primesBelow ∪ freshPrimes a b := by
  ext p
  simp only [Nat.mem_primesBelow, mem_freshPrimes, Finset.mem_union]
  constructor
  · rintro ⟨hpb, hp⟩
    by_cases hpa : p < a + 1
    · exact Or.inl ⟨hpa, hp⟩
    · exact Or.inr ⟨hp, by omega, by omega⟩
  · rintro (⟨hpa, hp⟩ | ⟨hp, _hap, hpb⟩)
    · exact ⟨lt_of_lt_of_le hpa (Nat.add_le_add_right hab 1), hp⟩
    · exact ⟨by omega, hp⟩

theorem primesBelow_succ_disjoint_freshPrimes (a b : ℕ) :
    Disjoint (a + 1).primesBelow (freshPrimes a b) := by
  rw [Finset.disjoint_left]
  intro p hpold hpfresh
  have hold := (Nat.mem_primesBelow.mp hpold).1
  have hfresh := (mem_freshPrimes.mp hpfresh).2.1
  omega

/-- Squarefree integer represented by a subset of a fresh prime block. -/
def freshProduct (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, p

theorem freshProduct_squarefree {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (freshProduct S) := by
  unfold freshProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)
  · intro p hp
    exact (hS p hp).squarefree

theorem freshProduct_primeFactors {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (freshProduct S).primeFactors = S := by
  exact Nat.primeFactors_prod hS

/-- Walsh character of a finite set of prime coordinates. -/
def freshCharacter (omega : Omega) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, ε omega p

@[simp] theorem f_freshProduct (omega : Omega) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    f omega (freshProduct S) = freshCharacter omega S := by
  rw [f_eq_prod_primeFactors_of_squarefree omega (freshProduct_squarefree hS),
    freshProduct_primeFactors hS]
  rfl

/-- Finite smooth partial sum with all prime factors at most `y`. -/
noncomputable def Ψ (omega : Omega) (z y : ℕ) : ℝ :=
  ∑ n ∈ Nat.smoothNumbersUpTo z (y + 1), f omega n

/-- Subsets of the primes at most `y` whose squarefree product is at most
`z`.  These sets give a duplicate-free finite parametrization of the terms
which can contribute to `Ψ`. -/
def squarefreeSmoothSets (z y : ℕ) : Finset (Finset ℕ) :=
  ((y + 1).primesBelow.powerset).filter fun S => freshProduct S ≤ z

theorem mem_squarefreeSmoothSets {z y : ℕ} {S : Finset ℕ} :
    S ∈ squarefreeSmoothSets z y ↔
      S ⊆ (y + 1).primesBelow ∧ freshProduct S ≤ z := by
  simp [squarefreeSmoothSets]

theorem freshProduct_pos_of_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    0 < freshProduct S := by
  exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    (hS p hp).ne_zero

/-- A smooth squarefree sum is a finite Walsh polynomial indexed by subsets
of the available primes. -/
theorem Ψ_eq_sum_squarefreeSmoothSets (omega : Omega) (z y : ℕ) :
    Ψ omega z y =
      ∑ S ∈ squarefreeSmoothSets z y, freshCharacter omega S := by
  classical
  unfold Ψ
  rw [← Finset.sum_filter_of_ne (p := Squarefree) (fun n _hn hfn => by
    by_contra hn
    exact hfn (f_eq_zero_of_not_squarefree omega hn))]
  exact Finset.sum_bij
    (fun n _hn => n.primeFactors)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      rw [mem_squarefreeSmoothSets]
      have hsmooth := (Nat.mem_smoothNumbersUpTo.mp hn.1).2
      exact ⟨Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth,
        by simpa [freshProduct, Nat.prod_primeFactors_of_squarefree hn.2] using!
          (Nat.mem_smoothNumbersUpTo.mp hn.1).1⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      calc
        n₁ = freshProduct n₁.primeFactors := by
          simp [freshProduct, Nat.prod_primeFactors_of_squarefree hn₁.2]
        _ = freshProduct n₂.primeFactors := congrArg freshProduct hEq
        _ = n₂ := by
          simp [freshProduct, Nat.prod_primeFactors_of_squarefree hn₂.2])
    (fun S hS => by
      rw [mem_squarefreeSmoothSets] at hS
      have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
        Nat.prime_of_mem_primesBelow (hS.1 hp)
      refine ⟨freshProduct S, ?_, ?_⟩
      · rw [Finset.mem_filter, Nat.mem_smoothNumbersUpTo]
        refine ⟨⟨hS.2, ?_⟩, freshProduct_squarefree hprime⟩
        exact Nat.mem_smoothNumbers_of_primeFactors_subset
          (by
            exact Finset.prod_ne_zero_iff.mpr fun p hp =>
              (hprime p hp).ne_zero)
          (by
            rw [freshProduct_primeFactors hprime]
            exact hS.1.trans (Finset.filter_subset _ _))
      · exact freshProduct_primeFactors hprime)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      exact f_eq_prod_primeFactors_of_squarefree omega hn.2)

end Problem520
end Erdos
