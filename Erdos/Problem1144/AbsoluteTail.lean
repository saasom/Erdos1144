module

public import Erdos.Problem1144.SquareConvolution
public import Mathlib.Analysis.Convex.Integral
public import Erdos.Problem1144.HarperProcess
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.PSeries
public import Erdos.Problem1144.RademacherConcentration

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace Erdos
namespace Problem1144

/-!
# Tail infrastructure for the absolute target

The active positive-probability route needs only one model-specific fact:
absolute unboundedness is unchanged after modifying finitely many prime
coordinates.  This file closes the measure-theoretic consequences and leaves
that arithmetic invariance as an explicit pointwise input.
-/

/-- A one-coordinate flip changes `f(m)` precisely when that coordinate
belongs to the squarefree kernel of `m`. -/
theorem f_freshSignFlip_singleton (p : ℕ) (omega : Omega) (m : ℕ) :
    f (freshSignFlip {p} omega) m =
      if p ∈ sfKernel m then -f omega m else f omega m := by
  classical
  rw [f, f]
  by_cases hp : p ∈ sfKernel m
  · rw [ite_eq_left hp, ← Finset.mul_prod_erase (sfKernel m)
      (fun q => eps (freshSignFlip {p} omega) q) hp,
      eps_freshSignFlip_of_mem {p} omega (by simp)]
    have hrest :
        ∏ q ∈ (sfKernel m).erase p, eps (freshSignFlip {p} omega) q =
          ∏ q ∈ (sfKernel m).erase p, eps omega q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact eps_freshSignFlip_of_notMem {p} omega
        (by simpa using! Finset.ne_of_mem_erase hq)
    rw [hrest, ← Finset.mul_prod_erase (sfKernel m) (eps omega) hp]
    ring
  · rw [ite_eq_right hp]
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q ≠ p := by
      intro h
      subst q
      exact hp hq
    exact eps_freshSignFlip_of_notMem {p} omega
      (by simpa using! hqp)

/-- Reindex a sum supported on multiples of `p` by division by `p`. -/
theorem sum_dvd_div_eq_sum_Icc_div
    (g : ℕ → ℝ) (N p : ℕ) (hp : 0 < p) :
    (∑ n ∈ Finset.Icc 1 N,
      if p ∣ n then g (n / p) else 0) =
        ∑ m ∈ Finset.Icc 1 (N / p), g m := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun n _hn => n / p)
    (fun n hn => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn.1.1
      have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hn.2
      exact ⟨Nat.succ_le_of_lt (Nat.div_pos hp_le_n hp),
        Nat.div_le_div_right hn.1.2⟩)
    (fun n₁ hn₁ n₂ hn₂ heq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      have hmul₁ : p * (n₁ / p) = n₁ := Nat.mul_div_cancel' hn₁.2
      have hmul₂ : p * (n₂ / p) = n₂ := Nat.mul_div_cancel' hn₂.2
      calc
        n₁ = p * (n₁ / p) := hmul₁.symm
        _ = p * (n₂ / p) := congrArg (p * ·) heq
        _ = n₂ := hmul₂)
    (fun m hm => by
      rw [Finset.mem_Icc] at hm
      let n := p * m
      have hn_le : n ≤ N := by
        dsimp [n]
        simpa [mul_comm] using! (Nat.le_div_iff_mul_le hp).mp hm.2
      have hn_pos : 0 < n := mul_pos hp (lt_of_lt_of_le zero_lt_one hm.1)
      refine ⟨n, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.succ_le_of_lt hn_pos, hn_le⟩, dvd_mul_right p m⟩
      · dsimp [n]
        exact Nat.mul_div_cancel_left m hp)
    (fun _n _hn => rfl)

/-- At a positive integer, the original and one-coordinate-flipped
coefficients satisfy the local Euler-factor recurrence. -/
theorem oneCoordinateFlip_coefficient_recurrence
    (p : ℕ) (hp : p.Prime) (omega : Omega) {n : ℕ} (hn : 0 < n) :
    f (freshSignFlip {p} omega) n + eps omega p *
        (if p ∣ n then f (freshSignFlip {p} omega) (n / p) else 0) =
      f omega n - eps omega p *
        (if p ∣ n then f omega (n / p) else 0) := by
  classical
  by_cases hpn : p ∣ n
  · have hp_le_n : p ≤ n := Nat.le_of_dvd hn hpn
    have hq_pos : 0 < n / p := Nat.div_pos hp_le_n hp.pos
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
    have hflip :
        f (freshSignFlip {p} omega) n =
          eps (freshSignFlip {p} omega) p *
            f (freshSignFlip {p} omega) (n / p) := by
      calc
        f (freshSignFlip {p} omega) n =
            f (freshSignFlip {p} omega) (p * (n / p)) :=
          congrArg (f (freshSignFlip {p} omega)) hmul.symm
        _ = _ := f_prime_mul (freshSignFlip {p} omega) hp hq_pos
    have horiginal :
        f omega n = eps omega p * f omega (n / p) := by
      calc
        f omega n = f omega (p * (n / p)) :=
          congrArg (f omega) hmul.symm
        _ = _ := f_prime_mul omega hp hq_pos
    have heps :
        eps (freshSignFlip {p} omega) p = -eps omega p :=
      eps_freshSignFlip_of_mem {p} omega (by simp)
    simp only [hpn, ↓reduceIte]
    rw [hflip, horiginal, heps]
    ring
  · have hpnotmem : p ∉ sfKernel n := not_mem_sfKernel_of_not_dvd hpn
    simp [hpn, f_freshSignFlip_singleton, hpnotmem]

/-- Flipping the same finite coordinate set twice is the identity. -/
@[simp] theorem freshSignFlip_freshSignFlip
    (s : Finset ℕ) (omega : Omega) :
    freshSignFlip s (freshSignFlip s omega) = omega := by
  funext p
  by_cases hp : p ∈ s <;> cases homega : omega p <;>
    simp [freshSignFlip, hp, homega]

/-- Every coordinate occurring in a squarefree kernel is prime. -/
theorem prime_of_mem_sfKernel {m p : ℕ} (hp : p ∈ sfKernel m) :
    p.Prime := by
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- Flipping a non-prime coordinate does not change the model at all. -/
theorem f_freshSignFlip_singleton_of_not_prime
    (p : ℕ) (hp : ¬ p.Prime) (omega : Omega) (m : ℕ) :
    f (freshSignFlip {p} omega) m = f omega m := by
  rw [f_freshSignFlip_singleton, ite_eq_right]
  exact fun hmem => hp (prime_of_mem_sfKernel hmem)

/-- Adding a new coordinate to a finite flip set is the same as applying its
singleton flip after the old flip. -/
theorem freshSignFlip_insert_of_notMem
    (p : ℕ) (s : Finset ℕ) (hp : p ∉ s) (omega : Omega) :
    freshSignFlip (insert p s) omega =
      freshSignFlip {p} (freshSignFlip s omega) := by
  funext q
  by_cases hqp : q = p
  · subst q
    cases homega : omega p <;> simp [freshSignFlip, hp, homega]
  · by_cases hqs : q ∈ s <;>
      cases homega : omega q <;>
      simp [freshSignFlip, hqp, hqs, homega]

/-! ## Positive-probability block shortcut -/

end Problem1144
end Erdos
