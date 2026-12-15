module

public import Mathlib.Probability.Moments.SubGaussian
public import Erdos.Problem1144.Orthogonality

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144

/-!
Reusable concentration facts for the fair-coin Rademacher model.

The active Track B small-product tail reduces to a weighted sum of independent
prime signs.  This file connects the project-specific `eps` coordinates to
mathlib's sub-Gaussian Hoeffding API.
-/

@[simp] theorem abs_eps (omega : Omega) (p : ℕ) :
    |eps omega p| = 1 := by
  unfold eps
  by_cases h : omega p <;> simp [h]

/-- Flip exactly the coordinates in a finite fresh sign set. -/
def freshSignFlip (s : Finset ℕ) (omega : Omega) : Omega :=
  fun p => if p ∈ s then !omega p else omega p

/-- The finite fresh-sign flip is measurable. -/
theorem measurable_freshSignFlip (s : Finset ℕ) :
    Measurable (freshSignFlip s) := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  change Measurable (fun omega : Omega => fun p => flipCoord p (omega p))
  exact Measurable.of_eval fun p =>
    (measurable_of_finite (flipCoord p)).comp (measurable_pi_apply p)

/-- The one-coordinate Boolean flip preserves the fair coin law. -/
theorem coin_map_not : coin.map (fun b : Bool => !b) = coin := by
  ext t ht
  by_cases hf : false ∈ t <;> by_cases htmem : true ∈ t <;>
    simp [Measure.map_apply (measurable_of_finite fun b : Bool => !b) ht, coin, hf, htmem]

/-- Flipping finitely many fresh signs preserves the infinite product coin
law. -/
theorem measurePreserving_freshSignFlip (s : Finset ℕ) :
    MeasurePreserving (freshSignFlip s) mu mu := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  refine ⟨measurable_freshSignFlip s, ?_⟩
  change Measure.map (fun omega : Omega => fun p => flipCoord p (omega p))
      (Measure.infinitePi fun _ : ℕ => coin) = Measure.infinitePi fun _ : ℕ => coin
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => coin)
    (fun p => measurable_of_finite (flipCoord p))]
  congr 1
  funext p
  dsimp [flipCoord]
  by_cases hp : p ∈ s
  · simp [hp, coin_map_not]
  · simp [hp]

@[simp] theorem eps_freshSignFlip_of_mem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∈ s) :
    eps (freshSignFlip s omega) p = -eps omega p := by
  unfold freshSignFlip eps
  simp [hp]
  cases omega p <;> simp

@[simp] theorem eps_freshSignFlip_of_notMem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∉ s) :
    eps (freshSignFlip s omega) p = eps omega p := by
  simp [freshSignFlip, eps, hp]

end Problem1144
end Erdos
