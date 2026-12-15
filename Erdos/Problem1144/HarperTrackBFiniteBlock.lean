module

public import Erdos.Problem1144.SquareConvolution
public import Mathlib.Analysis.Convex.Integral
public import Erdos.Problem1144.HarperProcess

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144

/-!
# Track B finite core block interface

This file records the current finite, quantitative Track B target.

The analytic proof of a squarefree Brownian block is now organized around the
short-memory decomposition

```text
Z_r = Y_r + B_r + Z_r^flat,
```

where:

* `Y_r` is the rough-prime core with exactly diagonal conditional covariance;
* `B_r` is the two-sided boundary piece with small covariance row sum;
* `Z_r^flat` is the Rankin-discarded part whose small-prime component is too
  large.

Before applying the prefix-vector martingale CLT replacement, the core is also
degree truncated:

```text
Y_r -> Y_r^(<=D).
```

The six named inputs are kept visible as separate error budgets:

1. product/diagonal lower event (`errProduct`);
2. boundary Markov event (`errBoundary`);
3. flat Rankin/Menshov event (`errFlat`);
4. degree-cutoff Rankin/Menshov event (`errDegree`);
5. rough-core prefix martingale replacement (`errMOO`, legacy field name);
6. Gaussian crossing with polynomial variance-ratio loss (`errGaussian`).

The final theorem wiring is deliberately unchanged.  This module only proves
that such a finite-core block certificate feeds the already formalized fixed
base Track B transfer.
-/

/-!
## Squarefree weighted second moments

The flat and degree tails in Track B are squarefree-supported finite weighted
sums.  The next lemmas isolate the exact orthogonality calculation they need.
-/

/-- Finite weighted sum of the squarefree-supported model. -/
noncomputable def squarefreeWeightedSum
    (S : Finset ℕ) (w : ℕ → ℝ) (omega : Omega) : ℝ :=
  ∑ n ∈ S, w n * gSquarefree omega n

/-- Products of two squarefree-supported model values are integrable. -/
theorem integrable_gSquarefree_mul_gSquarefree (a b : ℕ) :
    Integrable
      (fun omega : Omega => gSquarefree omega a * gSquarefree omega b) mu := by
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · simpa [gSquarefree, ha, hb] using! integrable_f_mul_f a b
  · simp [gSquarefree, hb]
  · simp [gSquarefree, ha]
  · simp [gSquarefree, ha, hb]

/-- Two-point orthogonality for the squarefree-supported model. -/
theorem integral_gSquarefree_mul_gSquarefree_eq
    {a b : ℕ} (ha_pos : 0 < a) (hb_pos : 0 < b) :
    ∫ omega, gSquarefree omega a * gSquarefree omega b ∂mu =
      (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · simp [gSquarefree, ha, hb, integral_f_mul_f_eq_squareIndicator ha_pos hb_pos]
  · simp [gSquarefree, hb]
  · simp [gSquarefree, ha]
  · simp [gSquarefree, ha, hb]

/-- Squared finite squarefree-weighted sums are integrable. -/
theorem integrable_squarefreeWeightedSum_sq
    (S : Finset ℕ) (w : ℕ → ℝ) :
    Integrable (fun omega : Omega => (squarefreeWeightedSum S w omega) ^ 2) mu := by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  exact
    integrable_finsetSum S fun a _ha =>
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)

/-- Exact second moment of a finite squarefree-weighted sum. -/
theorem integral_squarefreeWeightedSum_sq_eq
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hpos : ∀ n, n ∈ S → 0 < n) :
    ∫ omega, (squarefreeWeightedSum S w omega) ^ 2 ∂mu =
      ∑ a ∈ S, ∑ b ∈ S,
        w a * w b *
          (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro a ha
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro b hb
      have ha_pos : 0 < a := hpos a ha
      have hb_pos : 0 < b := hpos b hb
      calc
        ∫ omega, (w a * gSquarefree omega a) * (w b * gSquarefree omega b) ∂mu
            =
          w a * w b *
            ∫ omega, gSquarefree omega a * gSquarefree omega b ∂mu := by
              rw [← integral_const_mul]
              congr 1
              funext omega
              ring
        _ =
          w a * w b *
            (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
              rw [integral_gSquarefree_mul_gSquarefree_eq ha_pos hb_pos]
    · intro b _hb
      exact
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)
  · intro a _ha
    exact
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)

/-- For positive squarefree integers, a square product forces equality. -/
theorem eq_of_squarefree_mul_isSquare
    {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (_ha_pos : 0 < a) (_hb_pos : 0 < b)
    (hsq : IsSquare (a * b)) :
    a = b := by
  have h :=
    squarefree_parts_eq_of_mul_square
      (a := a) (b := b) (da := a) (db := b) (ua := 1) (ub := 1)
      (by norm_num) (by norm_num) ha hb (by simp) (by simp) hsq
  exact h

/-- On positive squarefree pairs, the square indicator is the diagonal
indicator. -/
theorem squareIndicator_mul_squarefree_eq_ite
    {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (ha_pos : 0 < a) (hb_pos : 0 < b) :
    squareIndicator (a * b) = if a = b then 1 else 0 := by
  classical
  rw [squareIndicator]
  by_cases hsq : IsSquare (a * b)
  · rw [ite_eq_left hsq,
      ite_eq_left (eq_of_squarefree_mul_isSquare ha hb ha_pos hb_pos hsq)]
  · have hne : a ≠ b := by
      intro hab
      apply hsq
      subst hab
      exact ⟨a, by ring⟩
    rw [ite_eq_right hsq, ite_eq_right hne]

/-- Exact diagonal second moment for finite weighted sums supported on
positive squarefree integers. -/
theorem integral_squarefreeWeightedSum_sq_eq_diag
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hpos : ∀ n, n ∈ S → 0 < n)
    (hsf : ∀ n, n ∈ S → Squarefree n) :
    ∫ omega, (squarefreeWeightedSum S w omega) ^ 2 ∂mu =
      ∑ n ∈ S, (w n) ^ 2 := by
  classical
  rw [integral_squarefreeWeightedSum_sq_eq S w hpos]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have ha_pos : 0 < a := hpos a ha
  have ha_sf : Squarefree a := hsf a ha
  calc
    ∑ b ∈ S, w a * w b *
        (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0)
        =
      ∑ b ∈ S, if a = b then w a * w b else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hb_pos : 0 < b := hpos b hb
        have hb_sf : Squarefree b := hsf b hb
        rw [ite_eq_left ⟨ha_sf, hb_sf⟩,
          squareIndicator_mul_squarefree_eq_ite ha_sf hb_sf ha_pos hb_pos]
        by_cases hab : a = b <;> simp [hab]
    _ = w a * w a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b hb hba
          have hab : a ≠ b := fun h => hba h.symm
          simp [hab]
        · intro ha_not
          exact False.elim (ha_not ha)
    _ = (w a) ^ 2 := by
        ring

/-!
## Generic finite Markov helpers

The boundary event has the form

```text
exists r <= M, exists side in {left,right}:
  boundaryEnergy(side,r) > threshold.
```

The next definitions and theorem prove the purely probabilistic part from
pointwise first-moment bounds.  The number-theoretic work is only to supply the
expectation upper bounds.
-/

/-!
## Component-wise finite-core certificate

The next layer gives a more concrete source of the six bad-event estimates.
Product, rough-core Gaussian replacement, and Gaussian crossing failures are
supplied as direct probability inputs.
Boundary, flat, and degree failures are generated from finite first-moment and
second-moment estimates.
-/

/-!
### Small-prime product input

The product/diagonal event is analytically proved by combining:

* a lower tail for the full small-prime product;
* an upper tail for the full small-prime product;
* a Rankin tail comparing the full product to the truncated product.

The next definitions keep that decomposition visible while still producing the
single direct probability input consumed by the finite block theorem.
-/

/-!
### Complete-to-squarefree grid error from squarefree coefficients

The Track B transfer still needs second moments for
`trackBError omega (endpoint j m)`.  The intended elementary proof represents
this error as a squarefree weighted sum with very small deterministic
coefficients.  The next certificate discharges the integrability and
second-moment fields from such a representation.
-/

/-- Canonical squarefree support for the Track B complete-to-squarefree error
at shifted endpoint `N`. -/
noncomputable def trackBGridErrorCanonicalSupport (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N + 1)).filter Squarefree

/-- Complete-side canonical squarefree coefficient before subtracting the
critical squarefree approximation. -/
noncomputable def trackBCompleteCanonicalWeight (N d : ℕ) : ℝ :=
  ((Nat.sqrt ((N + 1) / d) : ℕ) : ℝ) /
    Real.sqrt (((N + 1 : ℕ) : ℝ))

/-- Unnormalized complete-side squarefree coefficient for cutoff `n`.

The exact square-kernel arithmetic theorem for Track B should prove

```text
S(n) = sum_{d <= n, d squarefree} f(d) * floor_sqrt(n / d).
```

This coefficient is the finite-sum form of that theorem before dividing by
`sqrt n`.
-/
noncomputable def trackBCompleteCanonicalUnnormalizedWeight
    (n d : ℕ) : ℝ :=
  ((Nat.sqrt (n / d) : ℕ) : ℝ)

/-- The unnormalized canonical complete-side squarefree sum can be written as
a counted square-multiplier sum.

This proves the "coefficient side" of the square-kernel reindexing:
`Nat.sqrt (n / d)` is exactly the number of positive square multipliers `k`
with `k^2 d <= n`.  The remaining arithmetic step is the Fubini identity
turning the summatory square-smoothing formula into this counted sum.
-/
theorem canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount
    (omega : Omega) (n : ℕ) :
    squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
  classical
  unfold squarefreeWeightedSum trackBCompleteCanonicalUnnormalizedWeight
  calc
    (∑ d ∈ (Finset.Icc 1 n).filter Squarefree,
        ((Nat.sqrt (n / d) : ℕ) : ℝ) * gSquarefree omega d)
        =
      ∑ d ∈ Finset.Icc 1 n,
        ((Nat.sqrt (n / d) : ℕ) : ℝ) * gSquarefree omega d := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro d hd
        by_cases hsf : Squarefree d
        · simp [hsf]
        · simp [hsf, gSquarefree]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        (( ((Finset.Icc 1 n).filter fun k => k ^ 2 * d ≤ n).card : ℕ) : ℝ) *
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
        rw [card_square_multipliers_le n d hdpos]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        simp [mul_comm]

/-- The proved summatory square-smoothing identity, together with the finite
Fubini/counting lemmas, gives the unnormalized canonical complete expansion.

The remaining complete-to-squarefree arithmetic input is now only the
pointwise square-kernel identity `f_eq_squareSmoothing`; the summatory
reindexing and canonical coefficient count are proved.
-/
theorem S_eq_canonicalUnnormalized_of_squareSmoothing
    (omega : Omega) (n : ℕ) :
    S omega n =
      squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega := by
  rw [S_eq_squareSmoothing omega n]
  rw [sum_GSquarefree_div_sq_eq_squareMultiplierCount omega n]
  exact (canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount omega n).symm

/-- An unnormalized canonical expansion of `S(N+1)` immediately gives the
normalized canonical expansion of `normSum N`.

This isolates the remaining square-kernel arithmetic as an unnormalized
finite-sum reindexing theorem.  Once that theorem is proved, all Track B
grid-error moment estimates follow from the already-proved coefficient bound.
-/
theorem normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
    (omega : Omega) (N : ℕ)
    (hS :
      S omega (N + 1) =
        squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
          (trackBCompleteCanonicalUnnormalizedWeight (N + 1)) omega) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega := by
  classical
  unfold normSum
  rw [hS]
  unfold squarefreeWeightedSum trackBCompleteCanonicalWeight
    trackBCompleteCanonicalUnnormalizedWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d _hd
  ring

theorem trackBGridErrorCanonicalWeight_le_zero_aux
    {n d : ℕ} (hnpos : 0 < n) (hdpos : 0 < d) :
    ((Nat.sqrt (n / d) : ℝ) / Real.sqrt ((n : ℕ) : ℝ) -
        (Real.sqrt ((d : ℕ) : ℝ))⁻¹) ≤ 0 := by
  let k := Nat.sqrt (n / d)
  have hnR : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast hnpos
  have hdR : 0 < ((d : ℕ) : ℝ) := by exact_mod_cast hdpos
  have hsn : 0 < Real.sqrt ((n : ℕ) : ℝ) := Real.sqrt_pos_of_pos hnR
  have hsd : 0 < Real.sqrt ((d : ℕ) : ℝ) := Real.sqrt_pos_of_pos hdR
  have hnat : d * k ^ 2 ≤ n := by
    dsimp [k]
    calc
      d * (Nat.sqrt (n / d)) ^ 2 ≤ d * (n / d) := by
        exact Nat.mul_le_mul_left d (Nat.sqrt_le' (n / d))
      _ = (n / d) * d := by ring
      _ ≤ n := Nat.div_mul_le_self n d
  have hsq :
      ((k : ℝ) * Real.sqrt ((d : ℕ) : ℝ)) ^ 2 ≤
        (Real.sqrt ((n : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hdR),
      Real.sq_sqrt (le_of_lt hnR)]
    have hnat_comm : k ^ 2 * d ≤ n := by
      simpa [Nat.mul_comm] using! hnat
    exact_mod_cast hnat_comm
  have hmul :
      (k : ℝ) * Real.sqrt ((d : ℕ) : ℝ) ≤
        Real.sqrt ((n : ℕ) : ℝ) := by
    have habs := sq_le_sq.mp hsq
    simpa [abs_of_nonneg
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _)] using! habs
  have hdiv1 :
      (k : ℝ) ≤ Real.sqrt ((n : ℕ) : ℝ) /
        Real.sqrt ((d : ℕ) : ℝ) := by
    rw [le_div_iff₀ hsd]
    simpa [mul_comm] using! hmul
  have hdiv :
      (k : ℝ) / Real.sqrt ((n : ℕ) : ℝ) ≤
        (Real.sqrt ((d : ℕ) : ℝ))⁻¹ := by
    calc
      (k : ℝ) / Real.sqrt ((n : ℕ) : ℝ) ≤
          (Real.sqrt ((n : ℕ) : ℝ) / Real.sqrt ((d : ℕ) : ℝ)) /
            Real.sqrt ((n : ℕ) : ℝ) := by
        exact div_le_div_of_nonneg_right hdiv1 (le_of_lt hsn)
      _ = (Real.sqrt ((d : ℕ) : ℝ))⁻¹ := by
        field_simp [hsn.ne', hsd.ne']
  linarith

theorem trackBGridErrorCanonicalSupport_pos
    {N d : ℕ} (hd : d ∈ trackBGridErrorCanonicalSupport N) :
    0 < d := by
  rw [trackBGridErrorCanonicalSupport, Finset.mem_filter, Finset.mem_Icc] at hd
  exact hd.1.1

theorem trackBGridErrorCanonicalSupport_squarefree
    {N d : ℕ} (hd : d ∈ trackBGridErrorCanonicalSupport N) :
    Squarefree d := by
  rw [trackBGridErrorCanonicalSupport, Finset.mem_filter] at hd
  exact hd.2

/-!
## Named analytic input certificate

This layer is the next inward-facing Track B target.  It separates the seven
remaining analytic ingredients:

* small-prime product event;
* deterministic rough reciprocal mass;
* boundary first-moment control;
* flat Rankin/Menshov control;
* degree-cutoff Rankin/Menshov control;
* prefix martingale lower-orthant replacement;
* Gaussian crossing.

The theorem below is purely wiring: these named inputs produce the already
checked component certificate.
-/

/-!
## Concrete-pieces analytic certificate

This is the most concrete finite Track B interface currently available.  It
uses the three-piece small-prime product certificate, finite rough reciprocal
mass sets, and squarefree-weighted representations for the flat and degree
tails.
-/

/-!
## Fully concrete finite Track B pieces

This final adapter names the current intended finite inputs directly:

* the three-piece small-prime product certificate;
* concrete rough interval reciprocal mass;
* boundary, flat, and degree moment certificates;
* prefix-vector martingale lower-orthant replacement;
* the three-term Gaussian crossing certificate.

It exists to keep the public proof obligation close to the current paper plan
while reusing the already checked finite-core closure spine.
-/

end Problem1144
end Erdos
