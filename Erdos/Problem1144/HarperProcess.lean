module

public import Erdos.Problem1144.HarperDecomposition
public import Mathlib.Algebra.BigOperators.Field

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos
namespace Problem1144

/-- Paper-normalized partial sums, without the `N + 1` shift used in the
final Lean statement. This is the normalization that naturally appears in
Harper-style block decompositions. -/
noncomputable def cutoffNormSum (omega : Omega) (N : ℕ) : ℝ :=
  S omega N / Real.sqrt (N : ℝ)

/-- The shifted final normalization is the unshifted paper normalization at
the successor cutoff. -/
theorem normSum_eq_cutoffNormSum_succ (omega : Omega) (N : ℕ) :
    normSum omega N = cutoffNormSum omega (N + 1) := by
  rfl

/-- Normalized `X`-smooth remainder. -/
noncomputable def smoothProcess (omega : Omega) (X N : ℕ) : ℝ :=
  smoothSum omega X N / Real.sqrt (N : ℝ)

/-- Square-product pair count restricted to the `X`-smooth summands up to `N`. -/
noncomputable def smoothPairCount (X N : ℕ) : ℝ :=
  by
    classical
    exact
      ∑ a ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
        ∑ b ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          squareIndicator (a * b)

/-- The finite set of smooth pairs whose product is a square, represented as
a sigma finset so its cardinal unfolds directly to an iterated sum. -/
noncomputable def smoothSquarePairSet (X N : ℕ) :
    Finset (Sigma fun _a : ℕ => ℕ) :=
  by
    classical
    let S := (Finset.Icc 1 N).filter (fun n => IsXSmooth X n)
    exact S.sigma fun a => S.filter fun b => IsSquare (a * b)

/-- Finite squarefree `X`-smooth kernels up to a cutoff. These are the `d`
in the elementary parametrisation `a = d u^2`, `b = d v^2`. -/
noncomputable def smoothSquareKernelSet (X B : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 B).filter fun d => Squarefree d ∧ IsXSmooth X d

/-- Finite reciprocal square-kernel weight. This is the truncated version of
`prod_{p <= X} (1 + 1 / p)` that is enough for any fixed finite block. -/
noncomputable def smoothSquareKernelWeight (X B : ℕ) : ℝ :=
  ∑ d ∈ smoothSquareKernelSet X B, (d : ℝ)⁻¹

/-- Overcounting triples for smooth square pairs:
`a = u^2 d`, `b = v^2 d`, with the common squarefree kernel `d`. -/
noncomputable def smoothKernelTripleSet (X N : ℕ) :
    Finset (Sigma fun _d : ℕ => ℕ × ℕ) :=
  by
    classical
    exact
      (smoothSquareKernelSet X N).sigma fun d =>
        (Finset.Icc 1 (Nat.sqrt (N / d))).product
          (Finset.Icc 1 (Nat.sqrt (N / d)))

/-- The pair associated to a square-kernel triple. -/
def smoothKernelTripleToPair (t : Sigma fun _d : ℕ => ℕ × ℕ) :
    Sigma fun _a : ℕ => ℕ :=
  ⟨t.2.1 ^ 2 * t.1, t.2.2 ^ 2 * t.1⟩

/-- The smooth pair count is the cardinality of the corresponding square-pair
set. -/
theorem smoothPairCount_eq_card_smoothSquarePairSet (X N : ℕ) :
    smoothPairCount X N = (smoothSquarePairSet X N).card := by
  classical
  unfold smoothPairCount smoothSquarePairSet squareIndicator
  simp

/-- In a decomposition `n = u^2 d` with `d` squarefree, the odd prime
coordinates of `n` are exactly the prime divisors of `d`. -/
theorem odd_factorization_sq_mul_squarefree_iff_dvd
    {n d u p : ℕ} (hu : u ≠ 0) (hd : Squarefree d)
    (h : u ^ 2 * d = n) (hp : p.Prime) :
    Odd (n.factorization p) ↔ p ∣ d := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hfac :
      n.factorization p = 2 * u.factorization p + d.factorization p := by
    rw [← h]
    have hmul :=
      congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul (pow_ne_zero 2 hu) hd_ne)
    simpa [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      two_mul] using! hmul
  constructor
  · intro hodd
    by_contra hnot
    have hd0 : d.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hfac, hd0, add_zero] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨u.factorization p, by ring⟩
  · intro hpd
    have hd1 : d.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hd hp hpd
    rw [hfac, hd1]
    exact ⟨u.factorization p, by ring⟩

/-- If `a*b` is a square, then the squarefree parts in decompositions
`a = u^2 d_a` and `b = v^2 d_b` are equal. -/
theorem squarefree_parts_eq_of_mul_square
    {a b da db ua ub : ℕ}
    (hua : ua ≠ 0) (hub : ub ≠ 0)
    (hda : Squarefree da) (hdb : Squarefree db)
    (ha : ua ^ 2 * da = a) (hb : ub ^ 2 * db = b)
    (hsq : IsSquare (a * b)) :
    da = db := by
  have ha_ne : a ≠ 0 := by
    rw [← ha]
    exact mul_ne_zero (pow_ne_zero 2 hua) hda.ne_zero
  have hb_ne : b ≠ 0 := by
    rw [← hb]
    exact mul_ne_zero (pow_ne_zero 2 hub) hdb.ne_zero
  rw [Nat.Squarefree.ext_iff hda hdb]
  intro p hp
  have hfac_mul :
      (a * b).factorization p =
        a.factorization p + b.factorization p := by
    have h :=
      congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul ha_ne hb_ne)
    simpa [Finsupp.add_apply] using! h
  have heven_sum : Even (a.factorization p + b.factorization p) := by
    have heven := factorization_even_of_isSquare
      (mul_ne_zero ha_ne hb_ne) hsq p
    simpa [hfac_mul] using! heven
  have hodd_iff : Odd (a.factorization p) ↔ Odd (b.factorization p) :=
    Nat.even_add'.mp heven_sum
  constructor
  · intro hpda
    have haodd : Odd (a.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mpr hpda
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mp
        (hodd_iff.mp haodd)
  · intro hpdb
    have hbodd : Odd (b.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mpr hpdb
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mp
        (hodd_iff.mpr hbodd)

/-- Square pairs have the standard common-squarefree-kernel parametrisation:
`a = u^2 d`, `b = v^2 d`. -/
theorem exists_common_squarefree_kernel_of_mul_square
    {a b : ℕ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hsq : IsSquare (a * b)) :
    ∃ d u v : ℕ, Squarefree d ∧ 0 < u ∧ 0 < v ∧
      u ^ 2 * d = a ∧ v ^ 2 * d = b := by
  rcases Nat.sq_mul_squarefree_of_pos ha_pos with
    ⟨da, ua, hda_pos, hua_pos, ha, hda⟩
  rcases Nat.sq_mul_squarefree_of_pos hb_pos with
    ⟨db, ub, _hdb_pos, hub_pos, hb, hdb⟩
  have hdeq : da = db :=
    squarefree_parts_eq_of_mul_square
      hua_pos.ne' hub_pos.ne' hda hdb ha hb hsq
  exact ⟨db, ua, ub, hdb, hua_pos, hub_pos, by simpa [hdeq] using! ha, hb⟩

/-- Smooth square pairs have the same parametrisation with an `X`-smooth
squarefree kernel bounded by the original cutoff. -/
theorem exists_smoothSquareKernel_param_of_smooth_pair_square
    {X N a b : ℕ}
    (haIcc : a ∈ Finset.Icc 1 N) (ha_smooth : IsXSmooth X a)
    (hbIcc : b ∈ Finset.Icc 1 N) (_hb_smooth : IsXSmooth X b)
    (hsq : IsSquare (a * b)) :
    ∃ d ∈ smoothSquareKernelSet X N, ∃ u v : ℕ,
      u ^ 2 * d = a ∧ v ^ 2 * d = b := by
  classical
  have ha_pos : 0 < a := (Finset.mem_Icc.mp haIcc).1
  have ha_le : a ≤ N := (Finset.mem_Icc.mp haIcc).2
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hbIcc).1
  rcases exists_common_squarefree_kernel_of_mul_square
      ha_pos hb_pos hsq with
    ⟨d, u, v, hd_sqfree, _hu_pos, _hv_pos, hdu, hdv⟩
  have hd_dvd_a : d ∣ a := ⟨u ^ 2, by rw [mul_comm, hdu]⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqfree.ne_zero
  have hd_le_N : d ≤ N :=
    (Nat.le_of_dvd ha_pos hd_dvd_a).trans ha_le
  have hd_smooth : IsXSmooth X d := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    have hpa : p ∣ a := hpd.trans hd_dvd_a
    have hp_mem_a : p ∈ a.primeFactors :=
      hp_prime.mem_primeFactors hpa ha_pos.ne'
    exact ha_smooth p hp_mem_a
  refine ⟨d, ?_, u, v, hdu, hdv⟩
  unfold smoothSquareKernelSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd_pos, hd_le_N⟩, hd_sqfree, hd_smooth⟩

/-- Every smooth square pair is hit by the square-kernel triple map. -/
theorem smoothKernelTripleToPair_surjOn_smoothSquarePairSet (X N : ℕ) :
    Set.SurjOn smoothKernelTripleToPair
      (smoothKernelTripleSet X N : Set (Sigma fun _d : ℕ => ℕ × ℕ))
      (smoothSquarePairSet X N : Set (Sigma fun _a : ℕ => ℕ)) := by
  classical
  intro y hy
  rcases y with ⟨a, b⟩
  unfold smoothSquarePairSet at hy
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hy
  rcases hy with ⟨haS, hbS, hsq⟩
  rcases haS with ⟨haIcc, ha_smooth⟩
  rcases hbS with ⟨hbIcc, hb_smooth⟩
  rcases exists_smoothSquareKernel_param_of_smooth_pair_square
      haIcc ha_smooth hbIcc hb_smooth hsq with
    ⟨d, hdKernel, u, v, hdu, hdv⟩
  have ha_le : a ≤ N := (Finset.mem_Icc.mp haIcc).2
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hbIcc).2
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdKernel).1).1
  have hu2_le_div : u ^ 2 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdu ▸ ha_le
  have hv2_le_div : v ^ 2 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdv ▸ hb_le
  have hu_mem : u ∈ Finset.Icc 1 (Nat.sqrt (N / d)) := by
    rw [Finset.mem_Icc]
    constructor
    · have hu_pos : 0 < u := by
        by_contra hu0
        have : a = 0 := by
          rw [← hdu, Nat.eq_zero_of_not_pos hu0]
          simp
        have ha_pos : 0 < a :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp haIcc).1
        exact (ne_of_gt ha_pos) this
      exact Nat.succ_le_of_lt hu_pos
    · exact Nat.le_sqrt'.mpr hu2_le_div
  have hv_mem : v ∈ Finset.Icc 1 (Nat.sqrt (N / d)) := by
    rw [Finset.mem_Icc]
    constructor
    · have hv_pos : 0 < v := by
        by_contra hv0
        have : b = 0 := by
          rw [← hdv, Nat.eq_zero_of_not_pos hv0]
          simp
        have hb_pos : 0 < b :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hbIcc).1
        exact (ne_of_gt hb_pos) this
      exact Nat.succ_le_of_lt hv_pos
    · exact Nat.le_sqrt'.mpr hv2_le_div
  refine ⟨⟨d, (u, v)⟩, ?_, ?_⟩
  · unfold smoothKernelTripleSet
    simp only [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨hdKernel, Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩⟩
  · ext <;> simp [smoothKernelTripleToPair, hdu, hdv]

/-- The smooth square-pair count is bounded by the number of square-kernel
triples. -/
theorem smoothPairCount_le_card_smoothKernelTripleSet (X N : ℕ) :
    smoothPairCount X N ≤ (smoothKernelTripleSet X N).card := by
  rw [smoothPairCount_eq_card_smoothSquarePairSet]
  exact_mod_cast
    Finset.card_le_card_of_surjOn smoothKernelTripleToPair
      (smoothKernelTripleToPair_surjOn_smoothSquarePairSet X N)

/-- The overcounting triple set has size at most the reciprocal square-kernel
weight times `N`. -/
theorem card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight
    (X N : ℕ) :
    ((smoothKernelTripleSet X N).card : ℝ) ≤
      (N : ℝ) * smoothSquareKernelWeight X N := by
  classical
  unfold smoothKernelTripleSet smoothSquareKernelWeight
  rw [Finset.card_sigma]
  calc
    ((∑ x ∈ smoothSquareKernelSet X N,
        ((Finset.Icc 1 (N / x).sqrt).product
          (Finset.Icc 1 (N / x).sqrt)).card : ℕ) : ℝ)
        =
        ∑ x ∈ smoothSquareKernelSet X N,
          (((Finset.Icc 1 (N / x).sqrt).product
            (Finset.Icc 1 (N / x).sqrt)).card : ℝ) := by
          simp
    _ ≤
        ∑ x ∈ smoothSquareKernelSet X N,
          (N : ℝ) / (x : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          calc
            (((Finset.Icc 1 (N / x).sqrt).product
              (Finset.Icc 1 (N / x).sqrt)).card : ℝ)
                =
                ((Nat.sqrt (N / x)) ^ 2 : ℕ) := by
                  simp [Finset.card_product, pow_two]
            _ ≤ ((N / x : ℕ) : ℝ) := by
                  exact_mod_cast Nat.sqrt_le' (N / x)
            _ ≤ (N : ℝ) / (x : ℝ) := by
                  exact Nat.cast_div_le
    _ =
        (N : ℝ) *
          ∑ x ∈ smoothSquareKernelSet X N, (x : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [div_eq_mul_inv]

/-- Elementary smooth square-pair estimate in finite-kernel form. -/
theorem smoothPairCount_le_mul_smoothSquareKernelWeight
    (X N : ℕ) :
    smoothPairCount X N ≤ (N : ℝ) * smoothSquareKernelWeight X N :=
  (smoothPairCount_le_card_smoothKernelTripleSet X N).trans
    (card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight X N)

/-- Normalized large-prime contribution. -/
noncomputable def largePrimeProcess (omega : Omega) (X N : ℕ) : ℝ :=
  largePrimeContribution omega X N / Real.sqrt (N : ℝ)

/-- The coefficient of the fresh sign `eps p` in the normalized large-prime
process. After conditioning on coordinates up to `X`, these coefficients are
fixed for `p > X`. -/
noncomputable def largePrimeCoeff
    (omega : Omega) (_X N p : ℕ) : ℝ :=
  S omega (N / p) / Real.sqrt (N : ℝ)

/-- The unshifted normalized partial sum splits into smooth and large-prime
processes in the Harper range. -/
theorem cutoffNormSum_eq_smoothProcess_add_largePrimeProcess
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    cutoffNormSum omega N =
      smoothProcess omega X N + largePrimeProcess omega X N := by
  unfold cutoffNormSum smoothProcess largePrimeProcess
  rw [S_eq_smoothSum_add_largePrimeContribution omega hN]
  ring

/-- The large-prime process as a finite signed sum with explicit coefficients. -/
theorem largePrimeProcess_eq_sum_coeff
    (omega : Omega) (X N : ℕ) :
    largePrimeProcess omega X N =
      ∑ p ∈ largePrimeInterval X N,
        eps omega p * largePrimeCoeff omega X N p := by
  unfold largePrimeProcess largePrimeContribution largePrimeCoeff
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _hp => ?_
  ring

/-- Coordinate signs have absolute value one. -/
@[simp] theorem abs_eps (omega : Omega) (p : ℕ) :
    |eps omega p| = 1 := by
  unfold eps
  by_cases h : omega p <;> simp [h]

/-- If every summand up to `N` is `X`-smooth, the smooth sum is the full
summatory function. -/
theorem smoothSum_eq_S_of_forall_smooth
    (omega : Omega) {X N : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 N, IsXSmooth X n) :
    smoothSum omega X N = S omega N := by
  classical
  unfold smoothSum S
  rw [Finset.filter_true_of_mem h]

/-- A two-scale version of the quotient localization.  If the endpoint lies
below `X * Y`, then every coefficient attached to a prime above `X` has cutoff
strictly below `Y`.

In the Harper cloud one takes `N < X^(4/3)` and `Y = X^(1/3)`.  This records
the useful fact that the fresh-prime coefficient vector only sees the small
prime coordinates, leaving the whole middle range `(Y, X]` as independent
screen randomness. -/
theorem quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval
    {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    N / p < Y := by
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp with
    ⟨_hp_prime, hXp, _hpN⟩
  have hYpos : 0 < Y := by
    by_contra hY
    have hYzero : Y = 0 := Nat.eq_zero_of_not_pos hY
    simp [hYzero] at hN
  by_contra hquot
  have hYle : Y ≤ N / p := le_of_not_gt hquot
  have hYp_le : Y * p ≤ N := Nat.mul_le_of_le_div p Y N hYle
  have hXY_lt : X * Y < p * Y := Nat.mul_lt_mul_of_pos_right hXp hYpos
  have hpY_le : p * Y ≤ N := by simpa [Nat.mul_comm] using! hYp_le
  omega

/-- Under the two-scale product bound, a fresh coefficient is already the
`Y`-smooth quotient sum.  Thus it is determined by prime signs at most `Y`,
even though the fresh-prime decomposition itself is made at the larger cutoff
`X`. -/
theorem S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval
    (omega : Omega) {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    S omega (N / p) = smoothSum omega Y (N / p) := by
  have hquot : N / p < Y :=
    quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval hN hp
  exact
    (smoothSum_eq_S_of_forall_smooth
      (omega := omega) (X := Y) (N := N / p) (by
        intro m hm
        exact isXSmooth_of_lt
          ((Finset.mem_Icc.mp hm).2.trans_lt hquot))).symm

/-- The normalized fresh coefficient inherits the same sharper small-prime
localization. -/
theorem largePrimeCoeff_eq_smallerSmoothSum
    (omega : Omega) {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    largePrimeCoeff omega X N p =
      smoothSum omega Y (N / p) / Real.sqrt (N : ℝ) := by
  unfold largePrimeCoeff
  rw [S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval omega hN hp]

/-- Products of two model values are integrable. -/
theorem integrable_f_mul_f (a b : ℕ) :
    Integrable (fun omega : Omega => f omega a * f omega b) mu := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact ((measurable_f a).mul (measurable_f b)).aestronglyMeasurable
  · exact ae_of_all _ fun omega => by
      simp [abs_f]

/-- Orthogonality for a product of two model values. -/
theorem integral_f_mul_f_eq_squareIndicator
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫ omega, f omega a * f omega b ∂mu =
      squareIndicator (a * b) := by
  let idx : Bool → ℕ := fun t => if t then a else b
  have hpos : ∀ t, t ∈ (Finset.univ : Finset Bool) → 0 < idx t := by
    intro t _ht
    cases t
    · exact hb
    · exact ha
  have h := integral_prod_f_indexed
    (I := (Finset.univ : Finset Bool)) (n := idx) hpos
  have hfun :
      (fun omega : Omega => f omega a * f omega b)
        =
      (fun omega : Omega => ∏ t, f omega (idx t)) := by
    funext omega
    simp [idx]
  have hprod : (∏ t ∈ (Finset.univ : Finset Bool), idx t) = a * b := by
    simp [idx]
  rw [hfun, h, hprod]

/-- Squared summatory functions are integrable. -/
theorem integrable_S_sq (N : ℕ) :
    Integrable (fun omega : Omega => (S omega N) ^ 2) mu := by
  refine
    Integrable.of_bound
      ((measurable_S N).pow_const 2).aestronglyMeasurable
      ((N : ℝ) ^ 2) ?_
  exact ae_of_all _ fun omega => by
    have hS := abs_S_le omega N
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (S omega N))]
    have hSsq : (S omega N) ^ 2 = |S omega N| ^ 2 := by
      rw [sq_abs]
    rw [hSsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2

/-- Products of two summatory functions are integrable. -/
theorem integrable_S_mul_S (M N : ℕ) :
    Integrable (fun omega : Omega => S omega M * S omega N) mu := by
  refine
    Integrable.of_bound
      ((measurable_S M).mul (measurable_S N)).aestronglyMeasurable
      ((M : ℝ) * (N : ℝ)) ?_
  exact ae_of_all _ fun omega => by
    have hM := abs_S_le omega M
    have hN := abs_S_le omega N
    rw [Real.norm_eq_abs, abs_mul]
    exact
      mul_le_mul hM hN (abs_nonneg _) (by exact_mod_cast Nat.zero_le M)

/-- Smooth-remainder second moment as an explicit finite square-pair count. -/
theorem integral_smoothSum_sq_eq_smoothPairCount (X N : ℕ) :
    ∫ omega, (smoothSum omega X N) ^ 2 ∂mu =
      smoothPairCount X N := by
  classical
  unfold smoothSum smoothPairCount
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      have ha_pos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb_pos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      exact integral_f_mul_f_eq_squareIndicator ha_pos hb_pos
    · intro b _hb
      exact integrable_f_mul_f a b
  · intro a _ha
    exact
      integrable_finsetSum
        ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
        fun b _hb => integrable_f_mul_f a b

/-- Squared smooth remainders are integrable. -/
theorem integrable_smoothSum_sq (X N : ℕ) :
    Integrable (fun omega : Omega => (smoothSum omega X N) ^ 2) mu := by
  classical
  unfold smoothSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  exact
    integrable_finsetSum
      ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
      fun a _ha =>
        integrable_finsetSum
          ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
          fun b _hb => integrable_f_mul_f a b

/-- Squared normalized smooth remainders are integrable. -/
theorem integrable_smoothProcess_sq (X N : ℕ) :
    Integrable (fun omega : Omega => (smoothProcess omega X N) ^ 2) mu := by
  refine
    ((integrable_smoothSum_sq X N).div_const
      ((Real.sqrt (N : ℝ)) ^ 2)).congr ?_
  exact ae_of_all _ fun omega => by
    change
      (smoothSum omega X N) ^ 2 / (Real.sqrt (N : ℝ)) ^ 2 =
        (smoothProcess omega X N) ^ 2
    unfold smoothProcess
    ring

/-- Normalized smooth-remainder second moment as a finite square-pair count. -/
theorem integral_smoothProcess_sq_eq_smoothPairCount_div (X N : ℕ) :
    ∫ omega, (smoothProcess omega X N) ^ 2 ∂mu =
      smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
  calc
    ∫ omega, (smoothProcess omega X N) ^ 2 ∂mu
        =
        ∫ omega,
          (smoothSum omega X N) ^ 2 / (Real.sqrt (N : ℝ)) ^ 2 ∂mu := by
          apply integral_congr_ae
          exact ae_of_all _ fun omega => by
            unfold smoothProcess
            ring
    _ =
        (∫ omega, (smoothSum omega X N) ^ 2 ∂mu) /
          (Real.sqrt (N : ℝ)) ^ 2 := by
          rw [integral_div]
    _ = smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
          rw [integral_smoothSum_sq_eq_smoothPairCount]

/-- The normalized smooth process is measurable for each pair of cutoffs. -/
theorem measurable_smoothProcess (X N : ℕ) :
    Measurable fun omega : Omega => smoothProcess omega X N := by
  classical
  unfold smoothProcess smoothSum
  exact
    (Finset.measurable_sum _ fun n _hn => measurable_f n).div_const _

end Problem1144
end Erdos
