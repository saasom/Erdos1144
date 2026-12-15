module

public import Erdos.Problem1144.Multiplicativity
public import Erdos.Problem1144.Targets
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Transferring the positive limsup by the law of the prime values

The event depends only on the prime sequence. Rebuild all positive integers from
their lists of prime factors, retaining repetitions. This works even if complete
multiplicativity holds only almost surely on the original probability space.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace Erdos.Problem1144
noncomputable section

private def fromPrimes (x : Nat.Primes → ℝ) (n : ℕ) : ℝ :=
  (n.primeFactorsList.map fun p => if h : p.Prime then x ⟨p, h⟩ else 1).prod

private theorem measurable_fromPrimes (n : ℕ) :
    Measurable fun x => fromPrimes x n := by
  unfold fromPrimes
  induction n.primeFactorsList with
  | nil => exact measurable_const
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul ?_ ih
    by_cases h : p.Prime
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const

private theorem fromPrimes_eq (g : ℕ → ℝ) (hg : g 1 = 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a * g b)
    {n : ℕ} (hn : 0 < n) :
    fromPrimes (fun p => g p.val) n = g n := by
  suffices ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) →
      (l.map fun p => if _ : p.Prime then g p else 1).prod = g l.prod by
    simpa only [Nat.prod_primeFactorsList hn.ne'] using!
      this n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  intro l
  induction l with
  | nil => simp [hg]
  | cons p l ih =>
    intro h
    have hp := h p List.mem_cons_self
    have hl := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hpos : 0 < l.prod := List.prod_pos fun q hq => (hl q hq).pos
    simp only [List.map_cons, List.prod_cons, hm p _ hp.pos hpos, ih hl, dite_eq_left hp]

private def peak (g : ℕ → ℝ) : EReal :=
  limsup (fun N : ℕ => (((∑ m ∈ Finset.Icc 1 N, g m) / Real.sqrt N : ℝ) : EReal)) atTop

private theorem peak_fromPrimes (g : ℕ → ℝ) (hg : g 1 = 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a * g b) :
    peak (fromPrimes (fun p => g p.val)) = peak g := by
  unfold peak
  have heq (N : ℕ) : (∑ m ∈ Finset.Icc 1 N, fromPrimes (fun p => g p.val) m) =
      ∑ m ∈ Finset.Icc 1 N, g m :=
    Finset.sum_congr rfl (fun _ h => fromPrimes_eq g hg hm (Finset.mem_Icc.mp h).1)
  simp_rw [heq]

private theorem peak_measurable :
    MeasurableSet {x : Nat.Primes → ℝ | peak (fromPrimes x) = ⊤} := by
  apply measurableSet_eq_fun _ measurable_const
  unfold peak
  refine Measurable.limsup fun n => Measurable.coe_real_ereal ?_
  exact (Finset.measurable_sum _ fun m _ => measurable_fromPrimes m).div_const _

private theorem peak_top (h : Erdos1144) : ∀ᵐ ω ∂mu, peak (f ω) = ⊤ := by
  filter_upwards [h] with ω hω
  refine (EReal.eq_top_iff_forall_lt _).mpr fun A => ?_
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one A)) ?_
  refine le_limsup_of_frequently_le ?_
  apply (tendsto_add_atTop_nat 1).frequently
  exact (hω (A + 1)).mono fun _ hN => EReal.coe_le_coe hN

private theorem prime_eq (ω : Omega) (p : Nat.Primes) : f ω p.val = boolSign (ω p.val) := by
  simpa using! f_prime_mul ω p.property (show 0 < 1 by decide)

private theorem joint_prime_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℕ → ℝ} (hi : iIndepFun (fun (p : Nat.Primes) ω => g ω p.val) P)
    (hl : ∀ p : Nat.Primes, HasLaw (fun ω => g ω p.val)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) P) :
    P.map (fun ω (p : Nat.Primes) => g ω p.val) =
      mu.map (fun ω (p : Nat.Primes) => f ω p.val) := by
  have hb := measurable_of_finite boolSign
  have hi' : iIndepFun (fun (p : Nat.Primes) (ω : Omega) => boolSign (ω p.val)) mu :=
    (iIndepFun_coordinates.precomp Nat.Primes.coe_nat_injective).comp
      (fun _ => boolSign) (fun _ => hb)

  simp_rw [prime_eq]
  refine (hi.map_fun_eq_infinitePi_map₀' (fun p => (hl p).aemeasurable)).trans ?_
  refine Eq.trans ?_ (hi'.map_fun_eq_infinitePi_map (fun p => hb.comp (measurable_pi_apply p.val))).symm
  congr 1
  funext p

  rw [(hl p).map_eq, ← Measure.map_map hb (measurable_pi_apply _), map_eval_mu,
    coin, Measure.map_add _ _ hb, Measure.map_smul _ hb.aemeasurable,
    Measure.map_smul _ hb.aemeasurable, Measure.map_dirac, Measure.map_dirac]
  rfl

/-- Transfer the canonical result to any realization with the prescribed prime law. -/
public theorem transfer_prime_law (h : Erdos1144)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℕ → ℝ}
    (hm : ∀ᵐ ω ∂P, g ω 1 = 1 ∧
      ∀ a b : ℕ, 0 < a → 0 < b → g ω (a * b) = g ω a * g ω b)
    (hi : iIndepFun (fun (p : Nat.Primes) ω => g ω p.val) P)
    (hl : ∀ p : Nat.Primes, HasLaw (fun ω => g ω p.val)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) P) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (((∑ m ∈ Finset.Icc 1 N, g ω m) / Real.sqrt N : ℝ) : EReal)) atTop = ⊤ := by
  have hμ : ∀ᵐ x ∂mu.map (fun ω (p : Nat.Primes) => f ω p.val), peak (fromPrimes x) = ⊤ := by
    have mf : Measurable (fun ω (p : Nat.Primes) => f ω p.val) := Measurable.of_eval fun p => measurable_f p.val
    refine (ae_map_iff mf.aemeasurable peak_measurable).mpr ?_
    filter_upwards [peak_top h] with ω hω
    rwa [peak_fromPrimes _ (f_one ω) (fun _ _ => f_mul_of_pos ω)]
  have mg : AEMeasurable (fun ω (p : Nat.Primes) => g ω p.val) P := AEMeasurable.of_eval fun p => (hl p).aemeasurable
  rw [← joint_prime_law hi hl, ae_map_iff mg peak_measurable] at hμ
  filter_upwards [hm, hμ] with ω hω hx
  rw [peak_fromPrimes _ hω.1 hω.2] at hx
  exact hx

end
end Erdos.Problem1144
