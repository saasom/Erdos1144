module

public import Mathlib.MeasureTheory.Order.Group.Lattice

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Nat.Log
public import Erdos.Problem520.HarperGaussianBarrier

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520

noncomputable section

/-!
# A killed standard-Gaussian walk

This file iterates the one-step superharmonic estimate from
`HarperGaussianBarrier`.  The recursion is the dynamic-programming value of
the affine terminal potential for a standard-Gaussian walk killed when its
distance from the barrier becomes negative.
-/

/-- The `n`-step killed affine potential.  Starting at distance `x` from the
barrier, a step `z` is retained precisely when `z ≤ x`; after that step the
new distance is `x - z`. -/
noncomputable def gaussianKilledPotential : ℕ → ℝ → ℝ
  | 0, x => x + 2
  | n + 1, x =>
      ∫ z in Iic x, gaussianKilledPotential n (x - z) ∂gaussianReal 0 1

/-- The terminal distance of an unrestricted finite walk. -/
def gaussianWalkTerminalDistance (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) : ℝ :=
  x - ∑ i, omega i

/-- Recursive barrier event, ordered with the first coordinate as the first
Gaussian increment. -/
def gaussianWalkSurvives : (n : ℕ) → ℝ → (Fin n → ℝ) → Prop
  | 0, _x, _omega => True
  | n + 1, x, omega =>
      omega 0 ≤ x ∧ gaussianWalkSurvives n (x - omega 0) (fun i ↦ omega i.succ)

/-- Terminal affine payoff, set to zero on paths killed at the barrier. -/
def gaussianWalkKilledPayoff : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x, _omega => x + 2
  | n + 1, x, omega =>
      if omega 0 ≤ x then
        gaussianWalkKilledPayoff n (x - omega 0) (fun i ↦ omega i.succ)
      else 0

@[simp]
theorem gaussianWalkKilledPayoff_zero (x : ℝ) (omega : Fin 0 → ℝ) :
    gaussianWalkKilledPayoff 0 x omega = x + 2 := rfl

@[simp]
theorem gaussianWalkKilledPayoff_succ (n : ℕ) (x : ℝ)
    (omega : Fin (n + 1) → ℝ) :
    gaussianWalkKilledPayoff (n + 1) x omega =
      if omega 0 ≤ x then
        gaussianWalkKilledPayoff n (x - omega 0) (fun i ↦ omega i.succ)
      else 0 := rfl

theorem measurable_gaussianWalkKilledPayoff_joint (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      gaussianWalkKilledPayoff n p.1 p.2) := by
  induction n with
  | zero =>
      simpa only [gaussianWalkKilledPayoff_zero] using!
        (measurable_fst.add measurable_const)
  | succ n ih =>
      simp only [gaussianWalkKilledPayoff_succ]
      have hhead : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fun i : Fin n ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      apply Measurable.ite
      · exact measurableSet_le hhead measurable_fst
      · exact ih.comp ((measurable_fst.sub hhead).prodMk htail)
      · exact measurable_const

theorem measurable_gaussianWalkKilledPayoff (n : ℕ) (x : ℝ) :
    Measurable (gaussianWalkKilledPayoff n x) := by
  exact (measurable_gaussianWalkKilledPayoff_joint n).comp
    (measurable_const.prodMk measurable_id)

/-- On a surviving path, the killed payoff is its terminal affine
distance. -/
theorem gaussianWalkKilledPayoff_eq_of_survives (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) (h : gaussianWalkSurvives n x omega) :
    gaussianWalkKilledPayoff n x omega =
      gaussianWalkTerminalDistance n x omega + 2 := by
  induction n generalizing x with
  | zero => simp [gaussianWalkTerminalDistance]
  | succ n ih =>
    rw [gaussianWalkKilledPayoff_succ]
    have hfirst : omega 0 ≤ x := h.1
    rw [ite_eq_left hfirst,
      ih (x - omega 0) (fun i ↦ omega i.succ) h.2]
    simp only [gaussianWalkTerminalDistance]
    rw [Fin.sum_univ_succ]
    ring

/-- A killed path has zero payoff. -/
theorem gaussianWalkKilledPayoff_eq_zero_of_not_survives (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) (h : ¬gaussianWalkSurvives n x omega) :
    gaussianWalkKilledPayoff n x omega = 0 := by
  induction n generalizing x with
  | zero => exact (h trivial).elim
  | succ n ih =>
      rw [gaussianWalkKilledPayoff_succ]
      by_cases hfirst : omega 0 ≤ x
      · rw [ite_eq_left hfirst]
        apply ih
        intro htail
        exact h ⟨hfirst, htail⟩
      · rw [ite_eq_right hfirst]

/-- A simple `L¹` majorant for the killed terminal payoff. -/
theorem norm_gaussianWalkKilledPayoff_le (n : ℕ) (x : ℝ)
    (omega : Fin n → ℝ) :
    ‖gaussianWalkKilledPayoff n x omega‖ ≤
      |x| + ∑ i, |omega i| + 2 := by
  by_cases h : gaussianWalkSurvives n x omega
  · rw [gaussianWalkKilledPayoff_eq_of_survives n x omega h]
    simp only [gaussianWalkTerminalDistance]
    calc
      |x - ∑ i, omega i + 2| ≤ |x - ∑ i, omega i| + 2 := by
        simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using!
          abs_add_le (x - ∑ i, omega i) 2
      _ ≤ |x| + |∑ i, omega i| + 2 := by
        gcongr
        exact abs_sub x (∑ i, omega i)
      _ ≤ |x| + ∑ i, |omega i| + 2 := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
  · rw [gaussianWalkKilledPayoff_eq_zero_of_not_survives n x omega h, norm_zero]
    positivity

theorem gaussianWalkTerminalDistance_nonneg_of_survives
    (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) (hx : 0 ≤ x)
    (h : gaussianWalkSurvives n x omega) :
    0 ≤ gaussianWalkTerminalDistance n x omega := by
  induction n generalizing x with
  | zero =>
      simpa [gaussianWalkTerminalDistance] using! hx
  | succ n ih =>
      have htail := ih (x - omega 0) (fun i ↦ omega i.succ)
        (sub_nonneg.mpr h.1) h.2
      simp only [gaussianWalkTerminalDistance] at htail ⊢
      rw [Fin.sum_univ_succ]
      linarith

/-- The measurable finite-path survival event. -/
def gaussianWalkSurvivalSet (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {omega | gaussianWalkSurvives n x omega}

theorem measurableSet_gaussianWalkSurvivalSet (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    MeasurableSet (gaussianWalkSurvivalSet n x) := by
  have heq : gaussianWalkSurvivalSet n x =
      gaussianWalkKilledPayoff n x ⁻¹' Ioi 0 := by
    ext omega
    simp only [gaussianWalkSurvivalSet, mem_ofPred_eq, mem_preimage, mem_Ioi]
    constructor
    · intro h
      rw [gaussianWalkKilledPayoff_eq_of_survives n x omega h]
      linarith [gaussianWalkTerminalDistance_nonneg_of_survives n x omega hx h]
    · intro hpos
      by_contra hsurv
      rw [gaussianWalkKilledPayoff_eq_zero_of_not_survives n x omega hsurv]
        at hpos
      linarith
  rw [heq]
  exact (measurable_gaussianWalkKilledPayoff n x) measurableSet_Ioi

/-- Terminal-density completion of the soft barrier argument.  If the
unrestricted endpoint has Gaussian law and the killed affine potential has
expectation at most its initial value, splitting at terminal distance `r`
gives the displayed near/far estimate. -/
theorem measureReal_gaussianWalk_barrier_le
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {A : Set Omega} (hA : MeasurableSet A)
    {D : Omega → ℝ} (hDmeas : Measurable D)
    {x : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hlaw : P.map D = gaussianReal x v)
    (hDnonneg : ∀ omega ∈ A, 0 ≤ D omega)
    (hDintegrable : IntegrableOn (fun omega ↦ D omega + 2) A P)
    (hweighted : ∫ omega in A, (D omega + 2) ∂P ≤ x + 2) :
    P.real A ≤ (x + 2) / r + r / Real.sqrt (v : ℝ) := by
  let near : Set Omega := D ⁻¹' Icc 0 r
  have hnear : MeasurableSet near := hDmeas measurableSet_Icc
  have hfar : ∀ omega ∈ A \ near, r ≤ D omega + 2 := by
    intro omega homega
    have hD0 : 0 ≤ D omega := hDnonneg omega homega.1
    have hnot : D omega ∉ Icc (0 : ℝ) r := homega.2
    have hrD : r < D omega := by
      by_contra h
      exact hnot ⟨hD0, le_of_not_gt h⟩
    linarith
  have hnearMass : P.real (A ∩ near) ≤
      r * (1 / Real.sqrt (v : ℝ)) := by
    calc
      P.real (A ∩ near) ≤ P.real near :=
        measureReal_mono inter_subset_right
      _ = (P.map D).real (Icc 0 r) := by
        exact (map_measureReal_apply hDmeas measurableSet_Icc).symm
      _ = (gaussianReal x v).real (Icc 0 r) := by rw [hlaw]
      _ ≤ r / Real.sqrt (v : ℝ) := by
        simpa only [sub_zero] using!
          gaussianReal_real_Icc_le_inv_sqrt x hv hr.le
      _ = r * (1 / Real.sqrt (v : ℝ)) := by ring
  have hsplit := measureReal_barrier_le_of_terminal_split P hA hnear hr
    (D := fun omega ↦ D omega + 2)
    (fun omega homega ↦ by linarith [hDnonneg omega homega])
    hDintegrable hfar hweighted hnearMass
  simpa only [div_eq_mul_inv, one_mul] using! hsplit

/-- The genuinely optimized near/far split.  Its square-root dependence on
the starting potential is the form suitable for a dyadic Markov bootstrap. -/
theorem measureReal_gaussianWalk_barrier_le_optimized
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {A : Set Omega} (hA : MeasurableSet A)
    {D : Omega → ℝ} (hDmeas : Measurable D)
    {x : ℝ} (hx : 0 ≤ x) {v : ℝ≥0} (hv : v ≠ 0)
    (hlaw : P.map D = gaussianReal x v)
    (hDnonneg : ∀ omega ∈ A, 0 ≤ D omega)
    (hDintegrable : IntegrableOn (fun omega ↦ D omega + 2) A P)
    (hweighted : ∫ omega in A, (D omega + 2) ∂P ≤ x + 2) :
    P.real A ≤
      2 * Real.sqrt (x + 2) / Real.sqrt (Real.sqrt (v : ℝ)) := by
  let a : ℝ := x + 2
  let b : ℝ := Real.sqrt (v : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hvreal : 0 < (v : ℝ) := by positivity
  have hb : 0 < b := by exact Real.sqrt_pos.2 hvreal
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hr : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have hbase := measureReal_gaussianWalk_barrier_le P hA hDmeas hv hr
    hlaw hDnonneg hDintegrable hweighted
  have hsqrtMul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := by
    rw [Real.sqrt_mul ha.le]
  calc
    P.real A ≤ a / Real.sqrt (a * b) + Real.sqrt (a * b) / b := by
      simpa only [a, b] using! hbase
    _ = 2 * Real.sqrt a / Real.sqrt b := by
      rw [hsqrtMul]
      have hsaSq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
      have hsbSq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
      field_simp [hsa.ne', hsb.ne', hb.ne']
      nlinarith
    _ = 2 * Real.sqrt (x + 2) /
        Real.sqrt (Real.sqrt (v : ℝ)) := by rfl

/-! ## Markov concatenation -/

/-- A terminal payoff evaluated only on paths that survive. -/
noncomputable def gaussianWalkKilledTerminalPayoff
    (f : ℝ → ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x, _omega => f x
  | n + 1, x, omega =>
      if omega 0 ≤ x then
        gaussianWalkKilledTerminalPayoff f n (x - omega 0)
          (fun i ↦ omega i.succ)
      else 0

theorem measurable_gaussianWalkKilledTerminalPayoff_joint
    {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      gaussianWalkKilledTerminalPayoff f n p.1 p.2) := by
  induction n with
  | zero => simpa [gaussianWalkKilledTerminalPayoff] using! hf.comp measurable_fst
  | succ n ih =>
      simp only [gaussianWalkKilledTerminalPayoff]
      have hhead : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fun i : Fin n ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      apply Measurable.ite
      · exact measurableSet_le hhead measurable_fst
      · exact ih.comp ((measurable_fst.sub hhead).prodMk htail)
      · exact measurable_const

theorem measurable_gaussianWalkKilledTerminalPayoff
    {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) (x : ℝ) :
    Measurable (gaussianWalkKilledTerminalPayoff f n x) :=
  (measurable_gaussianWalkKilledTerminalPayoff_joint hf n).comp
    (measurable_const.prodMk measurable_id)

theorem norm_gaussianWalkKilledTerminalPayoff_le
    {f : ℝ → ℝ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    (n : ℕ) (x : ℝ) (omega : Fin n → ℝ) :
    ‖gaussianWalkKilledTerminalPayoff f n x omega‖ ≤ C := by
  induction n generalizing x with
  | zero => simpa [gaussianWalkKilledTerminalPayoff] using! hC x
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff]
      split_ifs
      · exact ih (x - omega 0) (fun i ↦ omega i.succ)
      · simpa only [norm_zero] using! (norm_nonneg (f x)).trans (hC x)

theorem gaussianWalkKilledTerminalPayoff_eq_of_survives
    (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (omega : Fin n → ℝ)
    (h : gaussianWalkSurvives n x omega) :
    gaussianWalkKilledTerminalPayoff f n x omega =
      f (gaussianWalkTerminalDistance n x omega) := by
  induction n generalizing x with
  | zero => simp [gaussianWalkKilledTerminalPayoff, gaussianWalkTerminalDistance]
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff, ite_eq_left h.1,
        ih (x - omega 0) (fun i ↦ omega i.succ) h.2]
      simp only [gaussianWalkTerminalDistance]
      rw [Fin.sum_univ_succ]
      congr 1
      ring

theorem gaussianWalkKilledTerminalPayoff_eq_zero_of_not_survives
    (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (omega : Fin n → ℝ)
    (h : ¬gaussianWalkSurvives n x omega) :
    gaussianWalkKilledTerminalPayoff f n x omega = 0 := by
  induction n generalizing x with
  | zero => exact (h trivial).elim
  | succ n ih =>
      rw [gaussianWalkKilledTerminalPayoff]
      by_cases hfirst : omega 0 ≤ x
      · rw [ite_eq_left hfirst]
        exact ih (x - omega 0) (fun i ↦ omega i.succ)
          (fun htail ↦ h ⟨hfirst, htail⟩)
      · rw [ite_eq_right hfirst]

/-- Cauchy--Schwarz in the exact square-root form used by the barrier
bootstrap. -/
theorem integral_sqrt_le_sqrt_measure_mul_integral
    {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsFiniteMeasure P] {g : Omega → ℝ} (hgmeas : Measurable g)
    (hgnonneg : 0 ≤ᵐ[P] g) (hgint : Integrable g P) :
    (∫ omega, Real.sqrt (g omega) ∂P) ≤
      Real.sqrt (P.real univ) * Real.sqrt (∫ omega, g omega ∂P) := by
  have hsmeas : AEStronglyMeasurable (fun omega ↦ Real.sqrt (g omega)) P :=
    (Real.continuous_sqrt.measurable.comp hgmeas).aestronglyMeasurable
  have hsquare : Integrable (fun omega ↦ (Real.sqrt (g omega)) ^ 2) P := by
    apply hgint.congr
    filter_upwards [hgnonneg] with omega homega
    exact (Real.sq_sqrt homega).symm
  have hsLp : MemLp (fun omega ↦ Real.sqrt (g omega)) 2 P :=
    (memLp_two_iff_integrable_sq hsmeas).2 hsquare
  have hsLp' : MemLp (fun omega ↦ Real.sqrt (g omega))
      (ENNReal.ofReal (2 : ℝ)) P := by simpa using! hsLp
  have honeMeas : AEStronglyMeasurable (fun _omega : Omega ↦ (1 : ℝ)) P :=
    aestronglyMeasurable_const
  have honeLp : MemLp (fun _omega : Omega ↦ (1 : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq honeMeas).2 (by
      simpa only [one_pow] using! (integrable_const (μ := P) (1 : ℝ)))
  have honeLp' : MemLp (fun _omega : Omega ↦ (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) P := by simpa using! honeLp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (μ := P)
    (f := fun _omega : Omega ↦ (1 : ℝ))
    (g := fun omega ↦ Real.sqrt (g omega))
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun omega ↦ Real.sqrt_nonneg (g omega))
    honeLp' hsLp'
  have hsquareIntegral :
      (∫ omega, (Real.sqrt (g omega)) ^ (2 : ℝ) ∂P) =
        ∫ omega, g omega ∂P := by
    apply integral_congr_ae
    filter_upwards [hgnonneg] with omega homega
    simpa using! Real.sq_sqrt homega
  have honeIntegral :
      (∫ _omega : Omega, (1 : ℝ) ^ (2 : ℝ) ∂P) = P.real univ := by
    simp
  rw [honeIntegral, hsquareIntegral] at hholder
  simpa only [one_mul, Real.sqrt_eq_rpow] using! hholder

/-! ## Constant-variance rescaling -/

/-! ## Deterministic moving upper barriers -/

/-- Survival below an absolute, time-dependent barrier, with `s` the sum
already accumulated before this segment. -/
def gaussianWalkTimeBarrierSurvives :
    (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | 0, _s, _b, _omega => True
  | n + 1, s, b, omega =>
      s + omega 0 ≤ b 0 ∧
        gaussianWalkTimeBarrierSurvives n (s + omega 0)
          (fun i ↦ b i.succ) (fun i ↦ omega i.succ)

def gaussianWalkTimeBarrierSet (n : ℕ) (s : ℝ) (b : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {omega | gaussianWalkTimeBarrierSurvives n s b omega}

theorem gaussianWalkTimeBarrierSurvives_mono
    (n : ℕ) (s : ℝ) {b c : Fin n → ℝ}
    (hbc : ∀ i, b i ≤ c i) {omega : Fin n → ℝ}
    (h : gaussianWalkTimeBarrierSurvives n s b omega) :
    gaussianWalkTimeBarrierSurvives n s c omega := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
      exact ⟨h.1.trans (hbc 0),
        ih (s + omega 0) (fun i ↦ hbc i.succ) h.2⟩

end
end Problem520
end Erdos
