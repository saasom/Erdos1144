module

public import Erdos.Problem1144.HarperGaussianFenceSummation
public import Erdos.Problem1144.HarperShiftedLatticeAveraging

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

/-!
# Fixed-start one-height logarithmic ballot

The earlier transfer discarded the whole Gaussian moderate-box complement.
That absolute error forced the scheduled start to grow with the path length.
For the actual logarithmic core this loss is unnecessary: its two-sided path
corridor bounds every coordinate linearly in elapsed time, while the scheduled
moderate radius grows exponentially in the absolute block index.  From one
fixed block onward the core is therefore contained in the moderate box
pointwise.
-/

/-- Every increment of a path in the schedule-free logarithmic core is at
most linear in elapsed time. -/
theorem abs_coordinate_le_of_gaussianLogBallotCore
    {n : Nat} {omega : Fin n -> Real}
    (homega : omega ∈ harper1144GaussianLogBallotCoreEvent n)
    (i : Fin n) :
    |omega i| <= 128 * (((i.val + 1 : Nat) : Real)) := by
  apply abs_coordinate_le_of_linear_partialSum_guard omega
  · intro k
    have hk :=
      (Problem520.mem_harperPartialSumBarrierSet.mp homega k).1
    nlinarith
  · intro k
    have hk :=
      (Problem520.mem_harperPartialSumBarrierSet.mp homega k).2
    have harg : (1 : Real) <= ((k.val + 1 : Nat) : Real) := by
      exact_mod_cast (show 1 <= k.val + 1 by omega)
    have hlog : 0 <= Real.log ((k.val + 1 : Nat) : Real) :=
      Real.log_nonneg harg
    nlinarith

/-- From block `30` onward, the scheduled moderate radius contains the
coordinate envelope forced by the logarithmic core. -/
theorem gaussianLogBallotCore_coordinate_le_scheduledModerateRadius
    {start n : Nat} (hstart : 30 <= start)
    {omega : Fin n -> Real}
    (homega : omega ∈ harper1144GaussianLogBallotCoreEvent n)
    (i : Fin n) :
    |omega i| <=
      Problem520.harperScheduledModerateRadius start n i := by
  have hcoord := abs_coordinate_le_of_gaussianLogBallotCore homega i
  have henvelope :=
    harperScheduled_linearEnvelope_le_moderateWindow hstart i.val
  have hradius :=
    Problem520.one_eighth_sqrt_two_pow_le_harperScheduledModerateRadius
      i (by omega : 8 <= start + (i : Nat))
  have hi : (0 : Real) <= ((i.val + 1 : Nat) : Real) := by positivity
  nlinarith

/-- The Gaussian logarithmic core lies in the full scheduled moderate box
for every path length once the start is fixed at block `30` or later. -/
theorem harper1144GaussianLogBallotCoreEvent_subset_coordinateBox
    {start n : Nat} (hstart : 30 <= start) :
    harper1144GaussianLogBallotCoreEvent n ⊆
      Problem520.harperCoordinateBox
        (Problem520.harperScheduledModerateRadius start n) := by
  intro omega homega
  rw [Problem520.mem_harperCoordinateBox]
  intro i
  exact gaussianLogBallotCore_coordinate_le_scheduledModerateRadius
    hstart homega i

/-- The core simultaneously supplies the contracted barrier and the
moderate-coordinate condition consumed by reverse finite slicing. -/
theorem harper1144GaussianLogBallotCoreEvent_subset_contracted_inter_box
    {start n : Nat} (hstart : 30 <= start) :
    harper1144GaussianLogBallotCoreEvent n ⊆
      harper1144ContractedGaussianLogBallotEvent start n ∩
        Problem520.harperCoordinateBox
          (Problem520.harperScheduledModerateRadius start n) := by
  intro omega homega
  exact ⟨
    harper1144GaussianLogBallotCoreEvent_subset_contracted
      (hstart.trans' (by norm_num)) homega,
    harper1144GaussianLogBallotCoreEvent_subset_coordinateBox
      hstart homega⟩

end

end Problem1144
end Erdos
