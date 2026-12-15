module

public import Erdos.Problem1144.HarperCandidateSpectralCovariance

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open MeasureTheory Set

namespace Erdos.Problem1144

/-- The common variance bound in candidate equation (23). -/
noncomputable def candidateCompleteStationaryTailVariance (ω : Omega) (c T W : ℝ) : ℝ :=
  (1 / T) * ∫ t in Ioi (c * T), Real.exp (-2 * W * t / T) *
    harperCandidateLogProcess ω t ^ 2

end Erdos.Problem1144
