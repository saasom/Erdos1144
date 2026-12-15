module

public import Erdos.Problem1144.HarperCandidateFinalCertificate

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

namespace Erdos
namespace Problem1144

/-- Erdős #1144: almost surely, the normalized complete random
multiplicative sums have arbitrarily late positive excursions above every
real threshold. The stationary candidate certificate is fully instantiated. -/
theorem erdos1144 : Erdos1144 := by
  obtain ⟨p, hp, hcertificate⟩ := candidate_scheduledGaussianRobustCrossing_certificate
  exact erdos1144_of_candidateScheduledGaussianRobustCrossing
    (α := 7 / 6) (β := 5 / 4) (κ := 18) (ρ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp hcertificate

end Problem1144
end Erdos
