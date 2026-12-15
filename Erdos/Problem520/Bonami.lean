module

public import Mathlib

-- Adapted from saasom/Erdos1144 for Lean 4.35.0.
@[expose] public section

open scoped BigOperators

namespace Erdos
namespace Problem520

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

end Problem520
end Erdos
