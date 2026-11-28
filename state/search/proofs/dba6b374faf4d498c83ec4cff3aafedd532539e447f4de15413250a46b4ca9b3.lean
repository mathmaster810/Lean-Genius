import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (q e : ℂ), q = 2 - 2 * Complex.I → e = 5 + 5 * Complex.I → q * e = 20 := by
  intros
  aesop
  ring
  norm_num
#print axioms GeniusTarget
