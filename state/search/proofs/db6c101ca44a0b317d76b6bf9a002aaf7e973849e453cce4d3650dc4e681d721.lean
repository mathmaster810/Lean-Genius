import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (x : ℝ), 125 / 8 = x / 12 → x = 375 / 2 := by
  intros
  nlinarith
#print axioms GeniusTarget
