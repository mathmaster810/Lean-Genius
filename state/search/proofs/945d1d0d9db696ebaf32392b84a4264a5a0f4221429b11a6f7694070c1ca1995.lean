import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : abs ((120 : ℝ) / 100 * 30 - 130 / 100 * 20) = 10 := by
  intros
  norm_num
#print axioms GeniusTarget
