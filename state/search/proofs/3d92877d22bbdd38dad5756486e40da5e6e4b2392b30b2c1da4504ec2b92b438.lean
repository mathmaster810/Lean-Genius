import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (x : ℝ), x ^ 2 - 5 * x - 4 ≤ 10 → x ≥ -2 ∧ x ≤ 7 := by
  intros
  constructor
  nlinarith
  nlinarith
#print axioms GeniusTarget
