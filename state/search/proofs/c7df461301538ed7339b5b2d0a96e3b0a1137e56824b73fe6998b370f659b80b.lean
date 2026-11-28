import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (a b : ℝ), 3 * a + 2 * b = 12 → a = 4 → b = 0 := by
  intros
  nlinarith
#print axioms GeniusTarget
