import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (n : ℤ), n % 2 = 1 → (n+1) % 2 = 0 := by
  intros
  simp_all <;> omega
#print axioms GeniusTarget
