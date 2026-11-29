import Mathlib
open BigOperators Real Nat Topology Rat
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
theorem GeniusTarget : ∀ (G : Type) [Group G] (a b : G), (a*b)*b⁻¹*a⁻¹ = 1 := by
  intros
  simp_all <;> omega
#print axioms GeniusTarget
