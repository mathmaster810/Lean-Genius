import Mathlib
open Lean Meta Elab Tactic

namespace GeniusFrontier
abbrev Action := String × Syntax
structure Node where
  snapshot : Tactic.SavedState
  trace : List String
  score : Nat
 

-- Include all unsolved goals and local contexts. This is an approximate
-- transposition key, NOT a logical equivalence certificate.
def fingerprint (goals : List MVarId) : TacticM String := do
  let parts ← goals.mapM fun g => do
    return (← ppGoal g).pretty
  return String.intercalate "\n---\n" parts

-- Lower score is preferred. Goal count/size are inexpensive value heuristics.
-- Preserve diversity with bounded best-first exploration, not a single DFS path.
def priority (depth goals size rank : Nat) : Nat :=
  18 * depth + 35 * goals + min 120 (size / 24) + rank

def best (nodes : Array Node) : Nat := Id.run do
  let mut idx := 0
  let mut lowest := 1000000000
  for i in [:nodes.size] do
    if let some n := nodes[i]? then
      if n.score < lowest then
        idx := i
        lowest := n.score
  return idx

def actionsFor (ranked : List Action) (g : MVarId) : TacticM (List Action) := do
  let target ← g.getType
  let introAct : Action := ("intro", (← `(tactic| intro)))
  let splitAct : Action := ("constructor", (← `(tactic| constructor)))
  let structural := if target.isForall then [introAct]
    else if target.getAppFn.isConstOf `And || target.getAppFn.isConstOf `Iff then [splitAct]
    else []
  return structural ++ ranked

def solve (ranked : List Action) : TacticM Unit := do
  let root ← Tactic.saveState
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  let rootKey ← fingerprint goals
  let mut frontier : Array Node := #[{ snapshot := root, trace := [], score := 0 }]
  let mut seen : Std.HashSet String := {}
  seen := seen.insert rootKey
  let mut used : Nat := 0
  let mut expanded : Nat := 0
  let mut duplicates : Nat := 0
  -- Finite budgets; only actual closed goals count as successes.
  for _ in [:32] do
    if frontier.isEmpty || used >= 128 then break
    let idx := best frontier
    let some node := frontier[idx]? | throwError "Invalid frontier index"
    frontier := frontier.extract 0 idx ++ frontier.extract (idx+1) frontier.size
    node.snapshot.restore true
    let gs ← getUnsolvedGoals
    if gs.isEmpty then
      logInfo m!"GENIUS_TRACE {String.intercalate "," node.trace}; remaining={128-used}"
      logInfo m!"GENIUS_STATS attempts={used} expanded={expanded} duplicates={duplicates}"
      return
    if node.trace.length >= 8 then continue
    expanded := expanded + 1
    let actions ← actionsFor ranked gs.head!
    let mut rank := 0
    for (label, tac) in actions do
      if used >= 128 then break
      rank := rank + 1
      node.snapshot.restore true
      used := used + 1
      try
        withoutRecover (evalTactic tac)
        let next ← getUnsolvedGoals
        let path := node.trace ++ [label]
        if next.isEmpty then
          logInfo m!"GENIUS_TRACE {String.intercalate "," path}; remaining={128-used}"
          logInfo m!"GENIUS_STATS attempts={used} expanded={expanded} duplicates={duplicates}"
          return
        let key ← fingerprint next
        if seen.contains key then
          duplicates := duplicates + 1
        else
          seen := seen.insert key
          let snap ← Tactic.saveState
          if frontier.size < 48 then
            frontier := frontier.push { snapshot := snap, trace := path,
              score := priority path.length next.length key.length rank }
      catch _ => pure ()
  root.restore true
  throwError "Genius frontier exhausted; attempts={used} expanded={expanded} duplicates={duplicates}"
end GeniusFrontier
