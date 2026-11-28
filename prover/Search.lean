import Mathlib
open Lean Meta Elab Tactic

-- Bounded AND/OR depth-first exploration. The state includes every unsolved goal.
-- No theorem-specific hints, no unsafe axiom, no network, no external model.
namespace Genius
abbrev Action := String × Syntax
partial def search (ranked : List Action) (depth budget : Nat) :
    TacticM (Option (List String) × Nat) := do
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return (some [], budget)
  if depth == 0 || budget == 0 then return (none, budget)
  let target ← goals.head!.getType
  let introAct : Action := ("intro", (← `(tactic| intro)))
  let splitAct : Action := ("constructor", (← `(tactic| constructor)))
  let structural := if target.isForall then [introAct]
    else if target.getAppFn.isConstOf `And || target.getAppFn.isConstOf `Iff then [splitAct]
    else []
  let mut remaining := budget
  for (label, tac) in structural ++ ranked do
    if remaining == 0 then return (none, 0)
    remaining := remaining - 1
    let saved ← Tactic.saveState
    try
      withoutRecover (evalTactic tac)
      let next ← getUnsolvedGoals
      -- Skip obvious no-ops. This may prune some useful metavariable assignments;
      -- the final proof remains kernel-checked.
      if next != goals then
        let (result, left) ← search ranked (depth - 1) remaining
        remaining := left
        if let some trace := result then
          return (some (label :: trace), remaining)
    catch _ => pure ()
    saved.restore true
  return (none, remaining)

def solve (ranked : List Action) : TacticM Unit := do
  let (result, remaining) ← search ranked 5 96
  match result with
  | some trace => logInfo m!"GENIUS_TRACE {String.intercalate "," trace}; remaining={remaining}"
  | none => throwError "Genius search exhausted its bounded budget"
end Genius
