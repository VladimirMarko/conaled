import Lean
open Lean Elab Tactic Meta

elab "show_context " site:str : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar || target.hasSorry then throwError "unknown target"
  let mut entries := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t ← instantiateMVars decl.type
    if t.hasMVar || t.hasSorry then throwError "blocked context"
    let shown := toString (← ppExpr t)
    let compatible ← withoutModifyingState do
      -- Keep conversion probes independent.
      isDefEq t target
    entries := entries.push (decl.userName.toString, shown, compatible)
  let shown := toString (← ppExpr target)
  let row := json% {"site": $(site.getString), "context": $entries, "goal": $shown}
  logInfo m!"CONTEXT {row.compress}"
  throwError "open goal {site.getString}"
