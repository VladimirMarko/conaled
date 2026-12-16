import Lean

open Lean Elab Tactic Meta

namespace FindApps

private structure Report where
  checks : Nat := 0
  cut : Bool := false
  applications : Array String := #[]
  misses : Array String := #[]
  deriving ToJson

private def showArg (x : Expr) : MetaM String := do
  let x ← instantiateMVars x
  if let .fvar f := x then return (← f.getUserName).toString
  return toString (← ppExpr x)

/-- Recheck the application. Inferring its result alone does not
require that a supplied proof has the right domain. -/
private def finish (app target : Expr) (r : Report) : MetaM Report := do
  let e ← instantiateMVars app
  if e.hasMVar || e.hasSorry then return {r with misses := r.misses.push "unresolved argument"}
  check e
  unless ← isDefEq (← inferType e) target do throwError "bad result"
  let mut terms := #[]
  for x in e.getAppArgs do
    if !x.isFVar then
      return {r with misses := r.misses.push s!"outside local grammar {← showArg x}"}
    terms := terms.push (← showArg x)
  return {r with applications := r.applications.push (String.intercalate " " terms.toList)}

private def options (app target : Expr) (locals : Array Expr)
    (args : List Expr) (seen : List String) (r : Report) : MetaM Report := do
  match args with
  | [] => finish app target r
  | x :: rest =>
    let v ← instantiateMVars x
    if !v.hasMVar then
      let text ← showArg v
      let arg := if v.isFVar then text else "(" ++ text ++ ")"
      return ← options app target locals rest (arg :: seen) r
    let t ← instantiateMVars (← inferType x)
    let mut report := r
    let mut found := false
    for arg in locals do
      if report.checks >= 128 then return {report with cut := true}
      report := {report with checks := report.checks + 1}
      let next ← withoutModifyingState do
        unless v.isMVar && (← isDefEq (← inferType arg) t) do return none
        v.mvarId!.assign arg
        return some (← options app target locals rest ((← showArg arg) :: seen) report)
      if let some hit := next then
        found := true
        report := hit
        if hit.cut then return hit
    if found then return report
    let why := s!"{String.intercalate " " seen.reverse} needs {← showArg t}"
    return {report with misses := report.misses.push why}

elab "lookup_now " names:ident+ : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar || target.hasSorry then throwError "unknown target"
  let mut locals := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do locals := locals.push decl.toExpr
  for name in names do
    let key := name.getId
    let info ← getConstInfo key
    let env ← getEnv
    let some index := env.getModuleIdxFor? key | throwError "missing module"
    let owner := env.header.moduleNames[index.toNat]!
    let hits ← withoutModifyingState do
      if !info.levelParams.isEmpty then return { misses := #["universe parameters"] : Report }
      let (args, _, concl) ← forallMetaTelescope info.type
      unless ← isDefEq concl target do return { misses := #["conclusion mismatch"] }
      options (mkAppN (mkConst key) args) target locals args.toList [] {}
    let row := json% {"head": $(toString key), "module": $(toString owner), "hits": $(toJson hits)}
    logInfo m!"LOOKUP {row.compress}"
  throwError "open"

end FindApps
