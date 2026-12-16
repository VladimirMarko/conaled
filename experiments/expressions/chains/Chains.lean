import Lean
open Lean Meta Elab Tactic

namespace Chains

private structure Report where
  heads : Nat := 0
  locals : Nat := 0
  checks : Nat := 0
  cut : Bool := false
  terms : Array String := #[]
  stops : Array String := #[]
  deriving ToJson

private structure Request where
  log : IO.Ref Report
  budget : Nat
  vars : Array Expr
  roots : Array Name
  children : Array Name

private def spend (q : Request) (charge : Report → Report) : MetaM Bool := do
  let r ← q.log.get
  if r.heads + r.locals + r.checks >= q.budget then
    q.log.set {r with cut := true}
    return false
  q.log.set (charge r)
  return true

private def stop (q : Request) (s : String) : MetaM Unit :=
  q.log.modify fun r => {r with stops := r.stops.push s}

private abbrev Yield := Expr → String → MetaM Unit
private abbrev Expand := Expr → String → Yield → MetaM Unit

private def localName (e : Expr) : MetaM String := do
  let n := (← e.fvarId!.getUserName).toString
  unless n.startsWith "user_" do throwError "unsupported local"
  return (n.drop 5).toString

/-- Check a fully applied term before sending it to its parent continuation.
An inferred parameter must itself be a named local. -/
private def fill (q : Request) (expand : Option Expand) (target app : Expr)
    (path : String) (args : List Expr) (start : String) (pos nested : Nat)
    (emit : Yield) : MetaM Unit := do
  match args with
  | [] =>
    unless ← spend q (fun r => {r with checks := r.checks + 1}) do return
    let e ← instantiateMVars app
    if e.hasMVar || e.hasSorry then throwError "unresolved application"
    check e
    unless ← isDefEq (← inferType e) target do throwError "bad result"
    emit e (start ++ ")")
  | x :: rest =>
    let here := s!"{path}.{pos}"
    let v ← instantiateMVars x
    if v.isFVar then
      fill q expand target app path rest (start ++ " " ++ (← localName v)) (pos+1) nested emit
      return
    unless v.isMVar do
      stop q s!"{here} {start} outside inferred grammar"
      return
    let t ← instantiateMVars (← inferType v)
    if t.hasMVar then
      stop q s!"{here} {start} unresolved domain"
      return
    let mut matched := false
    for arg in q.vars do
      unless ← spend q (fun r => {r with locals := r.locals + 1}) do return
      let ok ← withoutModifyingState do
        unless ← isDefEq (← inferType arg) t do return false
        v.mvarId!.assign arg
        fill q expand target app path rest (start ++ " " ++ (← localName arg)) (pos+1) nested emit
        return true
      matched := matched || ok
    if !matched then stop q s!"{here} {start} needs {← ppExpr t}"
    if let some deeper := expand then
      if nested < 2 && (← isProp t) then
        deeper t here fun value text => do
          v.mvarId!.assign value
          fill q expand target app path rest (start ++ " " ++ text) (pos+1) (nested+1) emit

private def explore (q : Request) (heads : Array Name) (next : Option Expand) : Expand :=
  fun target path emit => do
    for head in heads do
      unless ← spend q (fun r => {r with heads := r.heads + 1}) do return
      withoutModifyingState do
        let info ← getConstInfo head
        unless info.levelParams.isEmpty do throwError "universe parameters"
        let (args, _, concl) ← forallMetaTelescope info.type
        unless ← isDefEq concl target do return
        fill q next target (mkAppN (mkConst head) args) path args.toList
          ("(" ++ head.getString!) 1 0 emit

elab "chain_now " cap:num "[" roots:ident,* "]" "[" children:ident,* "]" : tactic =>
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if target.hasMVar || target.hasSorry then throwError "unknown target"
    let mut vars := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do vars := vars.push decl.toExpr
    let log ← IO.mkRef ({} : Report)
    let q := Request.mk log cap.getNat vars (roots.getElems.map (·.getId))
      (children.getElems.map (·.getId))
    for key in (q.roots ++ q.children).toList.eraseDups do
      let env ← getEnv
      let some idx := env.getModuleIdxFor? key | throwError "missing module"
      logInfo m!"HEAD {key} {env.header.moduleNames[idx.toNat]!}"
    explore q q.roots (some (explore q q.children none)) target "root" fun _ text =>
      log.modify fun r => {r with terms := r.terms.push text}
    logInfo m!"CHAINS {(toJson (← log.get)).compress}"
    throwError "open"

end Chains
