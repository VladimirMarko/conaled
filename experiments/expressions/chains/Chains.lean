import Lean
open Lean Meta Elab Tactic

namespace Chains

private structure Report where
  heads : Nat := 0
  locals : Nat := 0
  checks : Nat := 0
  visits : Nat := 0
  trials : Nat := 0
  repeated : Nat := 0
  choices : Array String := #[]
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
  names : Array Name := #[]
  extra : Array (Expr × String) := #[]

private def spend (q : Request) (charge : Report → Report) : MetaM Bool := do
  let r ← q.log.get
  if r.heads + r.locals + r.checks + r.visits + r.trials >= q.budget then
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

private def render (vars : Array Expr) (names : Array Name) : Expr → MetaM (Option String)
  | .mdata _ e => render vars names e
  | e@(.fvar _) => do
    if vars.contains e then return some (← localName e)
    return none
  | .const n [] =>
    pure (if names.contains n then some n.getString! else none)
  | .app f x => do
    let some fn ← render vars names f | return none
    let some arg ← render vars names x | return none
    let front := if f.isApp then (fn.dropEnd 1).toString else "(" ++ fn
    return some (front ++ " " ++ arg ++ ")")
  | _ => pure none

private def offer (q : Request) (pool : IO.Ref (Array (Expr × String))) (e : Expr)
    (source : String) : MetaM Unit := do
  if e.isFVar || e.hasMVar || e.hasLooseBVars || e.hasSorry then return
  let some text ← render q.vars q.names e | return
  if (← pool.get).any (·.1 == e) then
    q.log.modify fun r => {r with repeated := r.repeated + 1}
    return
  pool.modify (·.push (e,text))
  q.log.modify fun r => {r with choices := r.choices.push s!"{source} {text}"}

/-- Do not descend under binders. Scan application prefixes and arguments. -/
private def gather (q : Request) (pool : IO.Ref (Array (Expr × String))) (source : String) :
    Expr → MetaM Unit := fun e => do
  unless ← spend q (fun r => {r with visits := r.visits + 1}) do return
  offer q pool e source
  match e with
  | .app f a => gather q pool source f; gather q pool source a
  | .mdata _ t => gather q pool source t
  | _ => pure ()

private def prepare (q : Request) (target : Expr) (fn : String) : MetaM Request := do
  let pool ← IO.mkRef #[]
  gather q pool "target" target
  let mut found := false
  for x in q.vars do
    let name ← localName x
    let type ← instantiateMVars (← inferType x)
    gather q pool name type
    if name == fn then
      found := true
      let .forallE _ domain _ _ := type | throwError "expected a local function"
      for arg in q.vars do
        unless ← spend q (fun r => {r with trials := r.trials + 1}) do break
        withoutModifyingState do
          unless ← isDefEq (← inferType arg) domain do return
          let proof := mkApp x arg
          check proof
          let t ← instantiateMVars (← inferType proof)
          unless ← isProp t do throwError "expected a proof result"
          let src := s!"{name} {← localName arg}"
          offer q pool proof src
          gather q pool src t
  if !fn.isEmpty && !found then throwError "missing local function"
  return {q with extra := ← pool.get}

/-- Check a fully applied term before sending it to its parent continuation.
Accept inferred parameters only when named or in the selected pool. -/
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
      if let some (_,text) := q.extra.find? (·.1 == v) then
        fill q expand target app path rest (start ++ " " ++ text) (pos+1) nested emit
        return
      stop q s!"{here} {start} outside inferred grammar"
      return
    let t ← instantiateMVars (← inferType v)
    if t.hasMVar then
      stop q s!"{here} {start} unresolved domain"
      return
    let mut matched := false
    for arg in q.vars ++ q.extra.map Prod.fst do
      unless ← spend q (fun r => {r with locals := r.locals + 1}) do return
      let ok ← withoutModifyingState do
        unless ← isDefEq (← inferType arg) t do return false
        let name ← if arg.isFVar then localName arg else do
          let some (_,s) := q.extra.find? (·.1 == arg) | throwError "missing choice"
          pure s
        v.mvarId!.assign arg
        fill q expand target app path rest (start ++ " " ++ name) (pos+1) nested emit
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

private def run (cap : Nat) (roots children : Array Name)
    (pool : Option (String × Array Name)) : TacticM Unit :=
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if target.hasMVar || target.hasSorry then throwError "unknown target"
    let mut vars := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do vars := vars.push decl.toExpr
    let log ← IO.mkRef ({} : Report)
    let q : Request := {log, budget := cap, vars, roots, children}
    let q ← match pool with
      | some (f,ns) => prepare {q with names := ns} target f
      | none => pure q
    for key in (q.roots ++ q.children).toList.eraseDups do
      let env ← getEnv
      let some idx := env.getModuleIdxFor? key | throwError "missing module"
      logInfo m!"HEAD {key} {env.header.moduleNames[idx.toNat]!}"
    explore q q.roots (some (explore q q.children none)) target "root" fun _ text =>
      log.modify fun r => {r with terms := r.terms.push text}
    logInfo m!"CHAINS {(toJson (← log.get)).compress}"
    throwError "open"

elab "chain_now " cap:num "[" roots:ident,* "]" "[" children:ident,* "]" : tactic =>
  run cap.getNat (roots.getElems.map (·.getId)) (children.getElems.map (·.getId)) none

elab "pool_now " cap:num "[" roots:ident,* "]" "[" children:ident,* "]"
    fn:str "[" names:ident,* "]" : tactic =>
  run cap.getNat (roots.getElems.map (·.getId)) (children.getElems.map (·.getId))
    (some (fn.getString, names.getElems.map (·.getId)))

end Chains
