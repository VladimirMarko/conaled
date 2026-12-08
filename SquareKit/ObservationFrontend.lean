import Lean
import SquareKit.ExecutableRealization

/-!
# Checked observation declarations

`observation f : T := e` retains the mathematical expression as `f.source`,
normalizes the requested observation, compiles `f`, and checks
`f.correct : f = f.source` in the kernel. The supported setting is pure total
Lean mathematics, not strict effectful or partial operational equivalence.

Library providers can register proved observation equations with
`[observation_rule]`. Such evidence is used before unfolding a producer.
Opaque producers are never unfolded during normalization.
-/

namespace SquareKit.ObservationFrontend
open Lean Meta Elab Command

initialize observationRules : SimpExtension ←
  registerSimpAttr `observation_rule "checked executable observation equation"

initialize registerTraceClass `ObservationFrontend

/-- Detect syntactically present noncomputable dependencies. This is a sufficient
normalization trigger, not a decision procedure for mathematical computability. -/
private def hasNoncomputable (env : Environment) (e : Expr) : Bool :=
  (e.find? fun e => match e with
    | .const n _ => Lean.isNoncomputable env n
    | _ => false).isSome

private def normalizeStep : Simp.Simproc := fun e => do
  trace[ObservationFrontend] "{e}"
  if ← isType e then return .done { expr := e }
  -- Interface equations take precedence over inspecting transparent bodies.
  match ← Simp.rewritePost false e with
  | .continue none => pure ()
  | result => return result
  if hasNoncomputable (← getEnv) e then
    -- Recursion is a primitive boundary, not an invitation to unfold forever.
    if let .const n _ := e.getAppFn then
      if ← isRecursiveDefinition n then return .continue
      if let some e' ← withTransparency .default <| unfoldDefinition? e then
        return .visit { expr := e' }
    else if e.getAppFn.isProj then
      if let some e' ← withTransparency .default <| reduceProj? e.getAppFn then
        return .visit { expr := mkAppN e' e.getAppArgs }
  return .continue

private def lower (source : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext
    (config := { maxSteps := 100000, zeta := true, index := false })
    (simpTheorems := #[← observationRules.getTheorems])
  let (result, _) ← Simp.main source ctx
    (methods := { Simp.mkDefaultMethodsCore #[] with pre := normalizeStep })
  return result

private def checkResultType (type : Expr) : MetaM Unit := do
  forallTelescopeReducing type fun _ result => do
    let result ← whnf result
    if result.isAppOf ``EStateM then
      throwError "observation: unsupported effectful result; this setting preserves pure total values, not IO traces, exceptions or divergence"

/-- Reject declared partial recursion even when a projection would discard it.
This is a boundary check on Lean declarations, not a proof of external runtime
termination or a verifier for foreign implementations. Available opaque bodies
are inspected for dependencies only; they remain opaque to normalization. -/
private def checkTotalDefinitions (source : Expr) : CoreM Unit := do
  let env := (← getEnv).setExporting false
  let mut todo := source.getUsedConstants.toList
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if #[``IO, ``EIO, ``BaseIO, ``EStateM].contains n then
      throwError "observation: unsupported effectful dependency {n}; pure-total normalization does not preserve IO traces or exceptions"
    let some info := env.find? n |
      throwError "observation: unavailable dependency metadata for {n}; cannot establish the pure-total setting"
    if let .opaqueInfo info := info then
      if let some unsafeInfo := env.find? (Compiler.mkUnsafeRecName n) then
        if unsafeInfo.isPartial then
          throwError "observation: unsupported partial definition {n}; pure-total normalization does not preserve strict divergence"
      todo := info.type.getUsedConstants.toList ++ info.value.getUsedConstants.toList ++ todo
    else if let .defnInfo info := info then
      todo := info.type.getUsedConstants.toList ++ info.value.getUsedConstants.toList ++ todo
    else if let some kind := getOriginalConstKind? env n then
      if kind == .defn || kind == .opaque then
        throwError "observation: unavailable dependency body for {n}; expose dependency evidence before admitting this declaration to the pure-total setting"

/-- A declaration boundary chooses execution; its body uses ordinary Lean syntax.
Function arguments are written as lambdas in the body. -/
syntax (name := observationDecl) "observation " ident " : " term " := " term : command

@[command_elab observationDecl] def elabObservation : CommandElab := fun stx => do
  let `(observation $id:ident : $type := $body) := stx | throwUnsupportedSyntax
  let sourceId := mkIdent (id.getId ++ `source)
  elabCommand (← `(noncomputable def $sourceId : $type := $body))
  let name := (← getCurrNamespace) ++ id.getId
  let sourceName := name ++ `source
  liftTermElabM do
    let info ← getConstInfo sourceName
    let levels := info.levelParams.map Level.param
    let source := mkConst sourceName levels
    checkResultType info.type
    checkTotalDefinitions source
    let result ← lower source
    let proof ← result.getProof
    let declaration := Declaration.defnDecl {
      name, levelParams := info.levelParams, type := info.type
      value := result.expr, hints := .abbrev, safety := .safe
    }
    try
      withOptions (Elab.async.set · false) <| addAndCompile declaration
      enableRealizationsForConst name
    catch ex =>
      throwError "observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.\n{ex.toMessageData}"
    addDecl <| .thmDecl {
      name := name ++ `correct, levelParams := info.levelParams
      type := ← mkEq (mkConst name levels) source
      value := ← mkEqSymm proof
    }

end SquareKit.ObservationFrontend
