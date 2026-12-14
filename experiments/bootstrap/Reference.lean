import Lean
import Lean.Util.CollectAxioms

-- The conventional driver prepends imports for the retained source list.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := (← IO.FS.lines "modules.txt").map String.toName
  for m in modules do
    unless env.header.moduleNames.contains m do throwError "missing module {m}"
  let mut roots := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[idx.toNat]! do continue
    if info.isUnsafe then throwError "unsafe declaration {name}"
    for dep in ← Lean.collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "forbidden axiom {dep} at {name}"
    roots := roots + 1
  if roots == 0 then throwError "empty reference scan"
  IO.println s!"Reference scan passed for {roots} declarations in {modules.size} modules"
