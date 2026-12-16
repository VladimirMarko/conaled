import Lean

open Lean

/-- Separate declaration owners and immediate edges from source-level import routes. -/
def main (args : List String) : IO Unit := do
  let mod :: roots := args | throw (IO.userError "expected module and declarations")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  for root in roots do
    let n := root.toName
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    let some i := env.getModuleIdxFor? n | throw (IO.userError s!"no module for {n}")
    IO.println s!"owner {n} {env.header.moduleNames[i.toNat]!}"
    for dep in ci.type.getUsedConstants do
      IO.println s!"type {n} {dep}"
    if let some v := ci.value? (allowOpaque := true) then
      for dep in v.getUsedConstants do
        IO.println s!"body {n} {dep}"
