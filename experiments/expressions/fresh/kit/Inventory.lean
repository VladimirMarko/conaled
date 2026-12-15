import Lean

open Lean

/-- Inspect imports separately from the logical dependency graph of one root. -/
def main (args : List String) : IO UInt32 := do
  let mod :: entry :: additions := args | throw (IO.userError "expected module, declaration and optional additional modules")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Starter}] {}
  let env ← importModules #[{module := mod.toName}] {}
  let allowed := base.header.moduleNames ++ (additions.map String.toName).toArray
  let mut ok := true
  for m in env.header.moduleNames do
    IO.println s!"import {m}"
    unless m == mod.toName || allowed.contains m do
      IO.eprintln s!"outside starter: {m}"
      ok := false
  let mut pending := [entry.toName]
  let mut seen : NameSet := {}
  repeat
    let n :: ns := pending | break
    pending := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"unknown declaration {n}")
    let some i := env.getModuleIdxFor? n | throw (IO.userError s!"missing module for {n}")
    IO.println s!"uses {env.header.moduleNames[i.toNat]!} {n}"
    pending := ci.getUsedConstantsAsSet.toList ++ pending
  return if ok then 0 else 1
