import Lean

open Lean

def main (args : List String) : IO Unit := do
  let path :: modName :: roots := args | throw (IO.userError "expected a selection file")
  let names := (← IO.FS.readFile path).splitOn "\n" |>.map String.trimAscii |>.filter (!·.isEmpty)
  let entry :: expected := names.map (fun s => s.toString.toName) |
    throw (IO.userError "missing entry")
  unless roots.contains entry.toString do throw (IO.userError "no such root entry")
  unless expected.length = 5 do throw (IO.userError "expected five declarations")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := modName.toName}] {}
  let some (.defnInfo d) := env.find? entry | throw (IO.userError s!"missing {entry}")
  let body := d.value
  unless body.getAppFn == mkConst `AuthorProject.Entry.mk && body.getAppNumArgs == 7 &&
      body.getAppArgs.toList.drop 2 == expected.map (fun n => mkConst n) do
    throw (IO.userError s!"entry mismatch {entry}")
  IO.println s!"checked {entry} {expected}"
