import Choice
open Lean AuthorSource

private def readEntries (path : String) : IO (List Entry) := do
  let some es := readFile (← IO.FS.readBinFile path) | throw (IO.userError "unreadable input")
  return es

private def checkBuild (base : Environment) (draft full : List Entry)
    (name : Name) (dir : System.FilePath) : IO Unit := do
  let file := dir / s!"{name}.olean"
  unless ← file.pathExists do throw (IO.userError s!"missing {file}")
  let saved ← searchPathRef.get
  try
    searchPathRef.set (dir :: saved)
    unless (← findOLean name) == file do throw (IO.userError s!"unexpected module path {name}")
    let live ← importModules #[{module := name}] {}
    for e in full do
      if let .declare .. := e then
        let some idx := live.getModuleIdxFor? e.key.2 | throw (IO.userError s!"missing {e.key.1}")
        unless live.header.moduleNames[idx.toNat]? == some name do
          throw (IO.userError s!"unexpected owner of {e.key.1}")
    if let some x := inspect base.find? live.find? draft full then
      throw (IO.userError s!"{name} expansion mismatch at {x}")
  finally
    searchPathRef.set saved

def main (args : List String) : IO Unit := do
  let [draft, full, proposal, ordinary] := args | throw (IO.userError "expected two files and two roots")
  let ss ← readEntries draft
  let es ← readEntries full
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  checkBuild base ss es `Project proposal
  checkBuild base ss es `Expanded ordinary
