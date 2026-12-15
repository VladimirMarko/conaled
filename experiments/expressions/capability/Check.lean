import Reader

open Lean AuthorSource

def main (args : List String) : IO Unit := do
  let [dir, source] := args | throw (IO.userError "expected project directory and source")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  let some es := readFile (← IO.FS.readBinFile source) | throw (IO.userError "parse")
  if let some name := firstError base.find? live.find? [] es then
    throw (IO.userError s!"rejected declaration {name}")
  IO.println s!"matched {es.length} entries"
