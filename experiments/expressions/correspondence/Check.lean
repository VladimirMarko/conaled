import Reader
open Lean AuthorSource

/-- Load the reference library before adding the candidate directory. -/
def main (args : List String) : IO Unit := do
  let [input, dir] := args | throw (IO.userError "expected source and project directory")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  let bytes ← IO.FS.readBinFile input
  match check (fun n => base.find? n) (fun n => live.find? n) bytes with
  | .error why => throw (IO.userError s!"rejected {why}")
  | .ok choice =>
    IO.println s!"accepted {choice.count} declarations, {choice.variant.label}"
    IO.FS.writeFile (System.FilePath.mk dir / "Choice.lean")
      s!"import Reader\ndef selected : AuthorSource.Variant := .{choice.variant.label}\n"
