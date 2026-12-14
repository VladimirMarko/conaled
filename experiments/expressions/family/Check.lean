import ReadPlan

open Lean ScopedFamily

private def treeText : {n : Nat} → Tree n → String
  | _, .input i => s!"(.input {i})"
  | _, .here => ".here"
  | _, .outer t => s!"(.outer {treeText t})"
  | _, .cat l r => s!"(.cat {treeText l} {treeText r})"
  | _, .bind t b => s!"(.bind {treeText t} {treeText b})"

private def recipeText : Recipe → String
  | .seed => ".seed"
  | .body r => s!"(.body {recipeText r})"
  | .pair l r => s!"(.pair {recipeText l} {recipeText r})"

def main (args : List String) : IO Unit := do
  let [input, dir] := args | throw (IO.userError "expected source and project directory")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  let bytes ← IO.FS.readBinFile input
  match ScopedFamily.check (fun n => base.find? n) (fun n => live.find? n) bytes with
  | .error why => throw (IO.userError s!"rejected {why}")
  | .ok p =>
    let term := s!"⟨{treeText p.program}, {recipeText p.action}⟩"
    IO.println s!"selected {term}"
    IO.FS.writeFile (System.FilePath.mk dir / "Selected.lean")
      s!"import ReadPlan\ndef selected : ScopedFamily.Plan := {term}\n"
