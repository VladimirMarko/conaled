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
  let input :: dir :: opts := args | throw (IO.userError "expected source and project directory")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun path => dir :: path)
  let live ← importModules #[{module := `Project}] {}
  let bytes ← IO.FS.readBinFile input
  let writeChoice := fun (name type term : String) => do
    IO.println s!"selected {term}"
    IO.FS.writeFile (System.FilePath.mk dir / "Selected.lean")
      s!"import ReadPlan\ndef {name} : {type} := {term}\n"
  match opts with
  | [] =>
    match ScopedFamily.check base.find? live.find? bytes with
    | .error why => throw (IO.userError s!"rejected {why}")
    | .ok p =>
      writeChoice "selected" "ScopedFamily.Plan" s!"⟨{treeText p.program}, {recipeText p.action}⟩"
  | ["--law"] =>
    match checkWith selectProgram base.find? live.find? bytes with
    | .error why => throw (IO.userError s!"rejected {why}")
    | .ok t => writeChoice "chosen" "ScopedFamily.Tree 0" (treeText t)
  | _ => throw (IO.userError "expected optional --law")
