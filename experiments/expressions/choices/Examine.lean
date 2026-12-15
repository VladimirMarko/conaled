import Requests

open Lean AuthorSource Auxiliary Requests

private def entries (path : String) : IO (List Entry) := do
  let some es := readFile (← IO.FS.readBinFile path)
    | throw (IO.userError s!"unreadable {path}")
  return es

private def choose : String → Option (Name × List Demand)
  | "first" => some (`AuthorText.user_across, Requests.first)
  | "shifted" => some (`AuthorText.user_across, shifted)
  | "moved" => some (`AuthorText.user_across, moved)
  | "copied" => some (`AuthorText.user_across, copied)
  | "endpoints" => some (`AuthorText.user_change, endpoints)
  | _ => none

def main (args : List String) : IO Unit := do
  let [key, path, dir, side] := args | throw (IO.userError "expected selection, approved draft, directory and build")
  let some (n,ds) := choose key | throw (IO.userError "unknown selection")
  let approved ← IO.FS.readBinFile path
  let draft ← entries (dir ++ "/draft.forms")
  let full ← entries (dir ++ "/expanded.forms")
  unless readFile approved = some draft do throw (IO.userError "draft changed, choose again")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  searchPathRef.modify (fun paths => (dir ++ "/" ++ side) :: paths)
  let env ← importModules #[{module := `Project}] {}
  unless checkSelection approved base.find? env.find? draft full n ds do
    if let some x := inspect base.find? env.find? draft full then
      throw (IO.userError s!"expansion mismatch at {x}")
    let mut failed := #[]
    for d in ds, i in [:ds.length] do
      unless satisfiesAt n [d] [] full do failed := failed.push (i+1)
    throw (IO.userError s!"{key} mismatch in demands {failed}")
  IO.println s!"accepted {key} in {side}"
