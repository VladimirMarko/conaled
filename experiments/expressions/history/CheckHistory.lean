import After

open Lean AuthorSource AuthorSource.History

private def load (dir side : String) : IO Revision := do
  let bytes ← IO.FS.readBinFile (dir ++ "/draft.forms")
  let some full := readFile (← IO.FS.readBinFile (dir ++ "/expanded.forms"))
    | throw (IO.userError "invalid expansion")
  let old ← searchPathRef.get
  try
    searchPathRef.set ((dir ++ "/" ++ side) :: old)
    let env ← importModules #[{module := `Project}] {}
    return ⟨bytes,full,env.find?⟩
  finally
    searchPathRef.set old

private def route (p : History.Route) :=
  String.ofList (p.map fun | .fn => 'f' | .arg => 'a' | .body => 'b')

def main (args : List String) : IO Unit := do
  let [src,dst,side,key,mode] := args | throw (IO.userError "expected old new installation edit group")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  let v ← load src side
  let w ← load dst side
  let some p := (readFile v.bytes).bind (start (if mode = "pair" ∨ mode = "revised" then 7 else 12)) | throw (IO.userError "old telescope")
  let some edit := (if mode = "revised" then Predicate.after key p else
    ((if mode = "pair" then Predicate.commands else Across.commands) key p).map
      (fun es => ({script := es} : RevisionEdit))) | throw (IO.userError "unsupported edit")
  let g ← match mode with
    | "pair" | "revised" => pure Predicate.claims
    | "first" => pure Across.claims
    | "fill" => pure Across.fill
    | _ => throw (IO.userError "unsupported group")
  unless accepts base.find? p v g do throw (IO.userError "invalid initial selection")
  let some q := edit.run g p | throw (IO.userError "selection lost or copy unresolved")
  unless readFile w.bytes = some q.entries do throw (IO.userError "destination differs from replay")
  if let some x := inspect base.find? w.env q.entries w.full then
    throw (IO.userError s!"expansion or installation mismatch at {x}")
  unless edit.verify base.find? p v w g do
    for d in g do
      unless accepts base.find? q w [d] do
        throw (IO.userError s!"{q.name} selection mismatch at {route (q.prefix ++ d.1)}")
    throw (IO.userError "invalid request")
  IO.println s!"accepted {q.name} {key} {route p.prefix} -> {route q.prefix} {q.names}"
