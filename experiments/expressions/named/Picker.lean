import UseTable

open NamedRows Lean AuthorSource

def requireOk : Except String α → IO α
  | .error why => throw (IO.userError why)
  | .ok x => pure x

def pickWith (emit : List Row → String) (inspect : Environment → List Row → Except String Unit)
    (args : List String) : IO Unit := do
  let [input,mode] := args | throw (IO.userError "expected source and mode")
  let bytes ← IO.FS.readBinFile input
  let s ← IO.monoNanosNow
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Examples.ExpressionLibrary}] {}
  let m := if mode == "write" then `Project else `Selected
  let live ← importModules #[{module := m}] {}
  let t ← IO.monoNanosNow
  let some es := readFile bytes | throw (IO.userError "source")
  let a ← IO.monoNanosNow
  if let some x := firstError base.find? live.find? [] es then throw (IO.userError s!"declaration {x}")
  let b ← IO.monoNanosNow
  let rs ← requireOk (NamedRows.select es)
  let c ← IO.monoNanosNow
  if mode == "write" then
    IO.FS.writeFile "Selected.lean" (emit rs)
  else if mode == "check" then
    requireOk (inspect live rs)
  else throw (IO.userError "expected write or check")
  let d ← IO.monoNanosNow
  let uses := rs.flatMap fun r => edges r.name r.expr ""
  IO.println s!"rows {rs.length} uses {uses.length}"
  IO.println s!"import {t-s} parse {a-t} compare {b-a} select {c-b} {mode} {d-c}"
  for e in uses do IO.println s!"{e.owner}{e.path} {e.depth} {e.target}"
