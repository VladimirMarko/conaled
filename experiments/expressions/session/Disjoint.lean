import Lean

open Lean

/-- Run before prepending the temporary installation to the search path. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let path ← searchPathRef.get
  for s in args do
    if let some file ← path.findWithExt "olean" s.toName then
      throw (IO.userError s!"would shadow {s} at {file}")
