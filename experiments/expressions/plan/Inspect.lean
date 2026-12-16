import Approved
import UseTable

namespace Fence
open Lean Elab Command NamedRows AuthorSource SquareKit.Internal.GraphArtifactEquality

def checkRecord (prefixName n : Name) : CommandElabM Unit := do
  let val ← ofExcept (recordExpr (← getConstInfo n))
  let some saved := (← getConstInfo (prefixName ++ n)).value? true | throwError "missing capture {n}"
  unless exprEq saved val do throwError "record changed {n}"

def checkKeys (key : Name) (names : List Name) : CommandElabM Unit := do
  let some saved := (← getConstInfo key).value? true | throwError "missing list {key}"
  unless exprEq saved (toExpr names) do throwError "changed list {key}"

def inspect : CommandElabM Unit := do
  let env ← getEnv
  let start ← IO.monoNanosNow
  let (ns,es) ← ofExcept (scan env)
  let mid ← IO.monoNanosNow
  for n in ns do checkRecord `Approved n
  checkKeys `pinned ns
  checkKeys `stops es
  IO.println s!"checked {ns.length}, frontier {es.length}, scan {mid-start}, compare {(← IO.monoNanosNow)-mid} ns"

end Fence
