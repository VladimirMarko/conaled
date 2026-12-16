import Capture
import SquareKit.Internal.GraphEmission

open Lean AuthorSource

namespace Fence

def modules := [`Project,`Link,`Selected,`Recovered,`LawClient,`Installation]

def roots := [`SuppliedLaw.execution,`SuppliedLaw.recovered,`SuppliedLaw.installed,
  `SuppliedLaw.plan,`chosen,`SelectedRows.user_example,`AuthorText.user_run]

/-- Stop at declarations imported from outside the six installation modules
and at type formers. Record the exact frontier for subsequent comparison. -/
def scan (env : Environment) : Except String (List Name × List Name) := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut ends := []
  let mut nodes := []
  for _ in [:30000] do
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw s!"missing {n}"
    let some i := env.getModuleIdxFor? n | throw s!"no module {n}"
    unless modules.contains env.header.moduleNames[i.toNat]! do
      ends := n :: ends
      continue
    match c with
    | .defnInfo _ | .thmInfo _ =>
      nodes := n :: nodes
      todo := SquareKit.Internal.GraphEmission.dependencies c ++ c.all ++ todo
    | _ => ends := n :: ends
  unless todo.isEmpty do throw "closure too large"
  return (nodes,ends)

end Fence
