import Examples.MatroidBlockOrder

/-! # Incompatible peak and candidate minima on a binary code -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid TrellisOrder SyndromeDecoder

open Examples.MatroidBlockOrder

namespace TrellisConflict

def check (xs : List (Fin 17)) : IO ℕ := do
  unless xs.length == 17 && xs.eraseDups.length == 17 do
    throw <| IO.userError "Invalid order"
  let count := tests p columns (fun _ _ ↦ 0) xs
  IO.println s!"{xs} width={evaluate p columns .peak xs} tests={count}"
  return count

end TrellisConflict

open TrellisConflict in
def main (args : List String) : IO Unit := do
  let solve ← match args with
    | [] => pure (optimize p columns)
    | ["blocks"] => pure (optimizeBlocks p q parts columns)
    | _ => throw <| IO.userError "Expected no arguments or blocks"
  let a := solve .peak
  let b := solve .tests
  let cap := if args.isEmpty then Objective.penalized a.value (penalty p columns a.order)
    else widthCap 17 a.value
  let c := solve cap
  IO.println s!"peak={a.value} minimum={b.value} atPeak={c.value}"
  let _ ← check a.order
  let total ← check b.order
  let restricted ← check c.order
  unless a.value == 2 && b.value == 98 && c.value == 102 &&
      total == b.value && restricted == c.value && evaluate p columns .peak b.order == 3 &&
      evaluate p columns .peak c.order == a.value do
    throw <| IO.userError "Unexpected trellis optima"
