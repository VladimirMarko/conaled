import Applications.Matroid.TrellisChoice

/-! # Incompatible peak and candidate minima on a binary code -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid TrellisOrder SyndromeDecoder

namespace TrellisConflict

def columns (i : Fin 17) (j : Fin 3) : Bit :=
  let x : ℕ := (#[1,1,1,1,1,2,2,2,2,2,4,4,7,7,3,3,5] : Array ℕ)[i.val]'i.isLt
  if x.testBit j.val then 1 else 0

def check (xs : List (Fin 17)) : IO ℕ := do
  unless xs.length == 17 && xs.eraseDups.length == 17 do
    throw <| IO.userError "Invalid order"
  let p := Equiv.refl (Fin 17)
  let count := tests p columns (fun _ _ ↦ 0) xs
  IO.println s!"{xs} width={evaluate p columns .peak xs} tests={count}"
  return count

end TrellisConflict

open TrellisConflict in
def main : IO Unit := do
  let p := Equiv.refl (Fin 17)
  let a := optimize p columns .peak
  let b := optimize p columns .tests
  let c := optimize p columns (.penalized a.value (penalty p columns a.order))
  IO.println s!"peak={a.value} minimum={b.value} atPeak={c.value}"
  let _ ← check a.order
  let total ← check b.order
  let restricted ← check c.order
  unless a.value == 2 && b.value == 98 && c.value == 102 &&
      total == b.value && restricted == c.value && evaluate p columns .peak b.order == 3 &&
      evaluate p columns .peak c.order == a.value do
    throw <| IO.userError "Unexpected trellis optima"
