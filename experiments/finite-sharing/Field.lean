import Applications.Matroid.ColumnReduction

/-! Interpreter reproduction using actual field operations and linear maps. -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid.ColumnReduction

@[noinline] def checkBasis (r : Nat) (stored : Bool)
    (columns : Vector (Vector (ZMod 2) r) r) (labels : List (Fin r)) : Bool :=
  let v := fun i => (columns.get i).get
  let basis := if stored then orderedBasis v labels else (linearTrace v labels).map Prod.fst
  basis == labels

def main : IO Unit := do
  for r in [4,6,8,10] do
    let columns : Vector (Vector (ZMod 2) r) r :=
      Vector.ofFn fun i => Vector.ofFn fun j => if i = j then 1 else 0
    let labels := List.finRange r
    for trial in [:4] do
      for stored in [trial % 2 == 0, trial % 2 != 0] do
        let start ← IO.monoNanosNow
        let ok := checkBasis r stored columns labels
        let stop ← IO.monoNanosNow
        unless ok do throw (IO.userError "unexpected basis")
        IO.println s!"field,{r},{stored},{trial},{stop-start}"
        (← IO.getStdout).flush
