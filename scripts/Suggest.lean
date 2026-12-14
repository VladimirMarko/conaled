import Examples.ProofProposals

open SquareKit.FiniteTheory

def main (args : List String) : IO UInt32 := do
  let [maps,script,n] := args | IO.eprintln "expected MAPS SCRIPT STEPS"; return 1
  let some fuel := n.toNat? | IO.eprintln "expected natural step bound"; return 1
  match Proposals.suggest fuel (rows (← IO.FS.readFile maps)) (rows (← IO.FS.readFile script)) with
  | .error msg => IO.eprintln msg; return 1
  | .ok (out,report) =>
    for msg in report do IO.eprintln msg
    for row in out do IO.println (String.intercalate " " row)
    return 0
