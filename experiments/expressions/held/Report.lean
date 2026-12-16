import Schedule

/-! Compare the actual pair and scalar cursors with an external oracle. -/
open CounterZip Pulls

def row (q k : Nat) : List Nat :=
  let a := run (program 2 q) start k
  let b := run (schedule 2 q) (project start) k
  let s := a.2
  let t := b.2
  let encode (xs : List State) := xs.flatMap fun (x,y) => [x,y]
  [q,k,s.left.1,s.left.2,s.right.1,s.right.2,(s.held.map Nat.succ).getD 0,
   t.left,t.right,(t.held.map Nat.succ).getD 0,a.1.length,b.1.length] ++ encode a.1 ++ encode b.1

def main : IO Unit := do
  for q in [3,4] do
    for k in List.range 130 do
      IO.println (String.intercalate " " ((row q k).map toString))
