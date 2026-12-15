import Costs

open Delivered
def main : IO Unit := do
  for ns in [[], [0], [4,4], [4,1,0,6], [64,1], List.replicate 16 64, List.range 65] do
    let retained := retainedRun ns
    let fresh := freshRun ns
    let direct := directRun ns
    unless direct.1.1 == retained.1.1 && direct.1.1 == fresh.1.1 do
      throw (IO.userError "observation mismatch")
    IO.println s!"{reprStr (ns.length, ns.sum, retained.1.2.length)} {reprStr direct.2} {reprStr fresh.2} {reprStr retained.2}"
