import Held
import Result

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observations")
  trials path [Peel.cutEntry, Alternative.cutEntry, Projects.P_Peel.entry_slice, Projects.P_Alt.entry_cut]
