import Held

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observations")
  trials path []
