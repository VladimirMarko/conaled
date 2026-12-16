import Left
import Right
import Twice
import Noticed

def main (args : List String) : IO Unit := do
  let tag :: values := args | throw (IO.userError "missing selection")
  let w := values.map (· == "1")
  let f ← match tag with
    | "Left" => pure Left.caller
    | "Right" => pure Right.caller
    | "Twice" => pure Twice.caller
    | "Noticed" => pure Noticed.caller
    | _ => throw (IO.userError "unknown selection")
  IO.println (repr (f w))
