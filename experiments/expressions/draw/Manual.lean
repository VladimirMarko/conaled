import Endpoint
import Ordinary

open SingleDraw

def main (args : List String) : IO Unit := do
  let name :: input := args | throw (IO.userError "expected a program name")
  let some t := (match name with
    | "shared" => some Ordinary.copy
    | "twice" => some Ordinary.twice
    | "skip" => some Ordinary.skip
    | "nested" => some Ordinary.nested
    | _ => none) | throw (IO.userError "unknown program")
  let r ← IO.ofExcept (readWords input)
  IO.println (display (invoke (assemble Ordinary.sig Ordinary.code t) r))
