import Examples.NamedCursor

open Examples.NamedCursor

def main (args : List String) : IO UInt32 := do
  match both args with
  | .error msg => IO.eprintln msg; return 1
  | .ok (front, back) =>
    IO.println "import Examples.NamedCursor"
    IO.println "open Examples.NamedCursor"
    IO.println s!"theorem checkedCursor : both {reprStr args} ="
    IO.println s!"    .ok ({reprStr front}, {reprStr back}) := by"
    IO.println "  rw [replay]"
    IO.println "  rfl"
    return 0
