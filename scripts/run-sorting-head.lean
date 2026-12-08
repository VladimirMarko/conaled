import Examples.SortingHead

open Examples.SortingHead

private def display : Option (Record String) → String
  | none => "none"
  | some a => s!"{a.key}:{a.payload}"

def main (args : List String) : IO Unit := do
  let k := (args.headD "5").toInt!
  let xs : List (Record String) :=
    [⟨-3, "low"⟩, ⟨k, "first"⟩, ⟨k, "second"⟩, ⟨k - 1, "below"⟩, ⟨k, "first"⟩]
  IO.println s!"empty={display (winner [])}"
  IO.println s!"singleton={display (winner [⟨k, "only"⟩])}"
  IO.println s!"duplicates={display (winner xs)}"
  IO.println s!"equal-keys={display (winner [⟨k, "first"⟩, ⟨k, "second"⟩])}"
  let raw := representedWinner represented
  IO.println s!"represented={display (raw.map decode)};tag={(raw.map Prod.fst).getD 0}"
