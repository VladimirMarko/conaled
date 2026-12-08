import Examples.SortingHead

open Examples.SortingHead

private def display : Option (Record String) → String
  | none => "none"
  | some a => s!"{a.key}:{a.payload}"

private def report (name : String) (xs : List (Record String)) : IO Unit :=
  IO.println s!"{name}:sort={display (winner xs)};direct={display (directWinner xs)}"

def main (args : List String) : IO Unit := do
  let k := (args.headD "5").toInt!
  let xs : List (Record String) :=
    [⟨-3, "low"⟩, ⟨k, "first"⟩, ⟨k, "second"⟩, ⟨k - 1, "below"⟩, ⟨k, "first"⟩]
  report "empty" []
  report "singleton" [⟨k, "only"⟩]
  report "duplicates" xs
  report "equal-keys" [⟨k, "first"⟩, ⟨k, "second"⟩]
  let raw := representedWinner represented
  let directRaw := directRepresentedWinner represented
  IO.println s!"represented:sort={display (raw.map decode)};tag={(raw.map Prod.fst).getD 0};direct={display (directRaw.map decode)};tag={(directRaw.map Prod.fst).getD 0}"
  let large := adversarial 256
  report "adversarial" large
  let measured := Resources.SortingHead.selectMeasured Record.key large
  let sortingWork := Resources.SortingHead.sortingComparisons Record.key id large
  IO.println s!"work:measured={display measured.1};comparisons={measured.2.1};visits={measured.2.2};sorting-comparisons={sortingWork}"
