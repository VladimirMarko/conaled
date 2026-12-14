import Examples.IntermediateReplay
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Comparison

private def pick (q : Comparison.Query) (args : List String) : Except String (Demand × Visit) := do
  match args with
  | ["supplied",site,z,u,r] =>
    return (.supplied,⟨site, ← number z, ← number u, ← number r⟩)
  | [mode] =>
    let d ← match mode with
      | "ascending" => pure Demand.ascending
      | "descending" => pure Demand.descending
      | "unique" => pure Demand.unique
      | _ => throw "expected ascending, descending or unique"
    let visits := q.visits
    let some o := (if mode == "descending" then visits.reverse else visits).head?
      | throw "no legal middle input"
    return (d,o)
  | _ => throw "expected supplied SITE Z U OUTPUT, ascending, descending or unique"

private def render : Demand → String
  | .supplied => ".supplied"
  | .ascending => ".ascending"
  | .descending => ".descending"
  | .unique => ".unique"

private def command (path src : String) (args : List String) : Except String String := do
  let route :: program :: x :: v :: y :: w :: rest := args
    | throw "expected ROUTE PROGRAM X V Y W MODE"
  let s : Sample := ⟨← number x, ← number v, ← number y, ← number w⟩
  let rs := rows src
  let q ← requestRows rs route program s
  if let .direct _ := q.path then throw "expected a route through a middle model"
  let (d,o) ← pick q rest
  let r : Receipt := ⟨d,o,q.first.val,q.second.val⟩
  unless q.Accepts o d do
    match d with
    | .unique => throw "multiple legal middle inputs"
    | _ => throw "invalid middle observation"
  unless q.Confirms r do throw "check edge laws, ranges and endpoint inputs with scripts/Relations.lean"
  let inputs := s!"⟨{s.x}, {s.v}, {s.y}, {s.w}⟩"
  let seen := s!"⟨{reprStr o.site}, {o.state}, {o.input}, {o.output}⟩"
  let receipt := s!"⟨{render d}, {seen}, {r.left}, {r.right}⟩"
  return String.intercalate "\n" [
    "import Examples.IntermediateReplay",
    "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Comparison",
    s!"def source := include_str {reprStr path}",
    s!"def tokens : List Row := {reprStr rs}",
    s!"theorem replay : Traced source tokens {reprStr route} {reprStr program} {inputs}",
    s!"    {receipt} :=",
    "  traced (by decide +kernel) (by decide +kernel)"]

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "expected matrix file"; return 1
  match command (← IO.FS.realPath path).toString (← IO.FS.readFile path) rest with
  | .error msg => IO.eprintln msg; return 1
  | .ok text => IO.println text; return 0
