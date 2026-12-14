import Examples.InterpretationLaws
open SquareKit.FiniteTheory SquareKit.FiniteTheory.LawFile

private def check (s : Trial) : Claim := Id.run do
  for x in List.finRange (s.j.n + 1) do
    for v in List.finRange (s.j.n + 1) do
      let l := s.answer s.law.lhs x v
      let r := s.answer s.law.rhs x v
      if l != r then return .counter x v l r
  return .valid

private def describe : Claim → String
  | .valid => "valid"
  | .counter x v l r => s!"counterexample x={x} v={v} left={l} right={r}"

private def emit (maps laws : String) (ms ls : List Row) (label model : String) (c : Claim) :=
  let result := match c with
    | .valid => ".valid"
    | .counter x v l r => s!"(.counter {x} {v} {l} {r})"
  "import Examples.InterpretationLaws\n" ++
  "open SquareKit.FiniteTheory SquareKit.FiniteTheory.LawFile\n" ++
  s!"def maps := include_str {reprStr maps}\n" ++
  s!"def laws := include_str {reprStr laws}\n" ++
  s!"def ms : List Row := {reprStr ms}\n" ++
  s!"def ls : List Row := {reprStr ls}\n" ++
  s!"theorem replay : Verified maps laws ms ls {reprStr label} {reprStr model} {result} :=\n" ++
  "  verify (by decide +kernel) (by decide +kernel) (by decide +kernel)"

def main (args : List String) : IO UInt32 := do
  let [maps, laws, mode, label, model] := args
    | IO.eprintln "expected MAPS LAWS check/emit LAW MODEL"; return 1
  let ms := rows (← IO.FS.readFile maps)
  let ls := rows (← IO.FS.readFile laws)
  match resolve ms ls label model with
  | .error msg => IO.eprintln msg; return 1
  | .ok s =>
    let result := check s
    match mode with
    | "check" => IO.println (describe result)
    | "emit" =>
      IO.println (emit (← IO.FS.realPath maps).toString (← IO.FS.realPath laws).toString
        ms ls label model result)
    | _ => IO.eprintln "expected check or emit"; return 1
    return 0
