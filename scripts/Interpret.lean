import Examples.InterpretationReplay
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation

private def emit (path : String) (rs : List Row) (r : Request) (text : String) (answer : Nat) :=
  let input := s!"⟨{reprStr r.program}, {reprStr r.model}, {r.x}, {r.v}⟩"
  "import Examples.InterpretationReplay\n" ++
  "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation\n" ++
  s!"def source := include_str {reprStr path}\n" ++
  s!"def tokens : List Row := {reprStr rs}\n" ++
  s!"theorem replay : Verified source tokens {input} {reprStr text} {answer} :=\n" ++
  "  verify _ _ _ (by decide +kernel) (by decide +kernel)"

private def command (path src : String) (args : List String) : Except String String := do
  let [mode, name, model, a, b] := args | throw "expected run/emit PROGRAM MODEL X V"
  let r : Request := ⟨name, model, ← number a, ← number b⟩
  let rs := rows src
  let s ← select rs r
  let text := display s.job.translated
  match mode with
  | "run" => return s!"translated {text}\nresult {s.result}"
  | "emit" => return emit path rs r text s.result
  | _ => throw "expected run or emit"

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "expected source file"; return 1
  match command (← IO.FS.realPath path).toString (← IO.FS.readFile path) rest with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
