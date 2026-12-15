import Project
import Projection
import SquareKit.Internal.GraphEmission
open Lean Elab Command SquareKit.Internal.GraphEmission

run_cmd do
  let mut todo := [`AuthorText.user_run, `AuthorText.user_example, `SquareKit.Author.pushTail]
  let mut seen : NameSet := {}
  let mut count := 0
  for _ in [:30000] do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let c ← getConstInfo n
    let p := Joint.project c
    todo := dependencies c ++ c.all ++ todo
    if Frontier.permitted c then continue
    if n == `propext && c.isAxiom then
      IO.println "axiom propext"
      continue
    unless Frontier.permitted p do throwError "unsupported {n}"
    count := count + 1
    IO.println s!"metadata {n}"
  unless todo.isEmpty do throwError "incomplete"
  IO.println s!"closure {seen.toList.length}, projected {count}"
  let some es := AuthorSource.readFile (← IO.FS.readBinFile "input.forms")
    | throwError "invalid source"
  let mut proofs := 0
  for e in es do
    if let .declare _ true .. := e then
      let n := e.key.2
      let .thmInfo _ ← getConstInfo n | throwError "missing theorem {n}"
      if seen.contains n then throwError "proof reached {n}"
      proofs := proofs + 1
      IO.println s!"outside {n}"
  unless proofs == 7 do throwError "expected seven proofs"
