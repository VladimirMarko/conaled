import Inspect
import Client
open Lean NamedRows AuthorSource

deriving instance DecidableEq for NamedRows.Node
deriving instance DecidableEq for NamedRows.Row

run_cmd do
  let env ← getEnv
  let input ← IO.FS.readBinFile "input.forms"
  let some es := readFile input | throwError "parse"
  let rs ← ofExcept (NamedRows.select es)
  unless rs = picked do throwError "different selection"
  let some text := String.fromUTF8? input | throwError "expected UTF-8"
  let some value := (← getConstInfo `Live.letters).value? true | throwError "missing input"
  unless text.toUTF8 == input && SquareKit.Internal.GraphArtifactEquality.exprEq value
      (quoteLetters text) do throwError "different source"
  ofExcept (verify env rs)
  let t ← IO.monoNanosNow
  for (n,e) in requests rs do
    unless agrees env.find? (n,e) do throwError "application or index mismatch at {n}"
  let a ← IO.monoNanosNow
  let mut count := 0
  for (pre,names) in [(`Live, es.map (·.key.2)), (`Emitted, (requests rs).map Prod.fst)] do
    for n in names do
      Fence.checkRecord pre n
      count := count + 1
  let stop ← IO.monoNanosNow
  IO.println s!"association {count} rows, applications {a-t} ns, records {stop-a} ns"
  Fence.inspect
