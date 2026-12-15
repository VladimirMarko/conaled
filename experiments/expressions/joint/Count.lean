import Load
open Lean Elab Command SquareKit.Internal.GraphEmission

/-- Separate root selection, logical record construction and graph discovery
in the loaded environment. No checking claim is made for the closure. -/
elab "#probeEntry " source:str : command => do
  let fields := (← IO.FS.readFile source.getString).splitOn "\n" |>.filter (!·.isEmpty)
  let root :: labels := fields | throwError "no entry"
  let expected := labels.map String.toName
  let start ← IO.monoNanosNow
  let .defnInfo d ← getConstInfo root.toName | throwError "not a definition"
  let body := d.value
  unless expected.length == 5 && body.getAppFn == mkConst `AuthorProject.Entry.mk &&
      body.getAppNumArgs == 7 && body.getAppArgs.toList.drop 2 == expected.map (fun n => mkConst n) do
    throwError "unexpected fields"
  let selected ← IO.monoNanosNow
  for n in expected do
    let c ← getConstInfo n
    install (`Selected ++ n) (mkConst ``ConstantInfo) (← ofExcept (quoteRow c))
  let quoted ← IO.monoNanosNow
  let mut todo := expected
  let mut seen : NameSet := {}
  for _ in [:100000] do
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let c ← getConstInfo n
    todo := dependencies c ++ c.all ++ todo
  unless todo.isEmpty do throwError "incomplete"
  let finish ← IO.monoNanosNow
  IO.println s!"{root} {seen.toList.length} names. Nanoseconds {selected-start} {quoted-selected} {finish-quoted}"
