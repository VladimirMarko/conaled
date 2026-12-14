import Examples.StyleRepairs

open StyleRepair

private def checkCase (label : String) (initial : Program) (steps : List Program)
    (target : Program) (expected : Option (List Bool)) : IO Unit := do
  let reference := direct target false
  unless reference == expected do
    throw (IO.userError s!"unexpected source meaning for {label}")
  let fresh := compile target
  let repaired := result false initial steps
  unless edits initial steps == target && repaired == fresh &&
      execute target.service false fresh == reference &&
      execute target.service false repaired == reference do
    throw (IO.userError s!"compiler disagreement for {label}")
  IO.println s!"{label}: {repr reference}"

def main : IO Unit := do
  checkCase "trial" start [changed, trial] trial (some [true, false])
  checkCase "unbound" expanded [unbound] unbound none
  checkCase "repaired" expanded [unbound, shadow] shadow
    (some [false, false, false, false, false])
