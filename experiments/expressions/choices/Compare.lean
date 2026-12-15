import Requests

open AuthorSource Requests

private def readEntries (path : String) : IO (List Entry) := do
  let some es := readFile (← IO.FS.readBinFile path)
    | throw (IO.userError s!"unreadable {path}")
  return es

private def timeCheck (label : String) (es : List Entry) (check : List Entry → Bool)
    (expected : Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut count := 0
  for _ in [:1000] do
    if check es then count := count + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless count = (if expected then 1000 else 0) do throw (IO.userError s!"{label} got {count}")
  IO.println s!"{label} {count} accepted in {elapsed} ns"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  let mask ← readEntries (dir ++ "/mask.forms")
  let exact ← readEntries (dir ++ "/exact.forms")
  for item in ["via","other","swap","insert","capture","twice","decoy","free","gone"] do
    let es ← readEntries (dir ++ "/" ++ item ++ "/expanded.forms")
    let keep := ["via","twice","decoy","free"].contains item
    timeCheck (item ++ " local") es (satisfiesAt `AuthorText.user_across Requests.first []) keep
    timeCheck (item ++ " mask") es (fun t => (changed mask t).isNone) keep
    timeCheck (item ++ " exact") es (fun t => decide (exact = t)) (item == "via")
  let desired ← readEntries (dir ++ "/cases/change.forms")
  let partialDraft ← readEntries (dir ++ "/cases/change-guess.forms")
  for item in ["loose","change"] do
    let es ← readEntries (dir ++ "/" ++ item ++ "/expanded.forms")
    let keep := item == "change"
    timeCheck (item ++ " local") es (satisfiesAt `AuthorText.user_change endpoints []) keep
    timeCheck (item ++ " mask") es (fun t => (changed partialDraft t).isNone) keep
    timeCheck (item ++ " exact") es (fun t => decide (desired = t)) keep
