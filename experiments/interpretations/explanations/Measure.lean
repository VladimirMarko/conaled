import Examples.ExplanationReplay

/-! Compare proposing a tree with checking an explicit one in the turn job. -/
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation.Completion

def manual : Finding where
  claim := .program (.node (some ⟨"turn",.binary⟩)
    (fun i => if i.val = 0 then .leaf (0,0) else .leaf (1,1))) "@turn((#0,#1))"
  fits := false
  left := true
  right := true

def timeChecks (label : String) (d : Dispute) (n : Nat)
    (prepare : Dispute → Finding) : IO Unit := do
  let start ← IO.monoNanosNow
  for _ in [:n] do
    unless d.verify (prepare d) do throw (IO.userError "verification failed")
  let stop ← IO.monoNanosNow
  IO.println s!"{label} {n} runs {(stop-start)/1000} microseconds"

def main (args : List String) : IO Unit := do
  let [job,request] := args | throw (IO.userError "expected turn.maps turn.request")
  let xs := rows (← IO.FS.readFile job)
  let d ← IO.ofExcept (resolve xs xs (rows (← IO.FS.readFile request)))
  timeChecks "explicit" d 40 (fun _ => manual)
  for cache in [false,true] do
    timeChecks (if cache then "cache" else "query") d 40
      (fun a => a.assess (a.discover cache))
