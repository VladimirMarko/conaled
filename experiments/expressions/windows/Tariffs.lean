import Checks

open Recent Feedback.Accounting Projects

def showRun (ns : List Nat) : IO Unit := do
  let retained := Delivered.retainedRun ns
  let fresh := Delivered.freshRun ns
  let direct := Delivered.directRun ns
  let win := rapid ns
  unless win.1.1 == direct.1.1 && win.1.1 == fresh.1.1 && win.1.1 == retained.1.1 do
    throw (IO.userError "prefix disagreement")
  IO.println s!"{reprStr direct.2} {reprStr fresh.2} {reprStr retained.2} {reprStr win.2}"

def showLinked (t : Feedback.Code Pair) (u : Feedback.Code Nat) (total : Pair → Nat)
    (ns : List Nat) : IO Unit := do
  let meter := measured t u total
  let q := serve (fun k st => request meter k st) ns (0,(plan t u total).init)
  let endState := q.1.2.2
  let rows := q.1.1.map fun xs => xs.map fun row => (row.1.2.1,row.1.2.2,row.2)
  IO.println s!"{reprStr q.2} {reprStr (q.1.2.1,endState.1.2.2.length,endState.2.1.length,endState.2.2.length)} {(repr rows).pretty 100000}"

def slow : Nat → Feedback.Code Nat
  | 0 => .zip Nat.add .recur .recur
  | k+1 => .delay 1 (slow k)

def showSlow (k n : Nat) : IO Unit := do
  let t := slow k
  let ref := Feedback.Accounting.fresh t 0 n []
  let win := request (firstMeter t 0) n (0,(first t 0).init)
  let out := win.1.1.map Prod.snd
  unless out == ref.1 do throw (IO.userError "wrong delay")
  IO.println s!"{reprStr ref.2} {reprStr win.2} {win.1.2.2.2.2.length} {out.sum}"

def main : IO Unit := do
  for ns in [[],[0],[4,4],[4,1,0,6],[64,1],List.replicate 16 64,List.range 65,[64,0,1,64,65]] do
    showRun ns
  for ns in [[],[1,0,2,1],[3,2,4],[16,16]] do
    showLinked P_Cross.user_body P_Cross.user_count P_Cross.user_total ns
    showLinked P_Rapid.user_body P_Rapid.user_count P_Rapid.user_total ns
  for k in [1,8,32,64] do showSlow k 64
