import Examples.MatchingChoice
import Examples.MatchingRetention
import Examples.MatchingWork

/-! Check four policies against raw batch enumeration on each representation.
The pricing pass observes work after the fact. -/
namespace Examples.SwitchWork
open Incremental Incremental.Matching Examples.MatchingWork Dijkstra.Store
variable {n : Nat} {S : Type}

def run (a : Scan S) (r : Rule S) (l u : Bag n) (ps : List (Batch n)) (choose : Batch n → Bool) :
    List Matching.Output := Id.run do
  let mut s := start r l u
  let mut outs := []
  for p in ps do
    let z := respond a r s (choose,p)
    outs := z.2 :: outs
    s := z.1
  return outs.reverse

def referenceRun (l u : Bag n) (ps : List (Batch n)) :
    List Matching.Output × List Nat := Id.run do
  let mut s := Vector.ofFn (profile l u)
  let mut outs := []
  let mut ks := []
  for p in ps do
    let (t,o) := reference s p
    let k := (List.finRange n).countP fun i => lookup t i != lookup s i
    if k != 0 then ks := k::ks
    s := t
    outs := o::outs
  return (outs.reverse,ks.reverse)

def runFused (l u : Bag n) (ps : List (Batch n)) : List Matching.Output := Id.run do
  let mut s := start (cached (lower cross)) l u
  let mut outs := []
  for p in ps do
    let (t,d) := fused (lower cross) s.1 p
    let z := testPositive.repair s.2 d
    outs := (t.accepted,t.index.total,d,z.2)::outs
    s := (t,z.1)
  return outs.reverse

def audit (a : Scan S) (r : Rule S) (rate : Rate) (l u : Bag n)
    (ps : List (Batch n)) (outs : List Matching.Output) : Except String Unit := do
  let threshold := rate.perRow*n
  let limit := threshold / rate.saving
  for choose in [(fun _ => true),(fun _ => false),byLength rate.saving threshold,byDrop limit] do
    unless run a r l u ps choose == outs do throw "wrong output"

def billing (n : Nat) (rate : Rate) (ks : List Nat) (init : Nat) : List Nat := Id.run do
  let mut localWork := 0
  let mut scanWork := 0
  let mut least := 0
  let mut uses := 0
  for k in ks do
    let r := rate.rebuild*k + rate.saving*k
    let s := rate.rebuild*k + rate.perRow*n
    localWork := localWork+r
    scanWork := scanWork+s
    least := least+min r s
    if r ≤ s then uses := uses+1
  let overhead := 1 + 2*ks.sum + 3*ks.length
  let t := rate.perRow*n/rate.saving
  let probes := (ks.map fun k => min k t).sum
  let bounded := 2 + 2*probes + 3*ks.length
  return [uses,probes,init+localWork,init+scanWork,init+least,init+least+overhead,init+least+bounded]

/-- Replay branch charges independently from the reference support counts. -/
def checkPrice (a : Scan S) (r : Rule S) (rate : Rate) (l u : Bag n) (ps : List (Batch n))
    (init : Nat) (prices : List Nat) : Bool :=
  let charge := fun choose => init + bill a r rate.cost (start r l u).1
    (ps.map fun p => (choose,p))
  prices[2]? == some (charge (fun _ => true)) &&
  prices[3]? == some (charge (fun _ => false)) &&
  prices[4]? == some (charge (rate.bounded n))

def line (label : String) (l u : Bag n) (ps : List (Batch n)) : Except String String := do
  let expr := lower cross
  let (v,_) ← trial l u ps
  let (outs,ks) := referenceRun l u ps
  unless ks.length == v.changed && ks.sum == v.installed do throw label
  audit plain (algebra expr) withoutTrace l u ps outs
  audit (rebuild expr) (cached expr) withTrace l u ps outs
  unless runFused l u ps == outs do throw label
  let directCosts := costs n l.length u.length v
  let cold := 2*n+7*(l.length+u.length)+2*l.length+3*n+4
  let shared := 9*v.records+v.grouped+6*v.checked+5*v.installed+9*v.batches
  let warm := shared + cold + 8*n + 1
  let noTrace := billing n withoutTrace ks (warm+3*n)
  let traced := billing n withTrace ks (warm+7*n)
  unless checkPrice plain (algebra expr) withoutTrace l u ps (warm+3*n) noTrace &&
      checkPrice (rebuild expr) (cached expr) withTrace l u ps (warm+7*n) traced do
    throw s!"branch charge mismatch on {label}"
  unless noTrace[2]? == directCosts[2]? && traced[2]? == directCosts[3]? do throw label
  return s!"{label} {[v.records,v.grouped,v.checked,v.installed,v.batches,v.changed,shared]} {directCosts.take 2} {noTrace} {traced} {warm+7*n+10*v.installed}"

def report : Except String (List String) := do
  let patch (k : Nat) : Batch 64 := ((List.finRange 64).take k).map (·,(1,1))
  let undo (q : Batch 64) := q.map fun x => (x.1,-x.2)
  let mix (k : Nat) := (List.replicate 8 [patch 1,patch k,undo (patch 1),undo (patch k)]).flatten
  let dup : Batch 64 := List.replicate 8 (0,(1,1))
  let cancel := dup ++ undo dup
  return [
    ← line "transfer" [0] [0,1] ([[(0,(-1,0)),(1,(1,0))],[(1,(-1,0))]] : List (Batch 2)),
    ← line "switch" [] [] [patch 1,patch 64,undo (patch 1),undo (patch 64)],
    ← line "both" [] [] (mix 64),
    ← line "repeat" [] [] (alternating dup),
    ← line "cancel" [] [] (List.replicate 32 cancel),
    ← line "reject" [] [] ((List.replicate 8 [undo dup,dup,cancel,undo dup]).flatten),
    ← line "sparse" [] [] (alternating (patch 1)),
    ← line "narrow" [] [] (alternating (patch 19)),
    ← line "margin" [] [] (alternating (patch 26)),
    ← line "dense" [] [] (alternating (patch 64))]

def display : IO Unit := do
  match report with
  | .ok lines => for l in lines do IO.println l
  | .error e => throw (IO.userError e)

end Examples.SwitchWork
