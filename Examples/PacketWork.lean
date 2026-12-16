import Applications.Incremental.Matching.Packet
import Examples.DelayWork

/-! Replay a shared packet stream with distinct initial bags.
Reconstruct logical prices separately from reference checks. -/
namespace Examples.PacketWork
open Incremental.Matching Incremental.Matching.Delay Examples.MatchingWork Examples.DelayWork Dijkstra.Store
variable {n : Nat}

structure Tally where
  base : Nat := 0
  scan : Nat := 0
  direct : Nat := 0
  chosen : Nat := 0
  active : Nat := 0

/-- A count of zero hides a dense legal update from the selector.
It cannot hide the result from the next deletion. -/
private theorem bad_size :
    let d := load false ([] : Bag 2) []
    let e := lower cross
    let q : Packet 2 := ⟨[(0,(1,1)),(1,(1,1))],0⟩
    let z := receive e 1 d q
    (dispatch 1 q).2 = .compact ∧
      (dispatch 1 {q with size := 2}).2 = .scan ∧
      z.2 = (true,2,2,true) ∧
      (receive e 1 z.1 ⟨[(0,(-1,-1)),(1,(-1,-1))],5⟩).2 = (true,0,-2,false) := by
  decide +kernel

private theorem first_tag (l u : Bag n) (p : Batch n) :
    let d := load false l u
    let t := 3*n/4
    runTagged (lower cross) d (dispatch t (produce (blank n) p).2) =
      fire (lower cross) (bounded t) d p :=
  runTagged_produce _ _ (load_ok false l u) p

private theorem delivered_packets (l u : Bag n) (ps : List (Batch n)) :
    let d := load false l u
    let v := stream (lower cross) (3*n/4) d (encode d.scratch ps)
    Correct (ps.foldl submit (bags l u)) v.1 ∧ v.2 = oracle (bags l u) ps :=
  encode_ok (load_ok false l u) ps

private theorem one_reader (l u : Bag n) (ps : List (Batch n)) :
    let d := load false l u
    onlinePaid false (fun _ _ => .compact) d ps <
      onlinePaid false (bounded (3*n/4)) d ps + emitted ps + ps.length +
        3*(widths (bags l u) ps).length + 2 :=
  counted_loss (load_ok false l u) ps

def measure (name : String) (l u : Bag n) (init : Device n) (ps : List (Batch n))
    (packets : List (Packet n))
    (tagged : List (Batch n × Move)) : Except String Tally := do
  let (v,_) ← trial l u ps
  let mut x := Vector.ofFn (profile l u)
  let mut d := init
  let mut byTag := init
  let mut wrong := init
  let mut fixed := init
  let mut scanned := init
  let mut touched := 0
  let mut bill := 0
  let e := lower cross
  let t := 3*n/4
  unless packets.length == ps.length && tagged.length == ps.length do throw "lost packet"
  for p in ps, z in packets, a in tagged do
    let (rows,o) := reference x p
    let (new,answer) := receive e t d z
    let shared := runTagged e byTag a
    let directResult := execute e (fun _ _ => .compact) fixed z.groups
    let scanResult := execute e (fun _ _ => .scan) scanned z.groups
    for y in [directResult,scanResult] do
      unless y.2 == o && inspect y.1 rows && y.1.downstream == o.2.1 do throw "fixed"
    fixed := directResult.1
    scanned := scanResult.1
    byTag := shared.1
    unless shared.2 == o && inspect shared.1 rows && shared.1.downstream == o.2.1 do throw "tag"
    let bad := receive e t wrong { z with size := if z.size ≤ t then t+1 else 0 }
    wrong := bad.1
    unless answer == o && bad.2 == o && inspect new rows && inspect bad.1 rows &&
        new.downstream == o.2.1 && bad.1.downstream == o.2.1 do throw name
    unless z.size == z.groups.length do throw "wrong count"
    if o.1 && !z.groups.isEmpty then
      touched := touched+1
      bill := bill + price n z.size d.live (fromSize t z.size d.live z.groups)
    x := rows
    d := new
  unless bill == onlinePaid false (bounded t) init ps && v.changed == touched do throw "charges"
  let sc := onlinePaid false (fun _ _ => .scan) init ps
  let di := onlinePaid false (fun _ _ => .compact) init ps
  let base := 13*n + 7*(l.length+u.length) + 2*l.length + 5 +
    6*v.checked + 5*v.installed + 9*v.batches
  return ⟨base,sc,di,bill,touched⟩

def fan (name : String) (clients : List (Bag n × Bag n)) (ps : List (Batch n)) :
    Except String String := do
  let readers := clients.map fun (l,u) => (l,u,load false l u)
  let some (_,_,first) := readers.head? | throw "missing reader"
  let packets := encode first.scratch ps
  let tagged := packets.map (dispatch (3*n/4))
  let count := (packets.map Packet.size).sum
  let mut totals : Tally := {}
  for (l,u,init) in readers do
    let row ← measure name l u init ps packets tagged
    totals := ⟨totals.base+row.base,totals.scan+row.scan,totals.direct+row.direct,
      totals.chosen+row.chosen,totals.active+row.active⟩
  let setup := 9*(ps.map List.length).sum + count
  let (b,g) := (ps.length,count)
  let active := totals.active
  let common := setup + totals.base + b*clients.length
  let free := common + totals.chosen + (2*clients.length + 3*active)
  let shared := common + totals.chosen + 2*active + 2 + 3*b + g + b
  let prices := [common + totals.scan,common + totals.direct,free,free + g + b,shared]
  return s!"{name} {clients.length} {b} {g} {active} {common} {prices}"

def rows : Except String (List String) := do
  let pos : Batch 64 := [(0,(1,1))]
  let dense := (List.finRange 64).map (·,((1,1) : Counts))
  let undo (p : Batch 64) := p.map fun a => (a.1,-a.2)
  let burst := List.replicate 12 pos ++ [dense] ++ List.replicate 12 (undo pos) ++ [undo dense]
  let clients : List (Bag 64 × Bag 64) := [([],[]),([0],[0]),([1],[1]),([2],[1]),([3],[3])]
  return [
    ← fan "empty" clients [[(63,(-1,-1))],[],pos ++ undo pos],
    ← fan "rejected" clients [undo dense,dense],
    ← fan "sparse" clients (alternating pos),
    ← fan "dense" clients (alternating dense),
    ← fan "mixed" clients [undo pos,dense,[],pos ++ undo pos,undo dense,pos],
    ← fan "bursts" (clients.take 1) (burst ++ burst),
    ← fan "bursts" (clients.take 2) (burst ++ burst),
    ← fan "bursts" (clients.take 3) (burst ++ burst),
    ← fan "bursts" (clients.take 4) (burst ++ burst),
    ← fan "bursts" clients (burst ++ burst)]

def display : IO Unit := do
  match rows with
  | .error reason => throw (IO.userError reason)
  | .ok lines => for line in lines do IO.println line

end Examples.PacketWork
