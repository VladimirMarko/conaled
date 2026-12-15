import Examples.Reachability

/-! Each route starts with the same graph and emits all marks after
every command. The retrospective directory counter is outside repair. -/
namespace Examples.ReachWork
open Incremental.Reach Dijkstra.Store Incremental.Growth Reachability
variable {n : Nat}

structure Cost where
  rounds : Nat := 0
  active : Nat := 0
  edges : Nat := 0
  seeds : Nat := 0
  clears : Nat := 0
  deriving Repr

def charge (c : Cost) (r : Run (Marks n) Traffic) (tests : Nat) (reset : Bool) : Cost where
  rounds := c.rounds+r.rounds
  active := c.active+r.work.active
  edges := c.edges+r.work.edges
  seeds := c.seeds+tests
  clears := c.clears+reset.toNat

def work (n : Nat) (c : Cost) :=
  if c.rounds = 0 then stackCharge n c.clears c.seeds c.active c.edges
  else n*c.clears + (5*n+1)*c.rounds + c.active + 2*c.edges

def execute (p : Strategy) (s : Vertex n) (g : Rows n) (ds : List (Edit n)) :
    List (Marks n) × Cost := Id.run do
  let r := p.start s g
  let mut z : State n := ⟨g,r.answer⟩
  let mut c := charge {} r (if r.rounds = 0 then 1 else 0) true
  let mut outs := [z.seen]
  for a in ds do
    let (t,b) := update p s z a
    let (tests,reset) := match p with
      | .bottom => (0,true)
      | .warm => (0,!a.present)
      | .rebuild => (1,true)
      | .localStack =>
        if a.present then (1+(lookup z.seen a.src).toNat,false) else (1,true)
    z := t
    c := charge c b tests reset
    outs := z.seen :: outs
  return (outs,c)

def directory (g : Rows n) (ds : List (Edit n)) : Rows n × Nat × Nat := Id.run do
  let mut u := g
  let mut probes := 0
  let mut conses := 0
  for a in ds do
    let row := lookup u a.src
    if a.present then
      probes := probes + min (row.idxOf a.dst + 1) row.length
      if a.dst ∉ row then conses := conses+1
    else
      probes := probes+row.length
      conses := conses+(row.filter (· != a.dst)).length
    u := install u a
  return (u,probes,conses)

def line (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let directoryWork := n+2*(base.length+ds.length)+i+j+k+l
  let output := 2*n*(ds.length+1)
  let (xs,b) := execute .bottom s g ds
  let (ys,w) := execute .warm s g ds
  let (zs,f) := execute .rebuild s g ds
  let (ts,r) := execute .localStack s g ds
  unless ys == xs && zs == xs && ts == xs do throw label
  let details := [b,w,f,r].map fun c => [c.rounds,c.active,c.edges,c.seeds,c.clears]
  let totals := [b,w,f,r].map fun c => directoryWork + output + work n c
  return s!"{label} {[n,base.length,ds.length,i,j,k,l,directoryWork,output]} {details} {totals}"

def chain (n : Nat) : List (Edit n) :=
  (List.finRange n).filterMap fun i =>
    if h : i.val+1 < n then some ⟨i,⟨i.val+1,h⟩,true⟩ else none

def star (n : Nat) : List (Edit (n+2)) :=
  ((List.finRange (n+2)).drop 2).map fun i => ⟨1,i,true⟩

def report : Except String (List String) := do
  let root : Fin 32 := 0
  let bridge : Edit 32 := ⟨0,1,true⟩
  let side := (chain 32).tail
  let fan := star 30
  let cycleEdges : List (Edit 3) := [⟨0,1,true⟩,⟨1,2,true⟩,⟨2,1,true⟩]
  return [
    ← line "hidden" (0 : Fin 3) [] [⟨1,2,true⟩,⟨0,1,true⟩],
    ← line "cycle" 0 cycleEdges [cutEntry],
    ← line "other" 0 (⟨0,2,true⟩::cycleEdges) [cutEntry],
    ← line "repeat" 0 cycleEdges [⟨0,1,true⟩,cutEntry,cutEntry,⟨0,1,true⟩],
    ← line "isolated" root [] side,
    ← line "row" root fan [⟨1,0,true⟩],
    ← line "chain" root side [bridge],
    ← line "star" root fan [bridge],
    ← line "redundant" root (chain 32) (List.replicate 10 bridge),
    ← line "cut" root (chain 32) [⟨0,1,false⟩]]

private def pairs3 : List (Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map (i,·)

/-- On three vertices a simple path has at most two edges. Read the graph
directly from the input bits, before constructing any adjacency lists. -/
private def direct3 (e : Fin 3 → Fin 3 → Bool) : Marks 3 := Vector.ofFn fun i =>
  i == 0 || e 0 i || (List.finRange 3).any fun j => e 0 j && e j i

def small : Except String Nat := do
  let mut count := 0
  for mask in List.range 512 do
    let e (i j : Fin 3) := mask.testBit (3*i.val + j.val)
    let initial := direct3 e
    let g := pairs3.zipIdx.foldl (fun rows (p,k) =>
      if mask.testBit k then install rows ⟨p.1,p.2,true⟩ else rows) (empty 3)
    for (i,j) in pairs3 do
      for b in [false,true] do
        let a : Edit 3 := ⟨i,j,b⟩
        let out := [direct3 fun u v => if u == i && v == j then b else e u v,initial]
        for p in [Strategy.bottom,.warm,.rebuild,.localStack] do
          unless (execute p 0 g [a]).1 == out do
            throw s!"failure {mask} {a.src} {a.dst} {b} {repr p}"
        count := count+1
  return count

def display : IO Unit := do
  match small with
  | .ok count => IO.println s!"single edits {count}"
  | .error e => throw (IO.userError e)
  match report with
  | .ok lines => for l in lines do IO.println l
  | .error e => throw (IO.userError e)

end Examples.ReachWork
