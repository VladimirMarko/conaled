import Examples.CutTree
import Examples.ReachWork

/-! Compare three schedules and check every pair of edits on three vertices. -/
namespace Examples.CutWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork CutTree
variable {n : Nat}

structure Meter where
  copies : Nat := 0
  lost : Nat := 0
  recovered : Nat := 0
  boundary : Nat := 0
  cuts : Nat := 0
  entered : Nat := 0
  examined : Nat := 0
  charge : Nat := 0
  deriving Repr

def account (s : Vertex n) (c : Meter) (z : Guide n) (a : Edit n) (g r : Rows n) : Meter :=
  if a.present then
    let w := (drain g n (seed z.seen a)).work
    { c with charge := c.charge + 1 + (lookup z.seen a.src).toNat + 6*w.active + 2*w.edges }
  else if lookup z.parent a.dst = some a.src then
    let b := prune s a z.links
    let lost := z.links.length - b.links.length
    let xs := incoming r z.seen b.seen
    let t := enter b.seen xs ⟨b,[]⟩
    let w := (drain g n t.forget).work
    let crossed := (xs.filter fun p => lookup b.seen p.1).length
    let copy := 2*n + 1 + 4*z.links.length + 3*b.links.length
    let probe := 5*n + lost + 6*xs.length + crossed
    {copies := c.copies + b.links.length
     lost := c.lost + lost
     recovered := c.recovered + w.active
     boundary := c.boundary + xs.length
     cuts := c.cuts + 1
     entered := c.entered + t.todo.length
     examined := c.examined + w.edges
     charge := c.charge + 2 + copy + probe + 6*w.active + 2*w.edges}
  else { c with charge := c.charge + 2 }

def witness (s : Vertex n) (g : Rows n) (ds : List (Edit n)) :
    List (Marks n) × Nat := Id.run do
  let mut u := g
  let mut t := discover s g
  let init := (restart s g).work
  let mut price := 2*n+6*init.active-2+2*init.edges
  let mut xs := [t.seen]
  for a in ds do
    u := install u a
    if a.present then
      let w := (drain u n (seed t.seen a)).work
      price := price + 1 + (lookup t.seen a.src).toNat + 6*w.active + 2*w.edges
    else
      price := price + 2
      if lookup t.parent a.dst = some a.src then
        let w := (restart s u).work
        price := price + (2*n+6*w.active-2+2*w.edges)

    t := rebuildOnCut s u t a
    xs := t.seen :: xs
  return (xs,price)

def line (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let common := n+2*(base.length+ds.length)+i+j+k+l+2*n*(ds.length+1)
  let (outs,c) := execute .localStack s g ds
  let (_,x,y) := directory (incomingRows g) (ds.map flipEdge)
  let reverse := 4*n+8*(arcs g).length+2*ds.length+x+y
  let init := (restart s g).work
  let mut z : Guide n := ⟨discover s g,g,incomingRows g⟩
  let mut count : Meter := {charge := 2*n+6*init.active-2+2*init.edges}
  let mut xs := [z.seen]
  for a in ds do
    let v := Guide.next s z a
    count := account s count z a v.rows v.back
    z := v
    xs := z.seen :: xs
  let (ys,budget) := witness s g ds
  unless xs == outs && ys == outs do throw label
  let stats := [count.cuts,count.copies,count.lost,count.boundary,count.entered,
    count.recovered,count.examined]
  return s!"{label} {stats} {[common,reverse,work n c,count.charge,common+work n c,common+budget,common+reverse+count.charge]}"

def report : Except String (List String) := do
  let root : Fin 32 := 0
  let bridge : Edit 32 := ⟨0,1,false⟩
  let leaf : Edit 32 := ⟨30,31,false⟩
  let chord : Edit 32 := ⟨30,1,false⟩
  let reps := (List.replicate 32 [{chord with present:=true},chord]).flatten
  let dense := ((List.finRange 32).take 31).flatMap fun i =>
    ((List.finRange 32).take 31).map fun j => (⟨i,j,true⟩ : Edit 32)
  let many := (List.replicate 32 [leaf,{leaf with present:=true}]).flatten
  return [
    ← line "hidden" root [] [⟨1,2,true⟩,⟨0,1,true⟩],
    ← line "cycle" 0 cycleEdges [cut],
    ← line "partial" 0 side [cut],
    ← line "all" 0 (side++[loopBack]) [cut],
    ← line "large" root (chain 32) [bridge],
    ← line "small" root (chain 32) [leaf],
    ← line "miss" root (chain 32) [chord],
    ← line "dense" root (dense++[{leaf with present:=true}]) many,
    ← line "outside" root (chain 32) reps]

private def bits (e : Fin 3 → Fin 3 → Bool) : Marks 3 :=
  Vector.ofFn fun i => i == 0 || e 0 i || (List.finRange 3).any fun j => e 0 j && e j i

private def setEdge (e : Fin 3 → Fin 3 → Bool) (a : Edit 3) (i j : Fin 3) :=
  if a.src == i && a.dst == j then a.present else e i j

def exercise : Except String Nat := do
  let pairs := (List.finRange 3).flatMap fun i => (List.finRange 3).map (i,·)
  let changes := pairs.flatMap fun p => [false,true].map fun b => (⟨p.1,p.2,b⟩ : Edit 3)
  let mut total := 0
  for mask in List.range 512 do
    let e (i j : Fin 3) := mask.testBit (3*i.val+j.val)
    let g := pairs.foldl (fun v p => install v ⟨p.1,p.2,e p.1 p.2⟩) (empty 3)
    let z : Guide 3 := ⟨discover 0 g,g,incomingRows g⟩
    unless z.seen == bits e do throw "initial"
    for a in changes do
      let y := Guide.next 0 z a
      let u := rebuildOnCut 0 y.rows z.toForest a
      let first := bits (setEdge e a)
      unless y.seen == first && u.seen == first do throw "first"
      for b in changes do
        let x := Guide.next 0 y b
        let t := rebuildOnCut 0 x.rows u b
        let second := bits (setEdge (setEdge e a) b)
        unless x.seen == second && t.seen == second do throw s!"second {mask} {a.src} {a.dst} {b.src} {b.dst}"
        total := total+1
  return total

def display : IO Unit := do
  match exercise with
  | .error e => throw (IO.userError e)
  | .ok n => IO.println s!"paired histories {n}"
  match report with
  | .error e => throw (IO.userError e)
  | .ok rows => for row in rows do IO.println row

end Examples.CutWork
