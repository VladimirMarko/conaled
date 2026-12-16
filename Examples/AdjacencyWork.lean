import Applications.Incremental.Reach.IndexedGraph
import Examples.SiblingWork

/-! Compare list and membership-indexed graph rows on the same ordered
forward traversal and incoming repairs, with complete output vectors. -/

namespace Examples.AdjacencyWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork CutTree BranchWork SiblingWork
variable {n : Nat}

/-- The graph may initially repeat a neighbor. Deletion clears them all. -/
private theorem repeated :
    let x := Adjacency.build ([1,2,1] : List (Vertex 3))
    match Adjacency.update 1 false x with
    | .repeated ys => ys = [2]
    | .indexed _ => False := by rfl

private theorem kept (s : Vertex n) (g : Rows n) (ps : List (Edit n)) :
    let d := indexed s
    let u := d.replay (d.init g) ps
    let v := (branched s).replay ((branched s).init g) ps
    u.tree.seen = answer s (ps.foldl install g) ∧ u.tree.parent = v.tree.parent :=
  ⟨indexed_history s g ps,
    (congrArg Linked.parent (indexed_replay s g ps).1).trans (same_parents s g ps)⟩

private theorem snapshot :
    let g := ([⟨0,1,true⟩,⟨0,2,true⟩,⟨0,3,true⟩,⟨2,1,true⟩] : List (Edit 4)).foldl install (empty 4)
    let x := IndexedGraph.init 0 g
    let y := x.next ⟨0,1,false⟩
    let z := x.next ⟨0,1,true⟩
    let w := y.next ⟨0,1,true⟩
    let row := fun u i => (IndexedRows.incomingAt u i).map Prod.fst
    row x.rows 0 = [3,2,1] ∧ row x.back 1 = [2,0] ∧
    row y.rows 0 = [3,2] ∧ row y.back 1 = [2] ∧
    row z.rows 0 = [3,2,1] ∧ row z.back 1 = [2,0] ∧
    row w.rows 0 = [1,3,2] ∧ row w.back 1 = [0,2] := by decide +kernel

def checkRows (v : IndexedRows n) (g : Rows n) : Bool :=
  (List.finRange n).all fun i =>
    let xs := lookup g i
    let same := (IndexedRows.incomingAt v i).map Prod.fst == xs
    match lookup v i with
    | .indexed d =>
      same && (List.finRange n).all fun j => lookup d.member j == xs.contains j
    | _ => false

def fee (g : Rows n) (a : Edit n) :=
  let xs := lookup g a.src
  let k := xs.idxOf a.dst
  let hit := decide (k < xs.length)
  let fast := if a.present then min xs.length (k+1) + (!hit).toNat
    else if hit then 2*k+1 else xs.length
  let ptr := 2 + if hit == a.present then 0 else 8
  (fast,ptr)

def compare (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let (_,x,y) := directory (incomingRows g) (ds.map flipEdge)
  let m := (arcs g).length
  let common := n+2*base.length+i+j+2*n*(ds.length+1)+4*n+8*m+4*ds.length
  let init := (restart s g).work
  let setup := 2*n+6*init.active-2+2*init.edges + 5*n+7*(init.active-1)
  let mut z := start s g
  let mut d := IndexedGraph.init s g
  let mut count : LocalWork := {charge := setup}
  let mut cuts := 0
  let mut fast := 0
  let mut ptr := 0
  let mut visited := 0
  unless checkRows d.rows z.rows && checkRows d.back z.back do throw label
  let (outs,_) := execute .localStack s g ds
  let mut marks := [d.tree.seen]
  for a in ds do
    let (p,q) := fee z.rows a
    let (u,v) := fee z.back (flipEdge a)
    fast := fast+p+u
    ptr := ptr+q+v
    let w := z.next a
    if !a.present then
      unless fastErase z.rows a.src a.dst == w.rows &&
          fastErase z.back a.dst a.src == w.back do throw "first match"
    if a.present then
      visited := visited+(drain w.rows n (seed z.tree.seen a)).work.edges
    else if lookup z.tree.parent a.dst == some a.src then
      cuts := cuts+1
      let detached := z.temp.belowCut a.dst z.tree.child
      let b := wipe false detached z.tree.seen
      let agenda := enter b (border w.back detached) ⟨⟨b,wipe none detached z.tree.parent,[]⟩,[]⟩
      visited := visited+(drain w.rows n agenda.forget).work.edges
    d := d.next a
    unless checkRows d.rows w.rows && checkRows d.back w.back &&
        d.tree.parent == w.tree.parent && d.tree.seen == w.tree.seen do throw label
    marks := d.tree.seen::marks
    count := track count z a w.rows w.back
    z := w
  unless marks == outs do throw label
  let links := 3*count.arrivals+count.detached+count.descents+7*cuts
  let cost := common+count.charge+links-(2*count.siblings+cuts)
  let startup := 2*n*(3*n+4)+18*m
  let iteration := 2*(count.arrivals+count.detached)+visited+count.boundary
  let stats := [ds.length,m,count.arrivals,visited,count.detached,count.boundary]
  let prices := [cost,k+l,x+y,fast,startup,ptr,iteration,cost+k+l+x+y,cost+fast,cost+startup+ptr+iteration]
  return s!"{label} {stats} {prices}"

def report : Except String (List String) := do
  let root : Fin 32 := 0
  let dense := ((List.finRange 32).take 31).flatMap fun i =>
    ((List.finRange 32).take 31).map fun j => (⟨i,j,true⟩ : Edit 32)
  let cuts := ((List.finRange 32).tail.take 29).map fun i => (⟨0,i,false⟩ : Edit 32)
  let star := (List.finRange 32).tail.map fun j => (⟨0,j,true⟩ : Edit 32)
  let visit (edges : List (Edit 32)) := (edges.map fun a => [{a with present:=false},a]).flatten
  let repeated (k : Nat) (as : List (Edit 32)) := (List.replicate k as).flatten
  let rows := visit star
  let front := visit ([⟨0,31,true⟩] : List (Edit 32))
  let rev := star.map flipEdge
  return [
    ← compare "core" root dense cuts,
    ← compare "short" root star rows,
    ← compare "rotate" root star (repeated 8 rows),
    ← compare "front" root star (repeated 248 front),
    ← compare "incoming" root rev (repeated 8 (visit rev)),
    ← compare "occupied" root star (repeated 16 star),
    ← compare "absent" root star (repeated 496 [⟨0,0,false⟩]),
    ← compare "hidden" root [] [⟨1,2,true⟩,⟨0,1,true⟩],
    ← compare "reparent" 0 (side++[loopBack]) [CutTree.cut,{CutTree.cut with present:=true},
      {loopBack with present:=false},CutTree.cut,⟨4,2,false⟩]]

def display : IO Unit := do
  match report with
  | .error e => throw (IO.userError e)
  | .ok ls => for line in ls do IO.println line

end Examples.AdjacencyWork
