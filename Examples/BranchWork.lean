import Applications.Incremental.Reach.Branch
import Examples.CutWork

/-! Check reparenting and compare against both earlier discovery policies. -/

namespace Examples.BranchWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork CutTree
variable {n : Nat}

def start (s : Vertex n) (g : Rows n) : Branch n := (branched s).init g

private theorem reparent :
    let g := (side++[loopBack]).foldl install (empty 5)
    let d := start 0 g
    let x := d.next CutTree.cut
    let y := (x.next {CutTree.cut with present := true}).next {loopBack with present := false}
    let z := y.next CutTree.cut
    let w := z.next ⟨4,2,false⟩
    lookup d.tree.child 1 = [2] ∧ lookup x.tree.child 1 = [] ∧
    lookup x.tree.parent 2 = some 4 ∧ lookup x.tree.parent 1 = some 3 ∧
    lookup y.tree.parent 1 = some 0 ∧ y.temp.belowCut 1 y.tree.child = [1] ∧
    z.tree.seen = #v[true,false,true,true,true] ∧
    w.tree.seen = #v[true,false,false,false,true] := by decide +kernel

private theorem cut_list {s : Vertex n} {g : Rows n} {d : Branch n} {a : Edit n}
    (h : Branch.Ready s g d) (del : a.present = false)
    (hit : lookup d.tree.parent a.dst = some a.src) :
    let xs := d.temp.belowCut a.dst d.tree.child
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ i ∈ paths a.dst (edges d.tree.child) := by
  obtain ⟨_,_,temp,ls,cert,links,_⟩ := h
  rw [temp]
  refine ⟨detached_nodup a d.tree.child,fun i => ?_⟩
  rw [links]
  exact (detached_spec cert.rooted del hit links i).trans (cert.rooted.detached_iff del hit i).symm

private theorem branches_agree (s : Vertex n) (g : Rows n) (ps : List (Edit n)) :
    let d := branched s
    let b := guided s
    d.observe (d.replay (d.init g) ps) = b.observe (b.replay (b.init g) ps) :=
  (branched_history s g ps).trans (guided_history s g ps).symm

structure LocalWork where
  detached : Nat := 0
  descents : Nat := 0
  siblings : Nat := 0
  arrivals : Nat := 0
  boundary : Nat := 0
  restored : Nat := 0
  charge : Nat := 0

def track (c : LocalWork) (z : Branch n) (a : Edit n) (g r : Rows n) : LocalWork :=
  if a.present then
    let w := (drain g n (seed z.tree.seen a)).work
    { c with arrivals := c.arrivals+w.active
             charge := c.charge + 1 + (lookup z.tree.seen a.src).toNat + 10*w.active + 2*w.edges }
  else if lookup z.tree.parent a.dst = some a.src then
    let ds := z.temp.belowCut a.dst z.tree.child
    let d := ds.length
    let visits := (ds.map fun i => (lookup z.tree.child i).length).sum
    let degree := (lookup z.tree.child a.src).length
    let b := wipe false ds z.tree.seen
    let xs := border r ds
    let agenda := enter b xs ⟨⟨b,wipe none ds z.tree.parent,[]⟩,[]⟩
    let w := (drain g n agenda.forget).work
    let crossed := (xs.filter fun p => lookup b p.1).length
    let descend := 6*d-2+2*visits+2*(d-1)+1
    let remove := 6*d + 2 + degree + (degree-1)
    let probe := 2*d+6*xs.length+crossed
    { detached := c.detached+d
      descents := c.descents+visits
      siblings := c.siblings+degree
      arrivals := c.arrivals+w.active
      boundary := c.boundary+xs.length
      restored := c.restored+w.active
      charge := c.charge+2+descend+remove+probe+10*w.active+2*w.edges }
  else { c with charge := c.charge + 2 }

def inspect (d : Branch n) : Bool :=
  (List.finRange n).all fun i =>
    let v := lookup d.tree.child i
    (decide v.Nodup) && (List.finRange n).all fun j =>
      v.contains j == (lookup d.tree.parent j == some i)

def line (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let common := n+2*(base.length+ds.length)+i+j+k+l+2*n*(ds.length+1)
  let (outs,_) := execute .localStack s g ds
  let (_,x,y) := directory (incomingRows g) (ds.map flipEdge)
  let reverse := 4*n+8*(arcs g).length+2*ds.length+x+y
  let init := (restart s g).work
  let setup := 2*n+6*init.active-2+2*init.edges
  let extra := 3*n+4*(init.active-1)
  let mut full : Guide n := (guided s).init g
  let mut old : CutWork.Meter := {charge := setup}
  let mut z := start s g
  let mut count : LocalWork := {charge := setup+extra}
  let mut xs := [z.tree.seen]
  unless inspect z do throw label
  for a in ds do
    let v := z.next a
    let t := Guide.next s full a
    unless inspect v && v.tree.seen == t.seen do throw label
    old := CutWork.account s old full a t.rows t.back
    full := t
    count := track count z a v.rows v.back
    z := v
    xs := z.tree.seen :: xs
  let (ys,budget) := CutWork.witness s g ds
  unless xs == outs && ys == outs do throw label
  let stats := [count.detached,count.descents,count.siblings,count.boundary,
    count.restored,count.arrivals]
  return s!"{label} {stats} {[common,reverse,extra,common+budget,common+reverse+old.charge,common+reverse+count.charge]}"

def workloads (line : {k : Nat} → String → Vertex k → List (Edit k) →
    List (Edit k) → Except String String) : Except String (List String) := do
  let root : Fin 32 := 0
  let bridge : Edit 32 := ⟨0,1,false⟩
  let leaf : Edit 32 := ⟨30,31,false⟩
  let chord : Edit 32 := ⟨30,1,false⟩
  let reps := (List.replicate 32 [{chord with present:=true},chord]).flatten
  let dense := ((List.finRange 32).take 31).flatMap fun i =>
    ((List.finRange 32).take 31).map fun j => (⟨i,j,true⟩ : Edit 32)
  let many := (List.replicate 32 [leaf,{leaf with present:=true}]).flatten
  let star := (List.finRange 32).tail.map fun j => (⟨0,j,true⟩ : Edit 32)
  let sweep := (List.replicate 32 [bridge,{bridge with present:=true}]).flatten
  return [
    ← line "hidden" root [] [⟨1,2,true⟩,⟨0,1,true⟩],
    ← line "cycle" 0 cycleEdges [CutTree.cut],
    ← line "partial" 0 side [CutTree.cut],
    ← line "all" 0 (side++[loopBack]) [CutTree.cut],
    ← line "repeat" 0 (side++[loopBack]) [CutTree.cut,{CutTree.cut with present:=true},
      {loopBack with present:=false},CutTree.cut,⟨4,2,false⟩],
    ← line "large" root (chain 32) [bridge],
    ← line "small" root (chain 32) [leaf],
    ← line "miss" root (chain 32) [chord],
    ← line "dense" root (dense++[{leaf with present:=true}]) many,
    ← line "outside" root (chain 32) reps,
    ← line "sparse" root (chain 32) many,
    ← line "star" root star sweep]

def report := workloads line

def display : IO Unit := do
  match report with
  | .error e => throw (IO.userError e)
  | .ok ls => for l in ls do IO.println l

end Examples.BranchWork
