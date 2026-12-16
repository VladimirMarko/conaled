import Applications.Incremental.Reach.Linked
import Examples.BranchWork

/-! Check full child order, parent rows and independent marks after every edit.
Compare full filtering, first-match erasure and indexed siblings. -/

namespace Examples.SiblingWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork CutTree BranchWork
variable {n : Nat}

def fastErase (c : Rows n) (i x : Vertex n) :=
  write c i ((lookup c i).erase x)

theorem fastErase_eq {c : Rows n} (nd : DistinctRows c) (a : Edit n) (del : a.present = false) :
    fastErase c a.src a.dst = install c a := by
  simp [install,del,fastErase,(nd a.src).erase_eq_filter]

private theorem agree (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := linked s
    let old := branched s
    let d := op.replay (op.init g) xs
    let v := old.replay (old.init g) xs
    d.tree.seen = v.tree.seen ∧ d.tree.parent = v.tree.parent :=
  ⟨(linked_history s g xs).trans (branched_history s g xs).symm,same_parents s g xs⟩

/-- After a known hit, bypassing two neighbors gives exactly the
same child rows as stopping at the first match. -/
private theorem fast_cut {s : Vertex n} {g : Rows n} {v : Branch n} {d : Directory n}
    (h : Branch.Ready s g v) (ok : d.Agrees v) (a : Edit n) (del : a.present = false)
    (hit : lookup v.tree.parent a.dst = some a.src) :
    (d.tree.kids.unlink a.src a.dst).Shows (fastErase v.tree.child a.src a.dst) := by
  have good := h.2.2.2
  obtain ⟨_,_,_,nd⟩ := good
  rw [fastErase_eq nd a del]
  exact Siblings.unlink_shows ok.1.2.2 nd a del (h.2.2.2.owner hit)

private theorem middle :
    let g := ([⟨0,1,true⟩,⟨0,2,true⟩,⟨0,3,true⟩] : List (Edit 4)).foldl install (empty 4)
    let old : Directory 4 := (linked 0).init g
    let cut := old.next ⟨0,2,false⟩
    let restored := cut.next ⟨0,2,true⟩
    lookup old.tree.kids.next 3 = some 2 ∧ lookup old.tree.kids.prev 1 = some 2 ∧
    lookup cut.tree.kids.next 3 = some 1 ∧ lookup cut.tree.kids.prev 1 = some 3 ∧
    lookup restored.tree.kids.first 0 = some 2 ∧ lookup restored.tree.kids.next 2 = some 3 ∧
    lookup restored.tree.kids.prev 2 = none := by decide +kernel

def chainOK (d : Siblings n) : Option (Vertex n) → List (Vertex n) → Bool
  | _,[] => true
  | b,i::xs => lookup d.prev i == b && lookup d.next i == xs.head? &&
      chainOK d (some i) xs

def inspectBoth (d : Directory n) (v : Branch n) : Bool :=
  let k := d.tree.kids
  d.tree.seen == v.tree.seen && d.tree.parent == v.tree.parent &&
    (List.finRange n).all fun i =>
      let xs := lookup v.tree.child i
      lookup k.first i == xs.head? && chainOK k none xs

def reportOne (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let common := n+2*(base.length+ds.length)+i+j+k+l+2*n*(ds.length+1)
  let (outs,_) := execute .localStack s g ds
  let (_,x,y) := directory (incomingRows g) (ds.map flipEdge)
  let reverse := 4*n+8*(arcs g).length+2*ds.length+x+y
  let init := (restart s g).work
  let setup := 2*n+6*init.active-2+2*init.edges
  let extra := 3*n+4*(init.active-1)
  let mut z := start s g
  let mut ptr : Directory n := (linked s).init g
  let mut count : LocalWork := {charge := setup+extra}
  let mut xs := [ptr.tree.seen]
  let mut cuts := 0
  let mut erase := 0
  unless inspectBoth ptr z do throw label
  for a in ds do
    if !a.present && lookup ptr.tree.parent a.dst == some a.src then
      cuts := cuts+1
      erase := erase+3+2*(lookup z.tree.child a.src).idxOf a.dst
      unless fastErase z.tree.child a.src a.dst == install z.tree.child a do throw label
      unless ptr.tree.detach ptr.temp a.dst == z.temp.belowCut a.dst z.tree.child do throw label
    let v := z.next a
    ptr := ptr.next a
    unless inspectBoth ptr v do throw label
    if label == "core" then
      let some p := lookup ptr.tree.parent a.dst | throw label
      if p == a.src then throw label
    count := track count z a v.rows v.back
    z := v
    xs := ptr.tree.seen :: xs
  unless xs == outs do throw label
  if label == "core" && (count.restored != 29 || count.boundary != 870) then throw label
  let old := common+reverse+count.charge
  let setupPremium := 2*n+3*(init.active-1)
  let online := 3*count.arrivals+count.detached+count.descents+7*cuts
  let previous := 2*count.siblings+cuts
  let stats := [cuts,count.siblings,count.detached,count.descents,count.arrivals]
  return s!"{label} {stats} {[setupPremium,previous,erase,online,old,old+erase-previous,old+setupPremium+online-previous]}"

def report : Except String (List String) := do
  let root : Fin 32 := 0
  let dense := ((List.finRange 32).take 31).flatMap fun i =>
    ((List.finRange 32).take 31).map fun j => (⟨i,j,true⟩ : Edit 32)
  let cuts := ((List.finRange 32).tail.take 29).map fun i => (⟨0,i,false⟩ : Edit 32)
  let core ← reportOne "core" root dense cuts
  let star := (List.finRange 32).tail.map fun j => (⟨0,j,true⟩ : Edit 32)
  let visit (edges : List (Edit 32)) := (edges.map fun a => [{a with present:=false},a]).flatten
  let cycleStar := visit star
  let rotate ← reportOne "rotate" root star (cycleStar++cycleStar)
  let other ← reportOne "other" root star (visit star.reverse)
  return core :: rotate :: other :: (← workloads reportOne)

def display : IO Unit := do
  match report with
  | .error e => throw (IO.userError e)
  | .ok ls => for l in ls do IO.println l

end Examples.SiblingWork
