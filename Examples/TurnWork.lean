import Applications.Incremental.Reach.RowSwitch
import Examples.PromotionWork

/-! Reconstruct visit logs and compare measured, blind and offline row choices. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.TurnWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork BranchWork Turn
variable {n : Nat}

private theorem ordered (s : Vertex n) (g : Rows n) (h : DistinctRows g)
    (r : DistinctRows (incomingRows g)) (ps : List (Request n)) :
    let z := ps.foldl next (init ((linked s).init g))
    z.tree.seen = answer s ((ps.map Request.edge).foldl install g) ∧
    z.tree.parent = ((branched s).replay ((branched s).init g) (ps.map Request.edge)).tree.parent := by
  obtain ⟨marks,tree,_⟩ := history s g h r ps
  exact ⟨marks,(congrArg Linked.parent tree).trans (same_parents _ _ _)⟩

private theorem measured {xs : List (Vertex n)} (nd : xs.Nodup) (x : Vertex n) (k : Nat) :
    let ps := List.replicate k (Event.edit x true) ++ List.replicate k .read
    actual ⟨.repeated xs,0⟩ xs ps ≤ 5 * optimum (Promotion.price n) (traffic xs ps) :=
  reversible nd _

def buy (n k : Nat) := 3*n+4+9*k

def sell (k : Nat) := 2+2*k

structure Player where
  state : Meter := ⟨false,0⟩
  loss : Nat := 0
  track : Nat := 0
  pay : Nat := 0
  changes : Nat := 0

def add (s : Player) (e : Event n) (xs ys : List (Vertex n)) (blind : Bool) : Player :=
  let i := s.state.indexed
  let r := Turn.loss (e.bill xs) i
  let d := match e with
    | .edit x _ => xs.idxOf x
    | .read => xs.length
  let (signal,overhead) := match e with
    | .edit x present =>
      if i then
        let cap := limit present (decide (x ∈ xs))
        if blind then (0,2) else if cap == 0 then (r,14) else (r,16 + 4 * min cap (d+1))
      else (r,14 + 3*d)
    | .read =>
      if i then (r,16 + 3*d) else (0,12)
  let t := s.state.tick (Promotion.price n) signal
  let changed := i != t.indexed
  let fee := if changed then (if i then sell ys.length else buy n ys.length) else 0
  ⟨t,s.loss+r,s.track+overhead,s.pay+fee,s.changes+changed.toNat⟩

structure Ledger (n : Nat) where
  xs : List (Vertex n)
  smart : Player := {}
  blind : Player := {}
  minimum : Nat := 0
  stay : Nat := 0
  jump : Nat
  bills : List Bill := []

def Ledger.post (s : Ledger n) (e : Event n) : Ledger n :=
  let p := e.bill s.xs
  let ys := e.apply s.xs
  let x := s.stay + loss p false
  let y := s.jump + loss p true
  ⟨ys,add s.smart e s.xs ys false,add s.blind e s.xs ys true,s.minimum + min (p true) (p false),
    min x (y+sell ys.length),min y (x+buy n ys.length),p::s.bills⟩

def ledgers (g : Rows n) : Vector (Ledger n) n :=
  g.map fun xs => {xs,jump:=buy n xs.length}

def post (v : Vector (Ledger n) n) (i : Vertex n) (a : Event n) :=
  write v i ((lookup v i).post a)

def record (v : Vector (Ledger n) n) (a : Edit n) (reads : List (Vertex n)) :=
  reads.foldl (fun w i => post w i .read) (post v a.src (.edit a.dst a.present))

def valid (w : Vector (Ledger n) n) (s : Side n) (g : Rows n) : Bool :=
  (List.finRange n).all fun i =>
    let l := lookup w i
    let m := l.smart.state
    let xs := lookup g i
    l.xs == xs && decide xs.Nodup && (IndexedRows.incomingAt s.rows i).map Prod.fst == xs &&
      mode (lookup s.rows i) == m.indexed && lookup s.budget i == m.spent

private theorem decline :
    let xs := (List.finRange 32).tail.reverse
    let d : Row 32 := ⟨.repeated xs,0⟩
    let a := (List.replicate 13 (.edit 1 true : Event 32)).foldl Row.act d
    let b := (List.replicate 13 (.read : Event 32)).foldl Row.act a
    mode a.data = true ∧ (match b.data with | .repeated ys => ys | _ => []) = xs ∧ mode b.data = false ∧ b.spent = 0 := by
  decide +kernel

def measure (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let m := (arcs g).length
  let common := n+2*base.length+i+j+2*n*(ds.length+1)+4*n+8*m+4*ds.length
  let init := (restart s g).work
  let setup := 2*n+6*init.active-2+2*init.edges + 5*n+7*(init.active-1)
  let mut z := start s g
  let mut d := Turn.init ((linked s).init g)
  let mut f := ledgers g
  let mut r := ledgers z.back
  let mut count : LocalWork := {charge := setup}
  let mut cuts := 0
  let (outs,_) := execute .localStack s g ds
  let mut marks := [d.tree.seen]
  let mut seen := 0
  unless valid f d.out z.rows && valid r d.back z.back do throw "initial rows"
  for a in ds do
    let w := z.next a
    let cut := !a.present && lookup z.tree.parent a.dst == some a.src
    if cut then cuts := cuts+1
    let detached := if cut then z.temp.belowCut a.dst z.tree.child else []
    let arrivals := (List.finRange n).filter fun k =>
      lookup w.tree.seen k && (!lookup z.tree.seen k || detached.contains k)
    seen := seen + arrivals.length
    d := next d ⟨a,arrivals,detached⟩
    f := record f a arrivals
    r := record r (flipEdge a) detached
    unless valid f d.out w.rows && valid r d.back w.back && d.tree.parent == w.tree.parent &&
        d.tree.seen == w.tree.seen do throw label
    marks := d.tree.seen::marks
    count := track count z a w.rows w.back
    z := w
  unless marks == outs && count.arrivals == seen do throw "visits"
  let links := 3*count.arrivals+count.detached+count.descents+7*cuts
  let cost := common+count.charge+links-(2*count.siblings+cuts)
  let rows := f.toList ++ r.toList
  let c := Promotion.price n
  let total := fun k : Ledger n → Nat => (rows.map k).sum
  let fixed := fun l : Ledger n => optimum c l.bills.reverse
  let variableCost := fun l : Ledger n => min l.stay l.jump
  let flat := fun x : Player => x.loss+c*x.changes
  let charged := fun x : Player => x.loss+x.pay
  for v in rows do
    unless flat v.smart ≤ 5*fixed v && fixed v ≤ 8*variableCost v &&
        charged v.smart ≤ flat v.smart do throw "bound"
  let baseCost := cost + total Ledger.minimum
  let stats := fun f : Ledger n → Player =>
    let switches := total fun l => (f l).changes
    let lossSum := total fun l => (f l).loss
    let conversions := total fun l => (f l).pay
    let tracked := 8*n+total fun l => (f l).track
    [switches,lossSum,conversions,tracked,baseCost+lossSum+conversions+tracked]
  let oracle := [ds.length,baseCost,total fixed,total variableCost]
  return s!"{label} {oracle} {stats Ledger.smart} {stats Ledger.blind}"

def report : Except String (List String) := do
  let s : Vertex 32 := 0
  let previous ← PromotionWork.workloads measure
  let star := (List.finRange 32).tail.map fun j => (⟨0,j,true⟩ : Edit 32)
  let visit (edges : List (Edit 32)) := (edges.map fun a => [{a with present:=false},a]).flatten
  let repeated (k : Nat) (as : List (Edit 32)) := (List.replicate k as).flatten
  let fan := star.tail.map (fun a => {a with src:=1})
  let openFan := visit ([⟨0,1,true⟩] : List (Edit 32))
  let bridge := (⟨0,1,true⟩ : Edit 32)
  let promoted := repeated 21 ([⟨0,1,true⟩] : List (Edit 32))
  let sweep := star.reverse.map fun a => {a with present:=false}
  let drain := promoted ++ sweep
  let thin := promoted ++ sweep.take 23
  let alternate : List (Edit 32) := [⟨0,9,true⟩,⟨0,9,false⟩]
  let emptyRow : Edit 32 := ⟨0,1,false⟩
  let burst := repeated 14 ([⟨1,2,true⟩] : List (Edit 32))
  let cycle := burst ++ repeated 13 openFan
  return previous ++ [
    ← measure "drain" s star drain,
    ← measure "thin" s star (thin ++ repeated 512 alternate),
    ← measure "empty" s star (drain ++ repeated 1024 [emptyRow]),
    ← measure "below" s (bridge::fan) (burst.take 13 ++ repeated 13 openFan),
    ← measure "above" s (bridge::fan) cycle,
    ← measure "repeat" s (bridge::fan) (repeated 12 cycle)]

def display : IO Unit := do
  match report with
  | .error msg => throw (IO.userError msg)
  | .ok lines => for s in lines do IO.println s
end Examples.TurnWork
