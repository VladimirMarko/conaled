import Applications.Incremental.Reach.Promotion
import Examples.AdjacencyWork

/-! Charge per row so an offline policy can pick each direction separately. -/

namespace Examples.PromotionWork
open Incremental.Reach Dijkstra.Store Reachability ReachWork BranchWork Promotion
variable {n : Nat}

private theorem ordered (s : Vertex n) (g : Rows n) (h : DistinctRows g)
    (r : DistinctRows (incomingRows g)) (ps : List (Edit n)) :
    let z := ps.foldl next (promote ((linked s).init g))
    z.tree.seen = answer s (ps.foldl install g) ∧
      z.tree.parent = ((branched s).replay ((branched s).init g) ps).tree.parent ∧
      z.out.Funded ∧ z.back.Funded := by
  obtain ⟨marks,tree,_,⟨_,_,forward⟩,_,_,reverse⟩ := history s g h r ps
  exact ⟨marks,(congrArg Linked.parent tree).trans (same_parents s g ps),forward,reverse⟩

def usingIndex (r : Adjacency n) : Bool :=
  match r with | .indexed _ => true | .repeated _ => false

def valid (s : Side n) (g : Rows n) :=
  (List.finRange n).all fun i =>
    let xs := lookup g i
    decide xs.Nodup && (IndexedRows.incomingAt s.rows i).map Prod.fst == xs &&
      usingIndex (lookup s.rows i) == decide (Promotion.price n ≤ lookup s.budget i)

structure Cost where
  list : Nat := 0
  mixed : Nat := 3
  indexed : Nat := 0
  adaptive : Nat := 0
  tracking : Nat := 0
  convert : Nat := 0
  iteration : Nat := 0
  deriving Inhabited

def startCosts (g : Rows n) : Vector Cost n :=
  g.map fun xs => {indexed:=3*n+4+9*xs.length,adaptive:=4}

def modifyCosts (v : Vector Cost n) (s t : Side n) (g w : Rows n)
    (a : Edit n) : Vector Cost n :=
  let i := a.src
  let c := lookup v i
  let old := usingIndex (lookup s.rows i)
  let (l,p) := AdjacencyWork.fee g a
  let track := if old then 2 else 8 + 3*(lookup g i).idxOf a.dst
  let buy := if !old && usingIndex (lookup t.rows i) then 3*n+4+9*(lookup w i).length else 0
  let price := if old then p else l
  write v i {c with
    list := c.list+l, mixed := c.mixed+l+1, indexed := c.indexed+p,
    adaptive := c.adaptive + price + track + buy, tracking := c.tracking+track, convert := c.convert+buy}

def visits (v : Vector Cost n) (s : Side n) (g : Rows n) (xs : List (Vertex n)) :=
  xs.foldl (fun z i =>
    let c := lookup z i
    let extra := 2+(lookup g i).length
    let paid := if usingIndex (lookup s.rows i) then extra else 1
    write z i {c with
      mixed := c.mixed+1, indexed := c.indexed+extra,
      adaptive := c.adaptive+paid, iteration := c.iteration+paid}) v

private theorem transfer (xs : List (Vertex n)) (h : xs.Nodup) (x : Vertex n)
    (b : Bool) (c : Nat) (pay : 12*n+4 ≤ c+(xs.idxOf x-10)) :
    let d := Promotion.row x b c (.repeated xs)
    (∃ idx, d.1 = .indexed idx) ∧ Adjacency.Represents d.1 (Adjacency.assign x b xs) ∧
      3*n+4+9*(Adjacency.assign x b xs).length ≤ d.2 := by
  have step := amortized h x b c pay
  have r : (adjust x b xs).2 = xs.idxOf x := (find_spec x b xs).2.2
  refine ⟨(converted h x b c).mpr pay,row_ok x b c (by rfl) h,?_⟩
  simp only [Promotion.row,r]
  exact step.2

private theorem fork :
    let xs := (List.finRange 12)
    let a := Promotion.row 11 false 147 (.repeated xs)
    let b := Promotion.row 0 false 147 (.repeated xs)
    let value := fun d => (IndexedRows.incomingAt (Vector.replicate 12 d) 0).map Prod.fst
    usingIndex a.1 ∧ !usingIndex b.1 ∧ a.2 = 148 ∧ b.2 = 147 ∧
      value a.1 = xs.take 11 ∧ value b.1 = xs.tail := by decide +kernel

def measure (label : String) (s : Vertex n) (base ds : List (Edit n)) : Except String String := do
  let (g,i,j) := directory (empty n) base
  let m := (arcs g).length
  let common := n+2*base.length+i+j+2*n*(ds.length+1)+4*n+8*m+4*ds.length
  let init := (restart s g).work
  let setup := 2*n+6*init.active-2+2*init.edges + 5*n+7*(init.active-1)
  let mut z := start s g
  let mut d := promote ((linked s).init g)
  let mut f := startCosts g
  let mut r := startCosts z.back
  let mut count : LocalWork := {charge := setup}
  let mut cuts := 0
  let (outs,_) := execute .localStack s g ds
  let mut marks := [d.tree.seen]
  let mut seen := 0
  unless valid d.out z.rows && valid d.back z.back do throw "initial rows"
  for a in ds do
    let w := z.next a
    let e := next d a
    let cut := !a.present && lookup z.tree.parent a.dst == some a.src
    if cut then cuts := cuts+1
    let detached := if cut then z.temp.belowCut a.dst z.tree.child else []
    let arrivals := (List.finRange n).filter fun k =>
      lookup w.tree.seen k && (!lookup z.tree.seen k || detached.contains k)
    seen := seen + arrivals.length
    f := visits (modifyCosts f d.out e.out z.rows w.rows a) e.out w.rows arrivals
    r := visits (modifyCosts r d.back e.back z.back w.back (flipEdge a)) e.back w.back detached
    d := e
    unless valid d.out w.rows && valid d.back w.back && d.tree.parent == w.tree.parent &&
        d.tree.seen == w.tree.seen do throw label
    marks := d.tree.seen::marks
    count := track count z a w.rows w.back
    z := w
  unless marks == outs && count.arrivals == seen do throw "visits"
  let links := 3*count.arrivals+count.detached+count.descents+7*cuts
  let cost := common+count.charge+links-(2*count.siblings+cuts)
  let rows := f.toList ++ r.toList
  let total := fun k : Cost → Nat => (rows.map k).sum
  let selected := fun v : Vector Cost n => v.toList.countP (fun c => 0 < c.convert)
  let meters := [ds.length,selected f,selected r,total Cost.tracking,total Cost.convert,total Cost.iteration]
  let prices := [cost,cost+total Cost.list,cost+total Cost.indexed,cost+total Cost.adaptive,
    cost+total (fun c => min c.list c.indexed),cost+total (fun c => min c.mixed c.indexed)]
  return s!"{label} {meters} {prices}"

def workloads (run : String → Vertex 32 → List (Edit 32) → List (Edit 32) → Except String String) :
    Except String (List String) := do
  let s : Vertex 32 := 0
  let dense := ((List.finRange 32).take 31).flatMap fun i =>
    ((List.finRange 32).take 31).map fun j => (⟨i,j,true⟩ : Edit 32)
  let cuts := ((List.finRange 32).tail.take 29).map fun i => (⟨0,i,false⟩ : Edit 32)
  let star := (List.finRange 32).tail.map fun j => (⟨0,j,true⟩ : Edit 32)
  let visit (edges : List (Edit 32)) := (edges.map fun a => [{a with present:=false},a]).flatten
  let repeated (k : Nat) (as : List (Edit 32)) := (List.replicate k as).flatten
  let rows := visit star
  let front := visit ([⟨0,31,true⟩] : List (Edit 32))
  let rev := star.map flipEdge
  let fan := star.tail.map (fun a => {a with src:=1})
  let hot := repeated 12 fan
  let openFan := visit ([⟨0,1,true⟩] : List (Edit 32))
  let bridge := (⟨0,1,true⟩ : Edit 32)
  let promoted := repeated 21 ([⟨0,1,true⟩] : List (Edit 32))
  return [
    ← run "core" s dense cuts,
    ← run "short" s star rows,
    ← run "rotate" s star (repeated 8 rows),
    ← run "front" s star (repeated 248 front),
    ← run "reversed" s star (repeated 4 rows ++ repeated 124 front),
    ← run "long" s star (repeated 24 rows),
    ← run "incoming" s rev (repeated 8 (visit rev)),
    ← run "occupied" s star (repeated 16 star),
    ← run "promote" s star promoted,
    ← run "switch" s star (promoted ++ repeated 512 [⟨0,31,true⟩]),
    ← run "hot" s (bridge::fan) hot,
    ← run "reads" s (bridge::fan) (hot ++ repeated 248 openFan)]

def report := workloads measure

def display : IO Unit := do
  match report with
  | .error msg => throw (IO.userError msg)
  | .ok lines => for s in lines do IO.println s
end Examples.PromotionWork
