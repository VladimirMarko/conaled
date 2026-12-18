import Applications.Incremental.Reach.Insertion
import Applications.Incremental.Reach.Shortcut
import Examples.ReachWork

/-! Insertion probes and a mixed-history deletion shortcut. -/
namespace Examples.ReachRetention
open Incremental Incremental.Reach Dijkstra.Store Reachability ReachWork
variable {n : Nat}

private def extra := install cycle ⟨0,2,true⟩

private theorem same_insertions :
    Future.answers Insertion.add (paths 0) (edges cycle) =
      Future.answers Insertion.add (paths 0) (edges extra) :=
  (Insertion.none_iff _ _ _).mp (by decide +kernel)

private theorem cut_separates :
    (Shortcut.ops 0).observe ((Shortcut.ops 0).replay ((Shortcut.ops 0).init cycle) [cutEntry]) =
      rootOnly ∧ (restart 0 (install extra cutEntry)).answer = full ∧ full ≠ rootOnly := by
  rw [Shortcut.replay]
  change (restart 0 (install cycle cutEntry)).answer = rootOnly ∧ _
  decide +kernel

private theorem missing_row :
    let g := install (empty 3) ⟨2,1,true⟩
    (restart 0 g).answer = (restart 0 (empty 3)).answer ∧
    paths 0 (Insertion.add (edges g) (0,2)) ≠
      paths 0 (Insertion.add (edges (empty 3)) (0,2)) := by
  exact ⟨by decide +kernel, Insertion.witness (by decide +kernel)⟩

/-- A single edge becomes usable from two units of capacity. -/
private def enabled (k : Nat) := decide (2 ≤ k)

private theorem increments :
    Future.answers (fun _ x : Nat => x) enabled 0 =
      Future.answers (fun _ x : Nat => x) enabled 1 ∧
    enabled (0+1) ≠ enabled (1+1) := by
  refine ⟨?_,by decide⟩
  funext ds
  cases ds <;> rfl

/-- Retrospective logical charges. The observed replies use the actual
shortcut transition. The independent oracle and accounting are off path. -/
def compareRuns (label : String) (s : Vertex n) (base ds : List (Edit n)) :
    Except String String := do
  let (g,i,j) := directory (empty n) base
  let (_,k,l) := directory g ds
  let build := n + 2*base.length + i + j
  let writes := 2*ds.length + k + l
  let delivery := 2*n*(ds.length+1)
  let (xs,_) := execute .bottom s g ds
  let (ys,f) := execute .rebuild s g ds
  let (us,t) := execute .localStack s g ds
  let op := Shortcut.ops s
  let mut z := op.init g
  let mut out := [z.seen]
  let mut c := charge {} (Strategy.rebuild.start s g) 1 true
  let mut reads := 0
  let mut scans := 0
  let mut hits := 0
  let mut flips := 0
  let mut trace := []
  let mut clean := g
  for a in ds do
    clean := install clean a
    let row := lookup clean s
    let live := lookup z.seen a.src
    let yes := Shortcut.keep s clean z.seen a
    let reset := !a.present && !yes
    if !a.present then
      reads := reads+1
      if live then
        reads := reads+1
        scans := scans + min (row.idxOf a.dst + 1) row.length
      if yes then hits := hits+1
    let seedTests := if a.present then 1+live.toNat else reset.toNat
    let r := Shortcut.advance s clean z.seen a
    c := charge c r seedTests reset
    let (next,reply) := op.repair z a
    let fresh := (restart s clean).answer
    unless next.graph == clean && next.seen == fresh && (show Marks n from reply) == fresh && r.answer == fresh do
      throw label
    let delta := ((List.finRange n).filter fun v =>
      lookup z.seen v != lookup fresh v).length
    flips := flips+delta
    trace := (if reset then 2 else if yes then 1 else 0) :: trace
    out := fresh :: out
    z := next
  unless xs == out && ys == out && us == out do throw label
  let common := build + writes + delivery
  let prices := [common + work n f, common + work n t, common + work n c + reads + scans]
  return s!"{label} {[build,writes,delivery,flips]} {[reads,scans,hits,c.clears,c.active,c.edges,c.seeds]} {trace.reverse} {prices}"

def report : Except String (List String) := do
  let base : List (Edit 3) := [⟨0,1,true⟩,⟨1,2,true⟩,⟨2,1,true⟩]
  let fan : List (Edit 16) := (List.finRange 16).tail.map fun i => ⟨0,i,true⟩
  let cross : List (Edit 16) := (List.finRange 16).drop 2 |>.map fun i => ⟨1,i,true⟩
  let erase (a : Edit 16) := { a with present := false }
  return [
    ← compareRuns "cycle" 0 base [cutEntry,⟨2,1,false⟩,⟨0,1,true⟩,⟨2,1,true⟩,⟨2,1,false⟩],
    ← compareRuns "fan" 0 (fan ++ cross) (cross.map erase),
    ← compareRuns "decline" 0 fan (fan.map erase),
    ← compareRuns "indirect" 0 (fan.take 7 ++ cross.drop 6) ((cross.drop 6).map erase),
    ← compareRuns "bridge" 0 (chain 16).tail [⟨0,1,true⟩,⟨0,1,true⟩,⟨0,1,false⟩]]

end Examples.ReachRetention
