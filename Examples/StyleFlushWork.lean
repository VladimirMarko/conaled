import Examples.StyleRestartCases

/-! Reprice threshold flushes. The journal, tail and other operations
are shared with the sequential reference. Observe attempted writes
before the interruption cut. -/
namespace StyleRepair.Publication.Restart.Grouped
open Durability Durability.Publication Journal Handoff Suffix Evolution

structure Cost where
  batches : Nat := 0
  separateReads : Nat := 0
  separateWrites : Nat := 0
  oldReads : Nat := 0
  writes : Nat := 0
  scratchReads : Nat := 0
  scratchWrites : Nat := 0
  deltaNodes : Nat := 0
  maxScratch : Nat := 0
  deriving Repr, DecidableEq

variable {P : Type}

def price (w : Cost) (d : Directory P) : Cost :=
  let separate := insertCost true {} d.table d.recent
  let temp := insertCost false {} (Search.PositiveTrie.empty none) d.recent.reverse
  let t := d.staged
  { batches := w.batches + 1
    separateReads := w.separateReads + separate.maintenance
    separateWrites := w.separateWrites + separate.paths
    oldReads := w.oldReads + t.reads
    writes := w.writes + t.writes
    scratchReads := w.scratchReads + temp.maintenance
    scratchWrites := w.scratchWrites + temp.paths
    deltaNodes := w.deltaNodes + (Directory.delta d.recent).2.numNodes
    maxScratch := max w.maxScratch temp.paths }

def priceOffer (w : Cost) (period : Nat) (d : Directory P) (e : Record P) :=
  if period ≤ d.recent.length + 1 then price w {d with recent := e :: d.recent} else w

def count (w : Cost) (period : Nat) (i : Image) (s : Owner) (x : Bank.Command) :=
  if Bank.writes (step s (x.action .complete)).1 then
    match select i,x with
    | some (.first d),.offer q _ => priceOffer w period d q
    | some (.last d),.offer q _ => priceOffer w period d (History.evaluate (fun _ => false) q)
    | _, _ => w
  else w

def drain (i : Image) :=
  match select i with
  | some (.first d) => (d.recent.length,price {} d)
  | some (.last d) => (d.recent.length,price {} d)
  | none => (0,{})

def run (period : Nat) (i : Image) (w : Work) (m : Cost) :
    List Action → Option (Work × Cost × Nat × Nat × Nat × Cost)
  | [] => some ({w with maintenance := w.maintenance - m.separateReads + m.oldReads
                        paths := w.paths - m.separateWrites + m.writes},
                  m,retained i,i.disk.pages.next,drain i)
  | a :: as => do
    let s ← reload i.disk
    let (y,j) := send period i a
    guard (y == some (step s a).1)
    run period j (charge w period i s (issue a).1) (count m period i s (issue a).1) as

def trial (period : Nat) (xs : List Action) :=
  run period boot (buildCost {scans := 1} (.first [prior])) {} xs

def showTrial (xs : List Action) : IO Unit := do
  for n in [8,xs.length+1] do
    let some (w,m,k,c,len,s) := trial n xs | throw (IO.userError "owner mismatch")
    let traffic := (w.scans,w.comparisons,w.probes,w.tailReads,w.maintenance,w.paths,w.tails,w.fetches)
    IO.println s!"{n} work {traffic} retained {(k,c)}"
    let counts := (m.batches,m.separateReads,m.separateWrites,m.oldReads,m.writes,
      m.scratchReads,m.scratchWrites,m.deltaNodes,m.maxScratch)
    IO.println s!"flush {counts}"
    IO.println s!"drain {(len,s.oldReads,s.writes,s.scratchReads,s.scratchWrites,s.deltaNodes)}"

end StyleRepair.Publication.Restart.Grouped
