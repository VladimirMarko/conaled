import Examples.StyleRestart
import Examples.StyleWarmWork

/-! Sequential staging costs on valid roots. Use the structural equality
`Directory.flush_eq` to price the older staging policy. Observe the complete command even
for an interrupted publication. The observer's own reloads are free. -/
namespace StyleRepair.Publication.Restart
open Durability Durability.Publication Journal Handoff Suffix

structure Work where
  scans : Nat := 0
  comparisons : Nat := 0
  probes : Nat := 0
  tailReads : Nat := 0
  maintenance : Nat := 0
  paths : Nat := 0
  tails : Nat := 0
  fetches : Nat := 0
  deriving Repr, DecidableEq

variable {P : Type}

private def nodes {V : Type} : BinaryTree V → Nat
  | .nil => 0
  | .node _ l r => 1 + nodes l + nodes r

def size (d : Directory P) := nodes d.table.2 + d.recent.length

def retained (i : Image) :=
  match select i with
  | none => 0
  | some (.first d) => size d
  | some (.last d) => size d

/-- Load overwrites in reverse order. Flush first tests for an earlier
entry, then descends again for an insertion on a miss. -/
def insertCost (check : Bool) (w : Work) (t : Index P) (xs : List (Record P)) : Work :=
  let stepCost := fun (u : Index P × Work) (e : Record P) =>
    let k := address e.key
    let (hit,n) := probe u.1.1 k u.1.2
    if check && hit.isSome then
      (u.1,{u.2 with maintenance := u.2.maintenance + n})
    else
      (put e u.1,{u.2 with maintenance := u.2.maintenance + (if check then 2*n else n)
                           paths := u.2.paths + depth k})
  (xs.reverse.foldl stepCost (t,w)).2

def buildCost (w : Work) : Owner → Work
  | .first xs => insertCost false w (Search.PositiveTrie.empty none) xs
  | .last xs => insertCost false w (Search.PositiveTrie.empty none) xs

def offerCost (w : Work) (period : Nat) (d : Directory P) (e : Record P)
    (write : Bool) (searches : Nat) : Work :=
  let (hit,n) := probe d.table.1 (address e.key) d.table.2
  let tail := if hit.isSome then 0 else d.recent.length
  let localKeys := if (d.find e.key).isSome then searches else 0
  let tests := if hit.isSome then 0 else (Exact.countedFind e.key d.recent.reverse).2
  -- Fetch a record once for a trie hit or once per tested tail key.
  let u := {w with probes := w.probes + n, comparisons := w.comparisons + tests + localKeys
                   tailReads := w.tailReads + tail
                   fetches := w.fetches + if hit.isSome then 1 else tests}
  if write then
    let t := {u with tailReads := u.tailReads + d.recent.length}
    if period ≤ d.recent.length + 1 then
      -- No sharing between offer lookup and flush. The incoming record is local.
      let f := {t with tailReads := t.tailReads + d.recent.length
                       fetches := t.fetches + d.recent.length}
      insertCost true f d.table (e :: d.recent)
    else {t with tails := t.tails + 1}
  else u

private def reloadCost (w : Work) (n : Nat) := {w with scans := w.scans + n}

def charge (w : Work) (period : Nat) (i : Image) (s : Owner) (x : Bank.Command) : Work :=
  let u := step s (x.action .complete)
  let write := Bank.writes u.1
  let searches := Warm.searches i.disk.phase u.1
  let cold := reloadCost w i.disk.pages.count
  match select i, x with
  | none, .activate _ => cold
  | none, .offer q _ =>
    let n := match s with
      | .first j => (Exact.countedFind q.key j).2
      | .last j => (Exact.countedFind q.key j).2
    {cold with comparisons := cold.comparisons + searches * n}
  | some _, .activate _ => if write then buildCost cold u.2 else cold
  | some (.first d), .offer q _ => offerCost w period d q write searches
  | some (.last d), .offer q _ =>
    offerCost w period d (History.evaluate (fun _ => false) q) write searches

def measure (period : Nat) (i : Image) (w : Work) : List Action → Option (Work × Nat × Nat)
  | [] => some (w,retained i,i.disk.pages.next)
  | a :: as => do
    let s ← reload i.disk
    let (y,j) := send period i a
    guard (y == some (step s a).1)
    measure period j (charge w period i s (issue a).1) as

end StyleRepair.Publication.Restart
