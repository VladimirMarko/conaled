import Examples.StyleWarm
import Examples.StyleRetryWork

/-! Logical costs on valid command histories. Count cold lookups on the
same pre-state. The extra traversals in this observer are off the path. -/
namespace StyleRepair.Publication.Warm
open Durability Durability.Publication Journal Handoff Suffix

structure Work where
  coldScans : Nat := 0
  coldKeys : Nat := 0
  scans : Nat := 0
  listKeys : Nat := 0
  visits : Nat := 0
  localKeys : Nat := 0
  spine : Nat := 0
  builds : Nat := 0
  updates : Nat := 0
  packetRows : Nat := 0
  bindings : Nat := 0
  deriving Repr, DecidableEq

private def nodes {V : Type} : BinaryTree V → Nat
  | .nil => 0
  | .node _ l r => nodes l + nodes r + 1

variable {P : Type}

def retainedRows : Rows P → Nat × Nat
  | .linear j => (j.length,0)
  | .indexed j t => (j.length,nodes t.2)

def retained : Option Cache → Nat × Nat
  | none => (0,0)
  | some (.first j) => retainedRows j
  | some (.last j) => retainedRows j

private def restoreCost (w : Work) (cold : Bool) (j : Rows P) : Work :=
  let n := (retainedRows j).1
  let u := {w with coldScans := w.coldScans + n, scans := w.scans + if cold then n else 0}
  match j with
  | .linear _ => u
  | .indexed rev _ =>
    if cold then
      {u with
        spine := u.spine + n
        builds := u.builds + (rev.map fun e => depth (address e.key)).sum}
    else u

/-- Full-list lookups inside the unmodified packet handlers. Evidence
selection precedes value comparison in the second phase. -/
def searches (last : Bool) : Reply → Nat
  | .decision (.submitted _) => if last then 2 else 1
  | .decision (.refused .content) => if last then 1 else 0
  | _ => 0

private def charge (w : Work) (last : Bool) (j : Rows P) (x : Bank.Command) (y : Reply) : Work :=
  match x with
  | .activate _ =>
    match j with
    | .indexed rev _ => {w with spine := w.spine + rev.length}
    | .linear _ => w
  | .offer q p =>
    let base := Exact.countedFind q.key j.ordered
    let count := searches last y
    let u := {w with
      coldKeys := w.coldKeys + count * base.2
      localKeys := w.localKeys + if base.1.isSome then count else 0
      packetRows := w.packetRows + p.rows.length
      bindings := w.bindings + (Shared.metadata q.payload p).2}
    match j with
    | .linear h =>
      {u with listKeys := u.listKeys + base.2
              spine := u.spine + if Bank.writes y then h.length + 1 else 0}
    | .indexed _ t =>
      let k := address q.key
      {u with visits := u.visits + (probe t.1 k t.2).2
              spine := u.spine + if Bank.writes y then 1 else 0
              updates := u.updates + if Bank.writes y then depth k else 0}

def measure (m : Mode) (d : Session) (w : Work) : List Action → Work × Nat × Nat
  | [] => (w,retained d.cache)
  | a :: as =>
    let u := send m d a
    match ready m d, u.1 with
    | some (.first j), some y =>
      measure m u.2 (charge (restoreCost w d.cache.isNone j) false j (issue a).1 y) as
    | some (.last j), some y =>
      measure m u.2 (charge (restoreCost w d.cache.isNone j) true j (issue a).1 y) as
    | _,_ => (w,retained d.cache)

end StyleRepair.Publication.Warm
