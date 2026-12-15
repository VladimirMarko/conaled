import Examples.StyleAppend
import Examples.StyleHandoffCases

namespace StyleRepair.Publication.Suffix
open Durability Durability.Publication Evolution Handoff

def start := initial (.first [prior])
def offerOld (c : Cut) : Action := .offer (Handoff.request c)
def activate (c : Cut) : Action := .activate job c
def old := (send start (offerOld .beforeAck)).2
def stopped := (send old (activate .beforeCommit)).2
def switched := (send stopped (activate .beforeAck)).2

example (xs : List Action) :
    let t := Handoff.run spec (.first [saved prior]) xs
    ∃ u, replay start xs = some (t.1,u) ∧ ∀ k, read u k = some (inspectFull t.2 k) :=
  correct (initial_holds _) (.first [saved prior]) xs

def boundary (d : Disk) :=
  (d.phase,d.pages.root.checkpoint,d.pages.root.tail,d.pages.count,d.pages.next)

example : boundary (send start (offerOld .beforeCommit)).2 = (false,some 1,none,1,3) ∧
    boundary old = (false,some 1,some 2,2,3) ∧
    boundary stopped = (false,some 1,some 2,2,6) ∧
    boundary switched = (true,some 8,none,2,9) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

example : (send stopped (activate .complete)).1 = some .switched ∧
    (send switched (activate .complete)).1 = some .already ∧
    (send switched (offerOld .complete)).1 = some (.decision (.submitted .replayed)) ∧
    (send switched (.offer ⟨fresh,Remote.oldPacket,.complete⟩)).1 =
      some (.decision (.refused .content)) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

-- Supplying a stale volatile owner violates the premise of Holds.dispatch.
private def staleOwner := dispatch switched (.first [prior]) (.activate job) .complete

example : staleOwner.1 = .switched ∧ read staleOwner.2 newUse.key = some none ∧
    read (send switched (activate .complete)).2 newUse.key ≠ some none := by
  exact ⟨by decide,by decide,by decide⟩

example : (replay start program).map Prod.fst = some Handoff.trace.1 := by decide

-- Both checkpoints store the same prefix. The linked node was written
-- for the newer checkpoint. A length and phase check alone misses this.
def again := save start.pages (.first [prior])
def extended := (send again (offerOld .complete)).2
def mixedRoot : Disk :=
  {extended with pages := {extended.pages with root :=
    {extended.pages.root with checkpoint := start.pages.root.checkpoint}}}

example : boundary extended = (false,some 3,some 4,2,5) ∧
    boundary mixedRoot = (false,some 1,some 4,2,5) ∧
    mixedRoot.pages.read.isSome ∧ (reload mixedRoot).isNone ∧
    (send mixedRoot (activate .complete)).1 = none := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

def occupied (d : Disk) :=
  (List.range d.pages.next).countP fun i => (d.pages.disk i).isSome

def linked (d : Disk) :=
  (Store.walk d.pages.disk d.pages.count d.pages.root.tail []).map List.length

example : occupied switched = 9 ∧ occupied (consolidate switched) = 3 ∧
    boundary (consolidate switched) = (true,some 11,none,2,12) ∧
    (send (consolidate switched) (offerOld .complete)).1 =
      some (.decision (.submitted .replayed)) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

def released := retire switched stopped.pages.next

example : occupied released = 3 ∧ boundary released = boundary switched ∧
    (send released (offerOld .complete)).1 = some (.decision (.submitted .replayed)) ∧
    (reload (retire stopped old.pages.next)).isNone := by
  exact ⟨by decide,by decide,by decide,by decide⟩

-- All commands in the comparison run to completion. Generate distinct
-- fresh keys around the same prepared activation.
def commands (n : Nat) : List Action :=
  let first := (List.range n).map fun i =>
    Action.offer ⟨⟨8,i,after⟩,Remote.oldPacket,.complete⟩
  let last := (List.range n).map fun i =>
    Action.offer ⟨⟨9,i,after⟩,Remote.offer after,.complete⟩
  first ++ activate .complete :: last

structure Costs where
  records : Nat := 0
  indexes : Nat := 0
  addresses : Nat := 0
  scans : Nat := 0
  peak : Nat := 0
  deriving Repr, DecidableEq

def historyCost (early : Bool) (period base : Nat) (d : Disk) (w : Costs) : List Action → Disk × Costs
  | [] => (d,w)
  | a :: as =>
    let u := (send d a).2
    let idx := if u.pages.root.checkpoint = d.pages.root.checkpoint then 0 else 1
    let count := u.pages.count
    let kept := if early && idx == 1 then retire u d.pages.next else u
    let checkpointSize := if idx == 1 then count else base
    let reset := period > 0 && count - checkpointSize == period
    let extra := if reset then count else 0
    let sweep := if reset then 1 else 0
    let cost : Costs :=
      ⟨w.records + (u.pages.next - d.pages.next - idx) + extra,
       w.indexes + idx + sweep, w.addresses + idx * count + extra,
       w.scans + d.pages.count + extra, max w.peak (occupied u + extra + sweep)⟩
    historyCost early period (if reset then count else checkpointSize)
      (if reset then consolidate kept else kept) cost as

def trial (n period : Nat) (early : Bool) :=
  let (d,w) := historyCost early period 1 start {} (commands n)
  (w,d.pages.count,linked d,occupied d,d.pages.next)

def bankCost (d : Bank.Disk) (writes scans : Nat) : List Action → Nat × Nat × Nat
  | [] => (writes,scans,(d.cells true).items.length + (d.cells false).items.length)
  | a :: as =>
    let x : Bank.Request := ((issue a).1,.finish)
    let records := (Bank.operations d x).countP fun op =>
      match op with
      | .writeRecord .. => true
      | _ => false
    bankCost (Bank.send d x).2 (writes+records) (scans+d.root.items.length) as

def compare (n : Nat) :=
  (n,trial n 0 false,trial n 0 true,trial n 4 false,bankCost (Bank.start (.first [prior])) 0 0 (commands n))

example : trial 1 0 false = (⟨4,1,2,5,7⟩,3,some 1,7,7) ∧
    trial 1 0 true = (⟨4,1,2,5,6⟩,3,some 1,4,7) ∧
    trial 1 1 false = (⟨9,3,7,10,11⟩,3,some 0,4,14) ∧
    bankCost (Bank.start (.first [prior])) 0 0 (commands 1) = (7,5,5) := by
  exact ⟨by decide,by decide,by decide,by decide⟩

example : (replay start program).bind (fun t => read t.2 newUse.key) =
      some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    (replay start program).bind (fun t => read t.2 fresh.key) =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) :=
  ⟨by decide,by decide⟩

end StyleRepair.Publication.Suffix
