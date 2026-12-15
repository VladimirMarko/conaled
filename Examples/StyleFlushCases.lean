import Examples.StyleFlushWork

namespace StyleRepair.Publication.Restart.Grouped
open Durability Durability.Publication Journal Handoff Suffix Evolution
open Search.PositiveTrie.SparseMap

private theorem default_and_vacancy : (stage (some true) .nil (.node (some false) .nil .nil)).writes = 0 ∧
    (stage (some true) (.node none .nil .nil) (.node (some false) .nil .nil)).writes = 1 :=
  by decide

def batch {A : Type} (old xs : List (Record A)) : Directory A := ⟨make old,xs.reverse⟩

private theorem layered_lookup {A : Type} (old xs : List (Record A)) (k : Key) :
    let d := batch old xs
    Search.PositiveTrie.lookup (address k) d.flush.table = Durability.Publication.lookup k (old ++ xs) := by
  intro d
  rw [d.materialize,d.layered_eq]
  exact Directory.agrees_batch old xs k

private theorem earliest_record : (batch [] [newUse,conflict]).flush.find newUse.key = some newUse ∧
    (batch [conflict] [newUse,newUse]).flush.find newUse.key = some conflict ∧
    (batch [conflict] [newUse,newUse]).staged.writes = 0 ∧
    (batch [] [conflict,newUse]).flush.find newUse.key = some conflict := by decide

private theorem historical_flag :
    let x := History.evaluate (fun _ => true) newUse
    let y := History.evaluate (fun _ => false) newUse
    x ≠ y ∧ (batch [] [x,y]).flush.find newUse.key = some x ∧
      (batch [y] [x,x]).flush.find newUse.key = some y := by decide

-- A two-layer hit at address 12 reads one base node and four batch
-- nodes. The same request on the materialized tree reads four.
private theorem overlay_reads :
    let base : List (Record Program) := [⟨0,0,before⟩]
    let d := batch base [⟨2,1,after⟩,⟨2,3,after⟩]
    let u := Directory.delta d.recent
    let k := address (2,3)
    (probe d.table.1 k d.table.2).1 = none ∧
    (probe d.table.1 k d.table.2).2 = 1 ∧ (probe u.1 k u.2).2 = 4 ∧
    (probe d.flush.table.1 k d.flush.table.2).2 = 4 ∧
    d.staged.reads = 1 ∧ d.staged.writes = 5 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

def sample (ks : List Key) : List (Record Program) :=
  ks.map fun z => ⟨z.1,z.2,after⟩

def dense := sample [(6,11),(11,11),(12,3),(6,13),(13,9),(11,14),(14,13),(14,15)]
def dispersed := sample [(6,11),(7,11),(8,11),(9,11),(10,11),(11,0),(11,1),(11,2)]

private theorem path_prices : price {} (batch [] dense) = ⟨1,90,64,0,19,45,64,19,64⟩ ∧
    price {} (batch [] dispersed) = ⟨1,34,64,0,47,17,64,47,64⟩ :=
  ⟨by decide,by decide⟩

theorem bounded {A : Type} (old xs : List (Record A)) :
    let d := batch old xs
    (price {} d).oldReads ≤ (make xs).2.numNodes ∧
    (price {} d).writes ≤ (make xs).2.numNodes := by
  have h := (batch old xs).staged_bound
  rw [Directory.delta_eq] at h
  simpa only [batch,List.reverse_reverse,price,Nat.zero_add] using h

def eighth (c : Cut) : Action := .offer ⟨⟨8,7,after⟩,Remote.oldPacket,c⟩
def seven := (runAll 8 boot (Warm.interruptions 7)).2
def eighthCut (c : Cut) := send 8 seven (eighth c)

private theorem interrupted_flush :
    let a := eighthCut .beforeCommit
    let b := eighthCut .beforeAck
    a.1 = b.1 ∧ (drain seven).1 = 7 ∧ (drain a.2).1 = 7 ∧ (drain b.2).1 = 0 ∧
    read seven (8,7) = some none ∧ read a.2 (8,7) = some none ∧
    read b.2 (8,7) ≠ some none ∧
    seven.disk.pages.next < a.2.disk.pages.next ∧ a.2.disk.pages.next = b.2.disk.pages.next ∧
    (send 8 a.2 (eighth .complete)).1 = some (.decision (.submitted .published)) ∧
    (send 8 b.2 (eighth .complete)).1 = some (.decision (.submitted .replayed)) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide⟩

private theorem retry_suffix (c : Cut) (xs : List Action) :
    let ys := Warm.interruptions 7 ++ (eighth c :: eighth .complete :: xs)
    let u := runAll 8 boot ys
    let t := Handoff.run spec (.first [saved prior]) ys
    u.1 = t.1.map some ∧ ∀ k, read u.2 k = some (inspectFull t.2 k) :=
  Restart.correct (valid_rebuild (initial_holds _)) (.first [saved prior]) 8 _

def switchedAgain := Handoff.program ++
  [.offer ⟨⟨7,4,after⟩,Remote.offer after,.complete⟩]

private theorem activated_flush :
    let v := (runAll 2 boot switchedAgain).2
    (drain v).1 = 0 ∧
    read v newUse.key = some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    read v fresh.key = some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) ∧
    read v (7,4) = read v fresh.key := by
  exact ⟨by decide,by decide,by decide,by decide⟩

end StyleRepair.Publication.Restart.Grouped
