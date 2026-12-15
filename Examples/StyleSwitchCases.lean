import Examples.StyleSwitch
import Examples.StyleEvidenceCases

namespace StyleRepair.Publication.Switch
open Durability Durability.Publication Evolution Evidence

def later : Record Program := ⟨7,4,after⟩
def records : Exact.Journal :=
  [prior,newUse,⟨7,2,before⟩,⟨7,3,before⟩,later,⟨7,5,before⟩]

def trials (h : Book) := [newUse,later].map fun q =>
  (Remote.spec h q Remote.oldPacket .complete).1

example : Unique records := by unfold Unique; decide

example : (List.range 7).map (rank records) = [0,0,1,1,1,2,2] ∧
    observe (switched records 2) = observe (switched records 4) :=
  ⟨by decide, (observe_cut_iff (j := records) (by unfold Unique; decide) 2 4).mpr (by decide)⟩

example : trials (full records [false,true]) =
      [.refused .content, .submitted .replayed] ∧
    trials (full records [false,true]) ∉ (List.range 7).map (trials ∘ switched records) := by
  decide

-- These data suffice even after the first-match resolver has gone.
def guide : Flags :=
  [⟨7,0,before,false⟩, ⟨7,1,after,true⟩, ⟨7,2,before,false⟩,
   ⟨7,3,before,false⟩, ⟨7,4,after,true⟩, ⟨7,5,before,false⟩]

def nextKey : Record Program := ⟨7,6,after⟩
def attempts : List Exact.Attempt := Remote.offers.take 6 ++
  [⟨later,Remote.oldPacket,.complete⟩, ⟨nextKey,Remote.offer after,.beforeCommit⟩,
   ⟨nextKey,Remote.offer after,.beforeAck⟩, ⟨nextKey,Remote.offer after,.complete⟩]

def run := Exact.runAll (deliver recover false) (reconstruct guide 1) attempts

private theorem inputs : guide = align records ∧ rank records 3 = 1 := by decide

example : Exact.runAll Remote.spec (switched records 3) attempts =
    (run.1, run.2.map (Evidence.decode recover)) := by
  simpa only [← inputs.1, inputs.2, run] using recovery records 3 attempts

example (k : Nat × Nat) : read recover run.2 k =
    display (Exact.runAll Remote.spec (switched records 3) attempts).2 k := by
  simpa only [← inputs.1, inputs.2, run] using reads records 3 attempts k

example : run.1 = [.submitted .replayed, .refused .metadata, .refused .content, .refused .content,
      .refused .content, .submitted .conflict, .refused .content, .submitted .interrupted,
      .submitted .interrupted, .submitted .replayed] ∧
    run.2.map History.request = records ++ [nextKey] := by decide

example : read recover run.2 newUse.key =
      some ([some .readStyle, some (.literal false)], [(0, .oldSpelling)]) ∧
    read recover run.2 nextKey.key =
      some ([some .readStyle, some (.literal true)], [(0, .oldSpelling)]) := by decide

-- Shift the first marker one place, leaving the captures and count fixed.
def misplaced : Flags :=
  [⟨7,0,before,true⟩, ⟨7,1,after,false⟩] ++ guide.drop 2

def retry (a : Flags) :=
  (deliver recover false (reconstruct a 1) newUse Remote.oldPacket .complete).1

example : misplaced.map History.request = records ∧
    misplaced.countP (fun e => e.payload.2) = 2 ∧
    retry guide = .submitted .replayed ∧ retry misplaced = .refused .content := by decide

def costs :=
  ((records.map fun q => (check q.payload).2).sum,
   [newUse,later,nextKey].map fun q => (Exact.countedFind q.key guide).2,
   (Remote.shared after).2, (switched records 3 |>.map fun e => e.payload.2.length).sum)

example : costs = (6, [2, 5, 6], 2, 8) := by decide

end StyleRepair.Publication.Switch
