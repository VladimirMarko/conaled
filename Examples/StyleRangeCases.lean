import Examples.StyleRangeWork
import Examples.StyleJoinCases

namespace StyleRepair.TextEdit.Window.RangeEdit
open Incremental.Cursor Weight Local

example (plan : Plan) (ps : List Patch) :
    let s := (ps.foldl (step plan) beginPair).buffer
    Matches s.editor (oracle ps) ∧ focused s = reference (oracle ps) :=
  ⟨(correct plan parsed 4 ps).1,(correct plan parsed 4 ps).2.2⟩

example (ps : List Patch) (p : Patch) :
    let s := ps.foldl (step .shared) (load many 66)
    let w := work .shared s p
    w.copies ≤ 18*rank (rows s) :=
  (bound .shared _ _).2.2

def trial (plan : Plan) (d : Source) (k : Nat) (ps : List Patch) :=
  let start : State × Cost := (load d k,⟨0,0,0⟩)
  let (s,w) := ps.foldl (fun (s,u) p =>
    let t := work plan s p
    (step plan s p, (⟨u.visits+t.visits,u.calls+t.calls,u.copies+t.copies⟩ : Cost))) start
  (s.buffer.revision,s.buffer.status,s.buffer.selected,w)

def compare (d : Source) (k : Nat) (ps : List Patch) :=
  let tests := [Plan.full,.equal,.sides,.shared].map fun plan => trial plan d k ps
  let old := (Balance.trace (.every 8) (loadSource d k) ps).2
  (tests, old.paths, old.copies, old.joins, old.scans, Local.trial d k ps)

def middleRow := change 0 66 1 "S"
def nearby := change 0 66 16 ""

def sample (s : State) (p : Patch) :=
  [Plan.full,.equal,.sides,.shared].map fun a => work a s p

private def small := load ⟨none,List.replicate 8 useX⟩ 16

example :
    work .shared small (change 0 3 14 "") = ⟨7,0,0⟩ ∧
    work .full small (change 0 3 14 "") = ⟨8,6,4⟩ ∧
    work .shared small (change 0 2 1 "S") = ⟨4,3,2⟩ ∧
    work .equal small (change 0 2 1 "S") = ⟨8,6,4⟩ := by
  exact ⟨by decide,by decide,by decide,by decide⟩

example : work .shared accented middle = ⟨2,1,0⟩ ∧
    (step .shared accented middle).buffer.status = .malformed ∧
    work .shared accented replace = ⟨0,0,0⟩ ∧
    work .shared beginPair (change 0 7 0 "") = ⟨0,0,0⟩ ∧
    work .shared beginPair appendUse = ⟨0,0,0⟩ ∧
    work .shared beginPair bindFalse = ⟨2,1,0⟩ ∧
    (step .shared beginPair duplicate).buffer.selected = some 6 := by decide

example :
    let f := small.buffer.file
    let h := small.balanced
    (ends f h .shared 2 2 le_rfl).cost = (ends f h .equal 2 2 le_rfl).cost ∧
      (ends f h .shared 2 3 (by decide)).cost.visits <
        (ends f h .sides 2 3 (by decide)).cost.visits :=
  ⟨(shared_cost ..).trans (equal_cost ..).symm, fewer (by decide) (by decide) (by decide)⟩

-- Endpoints are in different leaves separated by two zero-width records.
-- Both zero-width records lie inside the removed interval.
private def events : List (Nat × List Char) :=
  [(0,['a']),(1,[]),(0,['b']),(0,['b']),(2,['c']),(1,[])]

private def span :=
  takeSpan (build_spec timed events).1 0 2 (by decide) (by decide)

example : span.val.first.tree.items = [(0,['a'])] ∧
    span.val.first.item = (1,[]) ∧ span.val.first.offset = 0 ∧
    span.val.last.item = (2,['c']) ∧ span.val.last.offset = 1 ∧
    span.val.last.tree.items = [(1,[])] := by decide

example : span.val.visits ≤ 2*rank (build timed events).info.count + 1 :=
  (span.property.1.cost (build_spec timed events).1
    (divide _ 0 (by decide)).property.1 (divide _ 2 (by decide)).property.1).1

end StyleRepair.TextEdit.Window.RangeEdit
