import Examples.StyleDirectWork
import Examples.StyleRangeCases

namespace StyleRepair.TextEdit.Window.Direct
open Incremental.Cursor Weight Local

example (ps : List Patch) (p : Patch) :
    let s := ps.foldl step (load many 66)
    focused s.buffer = reference (ps.foldl applyRaw (tag many.encode many 66)) ∧
      Bounds (rows s) (rows (step s p)) (work s p) :=
  ⟨(correct many_parsed 66 ps).2.2,bound _ _⟩

private def sum (a b : Work) : Work :=
  ⟨a.visits+b.visits,a.frames+b.frames,a.fresh+b.fresh,a.internal+b.internal,
   a.calls+b.calls,a.copies+b.copies,a.roles+b.roles⟩

def trial (d : Source) (k : Nat) (ps : List Patch) :=
  let (s,w) := ps.foldl (fun (s,u) p => (step s p, sum u (work s p)))
    (load d k, ({} : Work))
  (s.buffer.revision,s.buffer.status,s.buffer.selected,s.buffer.file.body.val.height,w)

def compare (d : Source) (k : Nat) (ps : List Patch) :=
  let (_,_,_,a) := RangeEdit.trial .shared d k ps
  let (_,_,_,_,b) := Local.trial d k ps
  let c := (Balance.trace (.every 8) (loadSource d k) ps).2
  (trial d k ps,(a.visits,a.calls+b.finalCalls,a.copies+b.internal+b.joins,b.roles),
    (c.paths,c.copies+c.joins,c.scans,c.roles))

def insertRow := change 0 66 0 "x\n"
def rejected := change 0 66 1 "?"

def later (i : Nat) :=
  let p := change 1 i 1 "S"
  let s := load many 66
  (work (step s insertRow) p, RangeEdit.work .shared (Local.step s insertRow) p)

private def small := load ⟨none,List.replicate 8 useX⟩ 16
private def here := collectRange small.balanced 4 5 (by decide) (by decide)

example (x : Line) :
    let p := here.val.path
    plug p (build measure [x]) = ⟨plain (Tree.single measure x) p,3,3⟩ := by
  have focus := here.property.focus (by decide)
  exact (focus.singleton x).2

example : work accented middle = {visits := 2,frames := 1} ∧
    (step accented middle).buffer.editor = {accented.buffer.editor with status := .malformed} ∧
    work accented replace = {} ∧ (step accented replace).buffer.status = .stale ∧
    work beginPair (change 0 7 0 "") = {} ∧ (step beginPair duplicate).buffer.selected = some 6 ∧
    work beginPair appendUse = ⟨0,1,1,0,1,1,3⟩ ∧
    work beginPair bindFalse = ⟨2,1,1,0,1,1,2⟩ := by decide

example : work small (change 0 3 14 "") = ⟨7,0,1,0,0,0,0⟩ ∧
    work small (change 0 2 1 "?") = {visits := 4,frames := 3} ∧
    work small (change 0 6 1 "S") = ⟨4,3,1,0,3,3,4⟩ := by
  exact ⟨by decide,by decide,by decide⟩

example : (later 66).1.visits = 8 ∧ (later 66).2.visits = 7 := by
  exact ⟨by decide,by decide⟩

def grow (n : Nat) :=
  let d : Source := ⟨none,List.replicate n useX⟩
  let p := change 0 2 0 (String.join (List.replicate n "x\n"))
  let s := load d 2
  let u := work s p
  let a := RangeEdit.work .shared s p
  let b := Local.charge s p
  (n,u.frames,u.calls,u.copies,a.calls+b.finalCalls,a.copies+b.joins)

end StyleRepair.TextEdit.Window.Direct
