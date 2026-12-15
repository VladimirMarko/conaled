import Examples.StyleGroup
import Examples.StyleDirectCases

namespace StyleRepair.TextEdit.Window.Group
open Incremental.Cursor Weight Local Direct

example (xs : List Patch) (p : Patch) :
    let s := xs.foldl adaptive.step (load many 66)
    focused s.buffer = reference (xs.foldl applyRaw (tag many.encode many 66)) ∧
      (adaptive.work s p).copies ≤ 3 * (4*(rank (rows s)+1) + 4 +
        4 * rank (rows (adaptive.step s p))) :=
  ⟨(adaptive.correct many_parsed 66 xs).2.2,
    (adaptive.bound _ _).copies.trans (Nat.mul_le_mul_left _ (calls _ _))⟩

private def small := load ⟨none,List.replicate 8 useX⟩ 16
private def site := Direct.plan small.buffer.file small.balanced 6 7 (by decide)

example (x : Line) :
    adaptive.run site.val [x] = ⟨plain (Tree.single measure x) site.val.path,3,3⟩ := by
  obtain ⟨t,h⟩ := site.property.focus (by decide)
  exact singleton (z := site.val) (by decide) h x

example : adaptive.work small (change 0 6 1 "S") = ⟨4,3,1,0,3,3,4⟩ ∧
    adaptive.work small (change 0 2 1 "?") = {visits := 4,frames := 3} ∧
    adaptive.work accented middle = {visits := 2,frames := 1} ∧
    adaptive.work accented replace = {} ∧
    (adaptive.step beginPair duplicate).buffer.selected = some 6 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

def trial (u : Method) (d : Source) (k : Nat) (ps : List Patch) :=
  let (s,ws) := ps.foldl (fun (s,ws) p => (u.step s p,u.work s p :: ws))
    (load d k, ([] : List Direct.Work))
  let total (f : Direct.Work → Nat) := (ws.map f).sum
  (s.buffer.revision,s.buffer.status,s.buffer.selected,s.buffer.file.body.val.height,
    total Direct.Work.visits,total Direct.Work.frames,(ws.map Direct.Work.frames).max?,total Direct.Work.calls,
    total Direct.Work.fresh,total Direct.Work.internal,total Direct.Work.copies,total Direct.Work.roles)

def compare (d : Source) (k : Nat) (ps : List Patch) :=
  [Direct.direct,always,adaptive].map fun u => trial u d k ps

def insert (i n : Nat) := change 0 i 0 (String.join (List.replicate n "x\n"))

def gap (n i : Nat) :=
  let s := load ⟨none,List.replicate n useX⟩ 2
  let p := insert i n
  let a := Direct.direct.work s p
  let b := adaptive.work s p
  let c := RangeEdit.work .shared s p
  let d := Local.charge s p
  (n,i,a.frames,a.calls,a.copies,b.calls,b.copies,c.calls+d.finalCalls,c.copies+d.joins)

example : gap 8 2 = (8,2,3,6,6,5,3,5,3) ∧ gap 8 10 = (8,10,3,6,6,6,4,6,4) :=
  ⟨rfl,rfl⟩

end StyleRepair.TextEdit.Window.Group
