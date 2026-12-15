import Examples.StyleJoinWork
import Examples.StyleBalanceCases

namespace StyleRepair.TextEdit.Window.Local
open Incremental.Cursor Weight

example (ps : List Patch) :
    let s := (ps.foldl step (load pair 4)).buffer
    Matches s.editor (oracle ps) ∧ focused s = reference (oracle ps) :=
  ⟨(correct parsed 4 ps).1,(correct parsed 4 ps).2.2⟩

example (ps : List Patch) (p : Patch) :
    let s := ps.foldl step (load many 66)
    focused s.buffer = reference (ps.foldl applyRaw (tag many.encode many 66)) ∧
      Bounded (rows s) (rows (step s p)) (charge s p) :=
  ⟨(correct many_parsed 66 ps).2.2, charge_bound _ _⟩

example (d : Source) (k i : Nat) (ps : List Patch) :
    let s := ps.foldl step (load d k)
    (search s.buffer.file i).2 ≤ 3 * Nat.clog 2 (rows s) + 1 :=
  (search_bound _ _).trans (Nat.add_le_add_right (rank_le _) _)

def beginPair := load pair 4
def accented := step beginPair accent

example : (step accented middle).buffer.editor =
      {accented.buffer.editor with status := .malformed} ∧
    (step accented replace).buffer.status = .stale ∧
    (step (load many 128) eraseBody).buffer.selected = none ∧
    (step beginPair duplicate).buffer.selected = some 6 ∧
    focused (retry.foldl step beginPair).buffer =
      some ⟨5,⟨useX,some (.literal true)⟩,[]⟩ := by decide

private def sum (x y : Charge) : Charge :=
  ⟨x.paths+y.paths,x.splitCalls+y.splitCalls,x.copies+y.copies,
   x.fresh+y.fresh,x.internal+y.internal,x.finalCalls+y.finalCalls,
   x.joins+y.joins,x.roles+y.roles⟩

def trial (d : Source) (k : Nat) (ps : List Patch) :=
  let (s,w) := ps.foldl (fun (s,u) p => (step s p, sum u (charge s p)))
    (load d k, ({} : Charge))
  (s.buffer.revision,s.buffer.status,s.buffer.selected,s.buffer.file.body.val.height,w)

-- An alternative builder. Pair adjacent runs but handle odd carries by
-- the same arbitrary-gap join used for edits. Accumulate all prior work.
private def combineRuns (x y : Result Line Unit) : Result Line Unit :=
  let z := join x.tree y.tree
  ⟨z.tree,x.calls+y.calls+z.calls,x.copies+y.copies+z.copies⟩

private def pairs : List (Result Line Unit) → List (Result Line Unit)
  | x :: y :: rest => combineRuns x y :: pairs rest
  | xs => xs

private def rounds : Nat → List (Result Line Unit) → Result Line Unit
  | _, [] => ⟨.empty,0,0⟩
  | _, [a] => a
  | 0, a :: b :: xs => xs.foldl combineRuns (combineRuns a b)
  | n+1, a :: b :: xs => rounds n (pairs (a :: b :: xs))

def builders (n : Nat) :=
  let xs := List.replicate n useX
  let z := rounds n (xs.map fun x => ⟨Tree.single measure x,0,0⟩)
  let t := consume measure n n xs
  (n,z.tree.items == xs,z.tree.height,z.calls,z.copies,t.tree.height,t.copies)

private def one := Tree.single measure useX
private def two := one.cat one
private def four := one.cat (one.cat two)
private def eight := two.cat (two.cat four)

private def checkJoin (x y : Tree Line Unit) :=
  let z := join x y
  (z.calls,z.copies,z.tree.info.count,z.tree.height)

private def mirrorFour := (two.cat one).cat one
private def mirrorEight := (mirrorFour.cat two).cat two

-- The outer subtree has two leaves, the old inner subtree six and
-- the incoming tree one. The next case uses counts one, three and one.
example (rev : Bool) :
    (Weight.repair rev two (link rev (one.cat two) four)).2 = 2 ∧
    (Weight.repair rev one (link rev (one.cat two) one)).2 = 3 := by
  cases rev <;> decide

example : checkJoin eight one = (4,7,9,5) ∧ checkJoin one mirrorEight = (4,7,9,5) ∧
    checkJoin four one = (2,4,5,4) ∧ checkJoin one mirrorFour = (2,4,5,4) := by decide

example : builders 5 = (5,true,4,5,5,4,4) ∧ builders 9 = (9,true,5,10,10,5,8) :=
  ⟨by decide,by decide⟩

example : charge accented middle = {paths := 4,splitCalls := 2} ∧
    charge accented replace = {} ∧ charge beginPair (change 0 7 0 "") = {} ∧
    charge beginPair (change 0 2 0 "x\nx\nx\nx\n") = ⟨4,2,0,5,4,3,2,3⟩ := by
  exact ⟨by decide,by decide,by decide,by decide⟩

example : charge (load ⟨none,List.replicate 8 useX⟩ 16) (change 0 3 14 "") =
    ⟨8,6,4,1,0,2,0,0⟩ := by decide

example : (join four one).tree.info = four.info.join one.info := by
  have h : Balanced measure one := .single _
  have d : Balanced measure two := .cat h h (by unfold Close; decide)
  have f : Balanced measure four :=
    .cat h (.cat h d (by unfold Close; decide)) (by unfold Close; decide)
  exact (join_spec f h).info f h

-- Ordinary pair rounds leave a four-to-one root on five equal rows.
example : ¬ Balanced measure (Index.build (m := measure) (List.replicate 5 useX)).val := by
  intro h
  obtain ⟨l,r,hf,_,_,_,c⟩ := h.fork false (by decide)
  change some (two.cat two, one) = some (l,r) at hf
  cases hf
  exact (by unfold Close; decide : ¬ Close (two.cat two).info.count one.info.count) c

-- Repeated, zero-width and signalling leaves exercise a noncommutative
-- summary. An exact boundary skips the zero-width leaf but retains it.
private def events : List (Nat × List Char) :=
  [(1,[]),(0,['a']),(2,['b']),(1,[]),(3,['c'])]

example :
    let h := (build_spec timed events).1
    let p := divide h 1 (by decide)
    p.val.toSplit.view = ([(1,[]),(0,['a'])], (2,['b']), 0, [(1,[]),(3,['c'])]) := by
  refine (divide_view (build_spec timed events).1 1 (by decide)).trans ?_
  decide

example :
    let left := build timed events
    let right := Tree.single timed (2,[])
    (join left right).tree.info.reach = 5 ∧ (join right left).tree.info.reach = 7 := by
  have l := (build_spec timed events).1
  have r : Balanced timed (Tree.single timed (2,[])) := .single _
  dsimp only
  rw [(join_spec l r).info l r, (join_spec r l).info r l]
  decide

end StyleRepair.TextEdit.Window.Local
