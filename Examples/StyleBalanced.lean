import Examples.StyleRelativeCases

namespace StyleRepair.TextEdit.Names.Relative
open Incremental.Postings Window Window.Direct

private theorem history_at_sample (env : Scope) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env sample 8)
    let r := as.foldl spec ⟨env,tag source sample 8⟩
    Matches s.source.buffer.editor r.raw ∧
      (render (pair s k).1,render (pair s k).2) = (fresh r k,fresh r k) :=
  balanced_correct parsed env 8 as k

private theorem retained_shape (s : Session) :
    let t := s.cache.ordered.tree
    let xs := s.source.buffer.file.body.rows
    (Support.Overlay.erase t).items = xs.map (fun x => (format.width x,format.key x)) ∧
      (Support.Overlay.erase t).height ≤ 3 * Nat.clog 2 xs.length + 1 ∧
      List.Pairwise (fun a b : WithBot Char => a < b) (Support.info t).keys :=
  ⟨s.cache.ordered_valid.erasure.2,s.cache.ordered_valid.height_le,
    Support.Overlay.Exact.sorted (K := WithBot Char) s.cache.ordered_valid⟩

private theorem join_budget (x y : Session) :
    let w := (Support.Overlay.join increasing x.cache.ordered.tree y.cache.ordered.tree).work
    w.branches ≤ 3*w.calls :=
  (x.cache.ordered_valid.join_budget y.cache.ordered_valid).1

private theorem merge_budget (a b : List Key) :
    (increasing.run a b).2 ≤ a.length + b.length - 1 :=
  Support.KeyMerge.comparisons (K := WithBot Char) a b

private theorem selection :
    let old := start [] ⟨none,['z','a'].map useName⟩ 2
    let new := step old (patch 0 2 1 "x")
    let hidden := step new (.bind 'z' (some false))
    old.source.buffer.selected = some 2 ∧ new.source.buffer.selected = none ∧
      pair new 2 = (some (2,some 'z'),some (2,some 'z')) ∧
      pair hidden 2 = (some (6,some 'a'),some (6,some 'a')) := by
  simp only [pair_eq]
  decide

private def leftCounts (s : Session) : Nat × Nat :=
  let left := match s.source.buffer.file.body.val with
    | .node _ l _ => l.info.count
    | _ => 0
  let first := match s.cache.ordered.tree with
    | .branch _ l _ => (Support.info l).count
    | _ => 0
  (left,first)

private def fourRows := start [] ⟨none,['a','b','c','d'].map useName⟩ 6
private def newRows := step fourRows (patch 0 8 1 "e")

private theorem different_shapes :
    leftCounts fourRows = (2,2) ∧ leftCounts newRows = (2,1) ∧
      pair newRows 6 = (some (6,some 'e'),some (6,some 'e')) := by
  simp only [pair_eq]
  decide

def inspectAt (s : Session) (k : Nat) : IO Unit := do
  unless agrees s k do throw (IO.userError s!"cursor {k}")
  let v := sharedCost s.env s.source.buffer.file.scope k 2
  IO.println s!"{k} {repr (queryWork s k)} {repr (v s.cache.plain.tree,v s.cache.ordered.tree)}"

def inspectRoot (s : Session) : IO Unit := do
  let a := s.cache.plain
  let b := s.cache.ordered
  let size := fun t => (height t,stored t)
  unless size a.tree == size b.tree && {a.work with comparisons := 0} ==
      {b.work with comparisons := 0} do throw (IO.userError "shape or key count")
  IO.println s!"{retained s} {size a.tree} {repr a.work} sorted {b.work.comparisons}"

def series (d : Nat) (rev : Bool) : IO Unit := do
  let is := List.range 512
  let ls := (if rev then is.reverse else is).map fun i => useName (letter (i%d))
  let env := (List.range d).map fun i => (letter i,false)
  let s := start env ⟨none,ls⟩ 2
  let c := letter (if rev then 511%d else 0)
  let t := step s (.bind c none)
  let p := patch 0 2 0 "x:é\n"
  let u := step t p
  unless u.source.buffer.revision == 1 do throw (IO.userError "prepend")
  IO.println s!"{d} reversed {rev}"
  if d == 512 then
    let work := sharedCost t.env t.source.buffer.file.scope 2 2
    let a := work t.cache.plain.tree
    let b := work t.cache.ordered.tree
    let expected := if rev then (1023,349515) else (10,5110)
    unless (a.keys,a.lookups) == (10,5110) && (b.keys,b.lookups) == expected do
      throw (IO.userError "visibility order")
  inspectRoot s
  inspectRoot u
  inspectAt s 2
  inspectAt t 2
  inspectAt t (2 + format.size (ls.take 511))
  inspectAt u 7
  inspectAt (step t (.bind c (some true))) 2
  inspectAt t 2

/-- Replay the recognition window only to charge the other two
relative indexes on these successful edits. -/
private def otherWork (s : Session) (p : Patch) : IO (Branches × Spans × Nat × Nat) := do
  let f := s.source.buffer.file
  let e := p.edit
  let x := Direct.plan f s.source.balanced e.start (e.start+e.count) (Nat.le_add_right ..)
  let z := x.val
  let some d := z.extract e.insert | throw (IO.userError "observer")
  let (a,b) := survivors z.path
  let width := f.body.val.info.width
  let (dup,lookup,_,_,spans) := gapEdits s.cache.directory width a.bytes (width-b.bytes) d.rows
  return (sharedEdit s.cache.shared a b d.rows,spans,dup,lookup)

def repeated (s : Session) (as : List Action) : IO Session := do
  let mut old := s
  let mut a : Support.Overlay.Cost := {}
  let mut b : Support.Overlay.Cost := {}
  let mut plain : Branches := {}
  let mut gaps : Spans := {}
  let mut duplicate := 0
  let mut lookup := 0
  for x in as do
    let t := step old x
    unless t.source.buffer.revision == old.source.buffer.revision + 1 do
      throw (IO.userError "repeat")
    let .edit p := x | throw (IO.userError "expected a patch")
    let (c,d,e,f) ← otherWork old p
    plain := plain.add c
    gaps := gaps.add d
    duplicate := duplicate + e
    lookup := lookup + f
    a := a.add t.cache.plain.work
    b := b.add t.cache.ordered.work
    old := t
  IO.println s!"controls {repr plain} {repr gaps} {duplicate} {lookup}"
  IO.println s!"total {repr a} sorted {b.comparisons}"
  inspectRoot old
  return old

def disjoint : IO Unit := do
  let xs := (List.range 256).map fun i => some (letter (2*i))
  let ys := (List.range 256).map fun i => some (letter (2*i+1))
  let a := control.run xs ys
  let b := increasing.run xs ys
  unless a.2 == 65536 && b.2 == 511 &&
      b.1 == (List.range 512).map (some ∘ letter) do throw (IO.userError "interleave")
  let s := start [] ⟨none,(List.range 512).map (useName ∘ letter)⟩ 2
  let t := step s (patch 0 2 0 "x:α\n")
  unless t.source.buffer.revision == 1 && t.cache.directory.length == 513 do
    throw (IO.userError "new name")
  inspectRoot t
  inspectAt t 2

def removeLast : IO Unit := do
  let s := start [('z',false)] ⟨none,['z','a','z'].map useName⟩ 2
  let t := step s (patch 0 2 4 "")
  let u := step t (patch 1 6 4 "")
  let keys := fun q : Session => (Support.info q.cache.ordered.tree).keys
  unless u.source.buffer.revision == 2 && keys u == [some 'a'] &&
      keys t == [some 'a',some 'z'] && keys s == keys t do
    throw (IO.userError "remaining support")
  for q in [s,t,u] do
    for k in List.range 16 do
      unless agrees q k && agrees (step q (.bind 'z' none)) k do
        throw (IO.userError "retained")

def exercise : IO Unit := do
  removeLast
  disjoint
  for d in [1,32,512] do series d false
  series 512 true
  let is := List.range 64
  let s := start [] ⟨none,List.replicate 512 (useName 'A')⟩ 2
  for atEnd in [false,true] do
    let t ← repeated s (is.map fun i => patch i (if atEnd then 2+4*(512+i) else 2) 0 "x:A\n")
    inspectAt t 2
    inspectAt t 2302
    let hidden := step t (.bind 'A' (some false))
    inspectAt hidden 2
    inspectAt hidden 2302
    inspectAt (step hidden (.bind 'A' none)) 2
  inspectAt s 2046
  let silent := start [] ⟨none,useName 'A' ::
    (List.replicate 510 ⟨.stamp,[]⟩ ++ [useName 'A'])⟩ 2
  let t ← repeated silent (is.map fun i => patch i 7 0 "!")
  inspectAt t 6

end StyleRepair.TextEdit.Names.Relative
