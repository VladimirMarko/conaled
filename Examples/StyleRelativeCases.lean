import Examples.StyleRelativeWork
import Examples.StyleNameCases

namespace StyleRepair.TextEdit.Names.Relative
open Incremental.Postings

private theorem agreement (env : Scope) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env sample 8)
    let r := as.foldl spec ⟨env,tag source sample 8⟩
    Matches s.source.buffer.editor r.raw ∧
      answers s k = (fresh r k,fresh r k,fresh r k) :=
  correct parsed env 8 as k

private def splitLine : Source := ⟨none,[⟨.stamp,[]⟩,⟨.upper,[]⟩,useName 'A']⟩
private def old := start [] splitLine 4
private def joined := step old (patch 0 3 1 "")
private def restored := step joined (patch 1 3 0 "\n")

private theorem lost_selection :
    old.source.buffer.selected = some 4 ∧ joined.source.buffer.selected = none ∧
    restored.source.buffer.selected = none ∧
    (answers joined 0).1 = some (5,.unbound) ∧
    (answers restored 0).2.1 = some (4,.oldSpelling) ∧
    answers old 0 = answers restored 0 := by decide

private def hidden := start [('a',false)] ⟨none,['a','b','a'].map useName⟩ 10
private def shift := step hidden (patch 0 8 1 "é")
private def exposed := step shift (.bind 'a' none)

private theorem endpoints :
    shift.source.buffer.selected = some 11 ∧
    (answers exposed 10).1 = some (11,.unbound) ∧
    (answers exposed 10).2.1 = some (11,.unbound) ∧
    (step shift (patch 1 9 0 "")).source.buffer.status = .malformed ∧
    (step shift (patch 0 8 2 "a")).source.buffer.status = .stale ∧
    answers (step hidden (patch 0 8 1 "a")) 0 = (none,none,none) := by decide

def agrees (s : Session) (k : Nat) : Bool :=
  let f := s.source.buffer.file
  let r := scan k (enabled s.env f.scope) format 2 f.body.rows
  let a := render r
  pair s k == (r,r) && answers s k == (a,a,a)

def compareHistory (text : String) (k : Nat) (xs : List Action) : IO Unit := do
  let bs := bytes text
  let some d := recognize bs | throw (IO.userError "source")
  for n in List.range (xs.length+1) do
    let as := xs.take n
    let r := as.foldl spec ⟨[],tag bs d k⟩
    let t := as.foldl Names.step (Names.start [] d k)
    let u := as.foldl step (start [] d k)
    unless u.source.buffer.editor == t.doc && u.env == r.env &&
        (List.range (r.raw.data.length+2)).all (fun i =>
          let a := fresh r i
          agrees u i && Names.next t i == a && answers u i == (a,a,a)) do
      throw (IO.userError s!"history mismatch at {n}")

def short : IO Unit := do
  compareHistory "-\nsS\nx:A\n" 5 [patch 0 3 0 "\n",patch 1 3 1 "",patch 2 5 1 "x"]
  compareHistory "-\ns\nS\nx:A\n" 4 [patch 0 3 1 "",patch 1 3 0 "\n"]
  compareHistory "-\nx:a\nx:b\nx:a\n" 10 [.bind 'a' (some false),patch 0 8 1 "é",
    patch 1 9 0 "",patch 0 8 2 "a",patch 1 8 2 "a",.bind 'a' none,patch 2 8 1 "b",
    patch 3 2 0 "x:β\n"]
  compareHistory "-\n" 2 [patch 0 2 0 "x:α\n",patch 1 5 0 "",.edit ⟨1,⟨2,0,[255]⟩⟩,
    patch 1 7 0 "x:b\n",patch 2 2 9 ""]
  compareHistory "-\nx\n" 2 [patch 0 0 1 "1",.bind 'x' (some false),.bind 'x' none,
    patch 1 0 2 "-\n",patch 2 20 0 ""]
  for p in [Patch.mk 0 ⟨8,1,bytes "a"⟩,⟨0,⟨8,1,bytes "é"⟩⟩] do
    editWork hidden p
  editWork shift ⟨1,⟨9,0,[]⟩⟩
  editWork shift ⟨0,⟨8,2,bytes "a"⟩⟩
  editWork old ⟨0,⟨3,1,[]⟩⟩
  editWork joined ⟨1,⟨3,0,bytes "\n"⟩⟩
  IO.println "short histories passed"

def checkQuery (s : Session) (t : State) (k : Nat) : IO Unit := do
  let a := Names.next t k
  unless agrees s k && checked t k && answers s k == (a,a,a) && s.source.buffer.editor == t.doc do
    throw (IO.userError s!"query mismatch {k}")
  IO.println s!"{k} {repr a} {repr (queryWork s k)}"

def trial (n d : Nat) : IO Unit := do
  let ls := (List.range n).map fun i => useName (letter (i % d))
  let env := (List.range d).map fun i => (letter i,false)
  let s := start env ⟨none,ls⟩ 2
  let t := Names.start env ⟨none,ls⟩ 2
  let k := 2 + format.size (ls.take (n-d))
  let last := 2 + format.size (ls.take (n-1))
  let a := Action.bind (letter 0) none
  let x := step s a
  let y := Names.step t a
  let p : Patch := ⟨0,⟨2,0,bytes "x:é\n"⟩⟩
  let u := edit x p
  let v := Names.step y (.edit p)
  unless v.doc.status == Status.accepted do throw (IO.userError "prepend")
  IO.println s!"setup {setup ls} {repr (assembleCost s.cache.shared)} {retained s}"
  IO.println s!"trim {changes y v.doc.source.rows} new {retained u}"
  editWork x p
  checkQuery s t 2
  checkQuery x y 2
  checkQuery x y k
  checkQuery x y last
  checkQuery x y (last+1)
  checkQuery u v (k+5)
  checkQuery x y (k+5)

/-- Exercise two forks from a retained old root. Query after the
edits, with no intermediate query to amortize the update work. -/
def forks (n : Nat) : IO Unit := do
  let d : Source := ⟨none,List.replicate 512 (useName 'A')⟩
  let s := start [] d 2
  let t := Names.start [] d 2
  for atEnd in [false,true] do
    let xs := (List.range n).map fun i =>
      patch i (if atEnd then 2+4*(512+i) else 2) 0 "x:A\n"
    let u := xs.foldl step s
    let v := xs.foldl Names.step t
    unless u.source.buffer.revision == n do throw (IO.userError "repetition")
    IO.println s!"end {atEnd} {retained u}"
    checkQuery u v (2+4*(511+n))
    checkQuery u v 2
  checkQuery s t (2+4*511)
  let silent : Source := ⟨none,useName 'A' ::
    (List.replicate 510 ⟨.stamp,[]⟩ ++ [useName 'A'])⟩
  let ys := (List.range n).map fun i => patch i 7 0 "!"
  let z := ys.foldl step (start [] silent 2)
  unless z.source.buffer.revision == n do throw (IO.userError "silent")
  IO.println s!"silent {retained z}"
  checkQuery z (ys.foldl Names.step (Names.start [] silent 2)) 6

end StyleRepair.TextEdit.Names.Relative
