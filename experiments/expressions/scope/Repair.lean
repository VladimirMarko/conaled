import Project
import Reference
import Applications.Incremental.Linked

/-! Run separately with words.forms and challenge/after.forms as Project.
The symbolic payload is independent of the words supplied at execution. -/
namespace LinkedWords
open SquareKit.Author AuthorText Incremental.Linked

def inner (t : BinaryCode) :=
  let w := user_join user_Y t
  user_join w (user_join w t)

/-- The challenge control changes only the final emission order. -/
def reversed : BinaryCode :=
  let first := inner user_X
  user_join (inner first) first

inductive Target where
  | authored | reversed

def code : Target → BinaryCode
  | .authored => user_lower user_example
  | .reversed => reversed

/-- A line invokes the selected project and carries a label. -/
def adapter : Adapter Target String String (String × BinaryCode) where
  prepare t label := (label, code t)
  source := Prod.fst
  amend label row := (label, row.2)

theorem lawful : Laws adapter (fun label _ => label) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

def initial : Session Target String :=
  ⟨0, ⟨⟨.authored, ["first", "second"]⟩, ⟨.reversed, []⟩⟩, .accepted⟩

def change : List (Request Target String String) :=
  [⟨0, .amend .left 0 "kept"⟩, ⟨1, .move .left 1 .right⟩]

def repaired := change.foldl (step adapter) (store adapter initial)

theorem entries : repaired =
    store adapter (change.foldl (step (plain (fun label _ => label))) initial) :=
  lawful.history _ _

def execute (side : Side) (s : Tail) (x y : Word) (z : StackOf s) :=
  (repaired.page.get side).items.map fun row =>
    (row.1, binaryRun Word appendWord s row.2 x y z)

theorem kept (s : Tail) (x y : Word) (z : StackOf s) :
    execute .left s x y z = [("kept", (user_answer x y, z))] := by
  unfold execute
  rw [entries]
  exact congrArg (fun result => [("kept", result)]) (user_checked s x y z)

theorem moved (s : Tail) (x y : Word) (z : StackOf s) :
    execute .right s x y z = [("second", (ScopeReference.swapped x y, z))] := by
  unfold execute
  rw [entries]
  exact congrArg (fun result => [("second", result)]) (executes Word appendWord s reversed x y z)

theorem hidden (s : Tail) (z : StackOf s) :
    execute .right s [false] [false] z =
      [("second", (ScopeReference.answer [false] [false], z))] := by
  rw [moved, ScopeReference.hidden]

theorem visible (s : Tail) (z : StackOf s) :
    execute .right s [false] [true] z ≠
      [("second", (ScopeReference.answer [false] [true], z))] := by
  rw [moved]
  simp [Ne.symm ScopeReference.visible]

#print axioms kept
#print axioms moved
#print axioms hidden
#print axioms visible
#eval execute .left singleTail [false] [true] (pushTail [true,true])
#eval execute .right singleTail [false] [true] (pushTail [true,true])

end LinkedWords
