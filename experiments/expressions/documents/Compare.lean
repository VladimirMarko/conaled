import Snapshot
import Applications.Stack.Comparison
namespace DocumentStudy
open FirstOrderCompiler

abbrev Buffer := Doc × Doc

def showDoc (b : Buffer) : Doc := b.1 ++ b.2.reverse

def takeFirst (b : Buffer) : Buffer := ((showDoc b).take 1,[])

def removeFirst : Buffer → Buffer
  | ([],ys) => (ys.reverse.drop 1,[])
  | (_::xs,ys) => (xs,ys)

def insertClip (b s : Buffer) : Buffer := (b.1,s.2 ++ s.1.reverse ++ b.2)

def buffer : {a b : Ty} → Op a b → Val Buffer a → Val Buffer b
  | _, _, .clip, d => takeFirst d
  | _, _, .cut, d => removeFirst d
  | _, _, .paste, (d,saved) => insertClip d saved

def observation : Relational.RelRep :=
  ⟨Buffer, Doc,fun b d => showDoc b = d⟩

theorem all_edits : StackMachine.Across observation (Interpretation.ident (P := Op))
    Interpretation.ident buffer editor := by
  apply (StackMachine.across_iff observation (Interpretation.ident (P := Op))
    Interpretation.ident buffer editor).mpr
  intro a b p x y h
  cases p with
  | clip =>
    change showDoc x = y at h
    change showDoc (takeFirst x) = List.take 1 y
    rw [← h]
    simp [showDoc,takeFirst]
  | cut =>
    change showDoc x = y at h
    change showDoc (removeFirst x) = List.drop 1 y
    rw [← h]
    obtain ⟨xs,ys⟩ := x
    cases xs <;> simp [showDoc,removeFirst]
  | paste =>
    change showDoc x.1 = y.1 ∧ showDoc x.2 = y.2 at h
    change showDoc (insertClip x.1 x.2) = List.append y.1 y.2
    rw [← h.1,← h.2]
    simp [showDoc,insertClip]

def execute (B : Type) (m : {a b : Ty} → Op a b → Val B a → Val B b)
    (t : Script) (d : B) : B :=
  (StackMachine.run m ((StackMachine.interpreted Interpretation.ident m t).code [])
    (((),d),())).1

theorem visible (t : Script) (d : Buffer) :
    showDoc (execute Buffer buffer t d) = execute Doc editor t (showDoc d) :=
  (all_edits t (x := ((),d)) (y := ((),showDoc d)) ⟨trivial,rfl⟩ (s := []) (u := []) () ()).1

example (t : Script) :
    showDoc (execute Buffer buffer t ([true],[false])) =
    showDoc (execute Buffer buffer t ([],[false,true])) := by
  rw [visible,visible]
  rfl

end DocumentStudy
