import Rename

/-! After the transfer. Retain a selection when updating the statement
or an unselected sibling. Check the entire new declaration again. -/
namespace AuthorSource.History
open Auxiliary

structure RevisionEdit where
  script : List Edit
  statement : Option Term := none
  sibling : Option (Nat × Term) := none

def replaceSibling (t : Term) : Frame → Frame
  | .left _ => .left t
  | .right _ => .right t

def changeFrame (a : Shell) : Option (Nat × Term) → Option Shell
  | none => some a
  | some (i,t) => do
    let f ← a[i]?
    return a.set i (replaceSibling t f)

theorem same_route {a b s} (h : changeFrame a s = some b) : steps b = steps a := by
  cases s with
  | none => cases h; rfl
  | some s =>
    obtain ⟨i,t⟩ := s
    simp [changeFrame,Option.bind_eq_some_iff] at h
    obtain ⟨f,hf,rfl⟩ := h
    induction a generalizing i with
    | nil => contradiction
    | cons k l ih =>
      cases i with
      | zero => simp at hf; subst f; cases k <;> rfl
      | succ i =>
        simp only [List.getElem?_cons_succ] at hf
        cases k <;> simp [steps,ih i hf]

def RevisionEdit.run (e : RevisionEdit) (g : Group) (p : Place) : Option Place := do
  let q ← replay g e.script p
  let a ← changeFrame q.around e.sibling
  return {q with result := e.statement.getD q.result, around := a}

def RevisionEdit.verify (e : RevisionEdit) (base : Snapshot) (p : Place)
    (v w : Revision) (g : Group) :=
  accepts base p v g && (e.run g p).any fun q => accepts base q w g

theorem RevisionEdit.link {e : RevisionEdit} {p q g} (run : e.run g p = some q) :
    ∃ t, replay g e.script p = some t ∧ Keeps g p t ∧
    t.prefix = q.prefix ∧ t.group = q.group ∧ t.names = q.names ∧
    t.params = q.params ∧ t.locals = q.locals ∧ t.leading = q.leading ∧ t.name = q.name := by
  simp [RevisionEdit.run,Option.bind_eq_some_iff] at run
  obtain ⟨u,hu,a,ha,rfl⟩ := run
  exact ⟨u,hu,retained hu,by simp [Place.prefix,same_route ha],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem RevisionEdit.accepted {e : RevisionEdit} {p q g base v w}
    (ok : e.verify base p v w g = true) (run : e.run g p = some q) :
    Valid base p v g ∧ Valid base q w g ∧
    ∀ d ∈ g, ∃ u, selected p v d.1 = some u ∧
      selected q w d.1 = some (u.rename (move p.names q.names)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [run] at b
  change accepts base q w g = true at b
  refine ⟨History.accepted a, History.accepted b, ?_⟩
  intro d hd
  obtain ⟨u,_,hu,old⟩ := projection a hd
  obtain ⟨t,_,ht,f⟩ := projection b hd
  exact ⟨u,old,by rw [renders hu ht,f]⟩

end AuthorSource.History
