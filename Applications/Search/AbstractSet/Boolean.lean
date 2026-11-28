import Applications.Search.AbstractSet.Refinement
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Boolean-function sets with optional deletion

The paired realization retains an even mutation counter invisible to its set
observation. Mutations increment it even when the set does not change.
Recovered from the set fragment of `Examples/SetMapContracts.lean` at
`20a5b5537a704be016d09e4eb31db0dad8a12d61`; see
`docs/research/abstract-set-deletion.md` for provenance and licence.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Search.AbstractSet.Boolean
universe u
variable {α : Type u}

def observe (s : α → Bool) : Set α := {x | s x = true}

def ops [DecidableEq α] : DeleteOps α (α → Bool) where
  empty := fun _ => false
  insert x s := Function.update s x true
  delete x s := Function.update s x false
  member x s := s x

theorem laws [DecidableEq α] : DeleteLaws (ops : DeleteOps α (α → Bool))
    observe (fun _ => True) where
  empty_valid := trivial
  empty x := Bool.noConfusion
  insert_valid _ _ _ := trivial
  insert x s _ y := by
    change Function.update s x true y = true ↔ y = x ∨ s y = true
    by_cases h : y = x <;> simp [h]
  delete_valid _ _ _ := trivial
  delete x s _ y := by
    change Function.update s x false y = true ↔ y ≠ x ∧ s y = true
    by_cases h : y = x <;> simp [h]
  member _ _ _ := Iff.rfl

abbrev State (α : Type u) := (α → Bool) × Nat

def Valid (s : State α) : Prop := Even s.2

def pairedObserve (s : State α) : Set α := observe s.1

def pairedOps [DecidableEq α] : DeleteOps α (State α) where
  empty := (ops.empty, 0)
  insert x s := (ops.insert x s.1, s.2 + 2)
  delete x s := (ops.delete x s.1, s.2 + 2)
  member x s := ops.member x s.1

theorem refinement [DecidableEq α] :
    Refinement (pairedOps : DeleteOps α (State α)) ops Prod.fst Valid (fun _ => True) where
  empty := rfl
  auxiliary_empty := ⟨0, rfl⟩
  insert _ _ _ _ := rfl
  auxiliary_insert _ s hs _ := hs.add (by exact ⟨1, rfl⟩)
  delete _ _ _ _ := rfl
  auxiliary_delete _ s hs _ := hs.add (by exact ⟨1, rfl⟩)
  member _ _ _ _ := rfl

theorem paired_laws [DecidableEq α] :
    DeleteLaws (pairedOps : DeleteOps α (State α)) pairedObserve Valid :=
  (refinement.laws laws).congr_valid (fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩)

end Search.AbstractSet.Boolean
