import Applications.Search.OrderedMap.AssociationList
import Applications.Search.OrderedMap.DeletionInvariant
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Ring.Parity

/-! Actual function-update and AList deletion extend their existing bind-only
adapters. The valid-input certificates reuse the independently observed laws.
These recover the realizations from donor `20a5b5537a704be016d09e4eb31db0dad8a12d61`,
`Applications/Collections/AList.lean` and `Examples/SetMapContracts.lean`. -/
set_option autoImplicit false
set_option warningAsError true

namespace Search.OrderedMap
universe u v
variable {κ : Type u} {ν : Type v}

def deleteFunctions (κ : Type u) (ν : Type v) [DecidableEq κ] :
    DeleteOps κ ν (Meaning κ ν) where
  toOps := functions κ ν
  delete key m := Function.update m key none

theorem delete_functions_laws [DecidableEq κ] :
    DeleteLaws (deleteFunctions κ ν) id where
  toLaws := functions_laws
  delete key m := by
    funext query
    simp [deleteFunctions, erase, Function.update_apply]

def deleteAlists (κ : Type u) (ν : Type v) [DecidableEq κ] :
    DeleteOps κ ν (AList (fun _ : κ => ν)) where
  toOps := alists κ ν
  delete := AList.erase

theorem delete_alists_laws [DecidableEq κ] :
    DeleteLaws (deleteAlists κ ν) alistObserve where
  toLaws := alists_laws
  delete key m := by
    funext query
    change AList.lookup query (AList.erase key m) =
      if query = key then none else AList.lookup query m
    by_cases h : query = key
    · subst query
      simp
    · simp [h]

theorem delete_functions_valid [DecidableEq κ] :
    ValidDeleteLaws (deleteFunctions κ ν) (fun _ => True) :=
  delete_functions_laws.valid

theorem delete_alists_valid [DecidableEq κ] :
    ValidDeleteLaws (deleteAlists κ ν) (fun _ => True) :=
  delete_alists_laws.valid

namespace Counted

/-- The counter is hidden representation metadata, not an execution cost. -/
abbrev State (κ : Type u) (ν : Type v) := Meaning κ ν × Nat

def Valid (m : State κ ν) : Prop := Even m.2

def ops [DecidableEq κ] : DeleteOps κ ν (State κ ν) where
  empty := ((deleteFunctions κ ν).empty, 0)
  bind key value m := ((deleteFunctions κ ν).bind key value m.1, m.2 + 2)
  delete key m := ((deleteFunctions κ ν).delete key m.1, m.2 + 2)
  lookup key m := m.1 key

theorem laws [DecidableEq κ] :
    ValidDeleteLaws (ops : DeleteOps κ ν (State κ ν)) Valid where
  empty_lookup _ := rfl
  empty_valid := ⟨0, rfl⟩
  bind_lookup key value m _ := delete_functions_valid.bind_lookup key value m.1 True.intro
  bind_valid _ _ _ hm := hm.add (by exact ⟨1, rfl⟩)
  delete_lookup key m _ := delete_functions_valid.delete_lookup key m.1 True.intro
  delete_valid _ _ hm := hm.add (by exact ⟨1, rfl⟩)

end Counted

end Search.OrderedMap
