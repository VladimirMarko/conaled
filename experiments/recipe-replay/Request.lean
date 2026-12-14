import Examples.CursorLayouts

/-! The requester owns this specification, independently of the inventory. -/
set_option autoImplicit false
set_option warningAsError true
namespace ReplayRequest
open Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension
open Examples.SemanticTypeExtension Examples.NamedCursor

def other : Semantic := ⟨sample.value, ⟨0, by decide⟩⟩

def AtLayout (d : Semantic) (l : Layout) : Prop :=
    Fin.cast (congrArg (fun n => n+1) (admissible _ _
      (execute_related _ (symmetric_correct Nat) admissible rotation (load_related l d)).1))
      (compiled rotation l d).position = (reference rotation d).position

def Position (d : Semantic) : Prop := ∀ l, AtLayout d l

/-- Even the whole output list and the value under the cursor agree. -/
theorem ambiguous (l : Layout) :
    let a := observe (compiled rotation l sample)
    let b := observe (compiled rotation l other)
    a.1 = b.1 ∧ a.1[a.2]? = some 7 ∧ b.1[b.2]? = some 7 ∧ a.2 ≠ b.2 := by
  rw [agrees, agrees]
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Check both layouts by computation independently of either proof recipe. -/
theorem computed : Position sample := by
  intro l
  cases l <;> rfl

/-- The author also selects a particular implementation for exact replay. -/
theorem pinned : Position sample := fun l =>
  let d := sample
  execute_selected _ (symmetric_correct Nat) admissible rotation (load_related l d)

end ReplayRequest
