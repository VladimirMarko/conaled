import Examples.NamedOccurrence

/-! Distinguish two policies on the same source, including equal payloads. -/
namespace Examples.NamedOccurrence
open Sequences.AbstractFIFO Sequences.AbstractFIFO.Occurrence
open SemanticTypeExtension
open NamedCursor (Layout rotation sample atEnd)

theorem move (l : Layout) :
    observe (compiled rotation l sample) = ([7,8,7,3], .live 1) ∧
    NamedCursor.observe (NamedCursor.compiled rotation l sample) = ([7,8,7,3], 2) := by
  rw [agrees, NamedCursor.agrees]
  exact ⟨rfl, rfl⟩

theorem end_position (l : Layout) :
    position (observe (compiled rotation l atEnd)) = some 4 := by
  rw [agrees]
  rfl

def twins : Semantic := ⟨[7,7],⟨0,by decide⟩⟩
def unchanged : CursorExtension.Program Nat := .var .here

/-- Even the entire ordinal observation together with the initial state
is insufficient if the edit history is lost. -/
theorem no_conversion (l : Layout) (recover : Semantic → NamedCursor.View → Status)
    (ok : ∀ (t : CursorExtension.Program Nat) (d : Semantic),
      recover d (NamedCursor.observe (NamedCursor.compiled t l d)) =
        (observe (compiled t l d)).2) : False := by
  have a := ok unchanged twins
  have b := ok rotation twins
  rw [agrees, NamedCursor.agrees] at a b
  exact (by decide : Status.live 0 ≠ .live 1) (a.symm.trans b)

theorem wraparound (l : Layout) :
    observe (compiled rotation l twins) = ([7,7], .live 1) := by
  rw [agrees]
  rfl

def notice := ["input","q","7,7","at","0","let","q","drop","q",
  "let","q","push:7","q","return","q"]

/-- Both shadows see the previous binding on their right-hand side. -/
example : both notice = .ok (([7,7],.deleted), ([7,7],.deleted)) := by
  rw [replay]
  rfl

example : NamedCursor.both notice = .ok (([7,7],0), ([7,7],0)) := by
  rw [NamedCursor.replay]
  rfl

example : both ["input","q","7,7","at","0","let","p","rotate","q",
    "let","q","drop","p","let","p","push:7","q","return","p"] =
    .ok (([7,7],.live 0), ([7,7],.live 0)) := by
  rw [replay]
  rfl

/-- Ignore a deletion by returning a sibling branch. -/
example : both ["input","q","7,7","at","0","let","p","drop","q","return","q"] =
    .ok (([7,7],.live 0), ([7,7],.live 0)) := by
  rw [replay]
  rfl

def boundaryEdits := ["input","q","7","at","1","let","q","drop","q",
  "let","q","push:7","q","return","q"]

example : both boundaryEdits = .ok (([7],.boundary), ([7],.boundary)) := by
  rw [replay]
  rfl

example : NamedCursor.both boundaryEdits = .ok (([7],0), ([7],0)) := by
  rw [NamedCursor.replay]
  rfl

example : both ["input","q","[]","at","0","let","q","rotate","q","return","q"] =
    .ok (([],.boundary), ([],.boundary)) := by
  rw [replay]
  rfl

open CategoricalCompiler

/-- A dedicated move followed by an old enqueue. -/
def extra : Term (Plus Nat) [.base] .base :=
  .prim (.inl (.inl (.command (.enqueue 7)))) (.prim (.inr .moveHead) (.var .here))

theorem extra_layouts (l : Layout) :
    observe ((compile (STLCRelations.target _
      (extended _ (symmetric_correct Nat) admissible (origin twins))) extra).impl
        ((),load l twins)) = ([7,7,7], .live 1) := by
  have h := erase_preserves _ (symmetric_correct Nat) admissible (origin twins)
    extra (load_related l twins)
  exact Prod.ext h.1.2 h.2.correct.symm

end Examples.NamedOccurrence
