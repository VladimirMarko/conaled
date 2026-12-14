import Request

/-! A typed inventory for one observation. A ticket retains the choice
even though all proofs of the observation are propositionally equal. -/
set_option autoImplicit false
set_option warningAsError true
namespace ReplayRequest
open Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension
open Sequences.Symmetric
open Examples.SemanticTypeExtension Examples.NamedCursor

abbrev SizeLaw := Admissible (representation Nat).Rel size
abbrev Sim := Simulation (symmetric Nat) (lists Nat) (representation Nat).Rel

abbrev Rule := Sim → SizeLaw → ∀ (d : Semantic) (l : Layout),
  Related (representation Nat).Rel (load l d) d → AtLayout d l

inductive Route where
  | selected | extensional
  deriving DecidableEq

theorem implementation : Route → Rule
  | .selected => fun s k _ _ h => execute_selected _ s k rotation h
  | .extensional => fun s k _ _ h => Fin.ext (execute_related _ s k rotation h).2

structure Ticket where
  route : Route
  input : Semantic

/-- Simulation and loading are fixed. The remaining witness stays visible. -/
theorem pending (t : Ticket) (k : SizeLaw) : Position t.input :=
  fun l => implementation t.route (symmetric_correct Nat) k t.input l (load_related l t.input)

def original : Ticket := ⟨.selected, sample⟩
def swapped : Ticket := ⟨.extensional, sample⟩

example : original ≠ swapped := fun h =>
  Route.noConfusion (congrArg Ticket.route h)

theorem typed : Position sample := pending original admissible

example : typed = pending swapped admissible := rfl

example : (Ticket.mk .selected other) ≠ original := fun h =>
  Nat.noConfusion (congrArg (fun t => t.input.position.val) h)

end ReplayRequest
