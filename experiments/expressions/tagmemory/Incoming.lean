import Clients

namespace PolicySearch.Gaps

def restart {Z : Type} (q : Monitor Unit Z) (s : Z) : Monitor Unit Z :=
  {q with start := s}

def AllStarts {Z : Type} (q : Monitor Unit Z) :=
  ∀ i, ∃ j, Covers grammar (restart tag i) (restart q j)

theorem not_all : ¬ AllStarts cycle := by
  intro h
  obtain ⟨j,hj⟩ := h 2
  have a := hj [(),()] rfl
  have b := hj [(),(),(),()] rfl
  revert a b
  fin_cases j <;> decide

def more : Monitor Unit (Fin 3) := {cycle with nullable := fun s => s != 2}

def place (i : Fin 5) : Fin 3 := if i.val < 2 then 0 else 2

theorem supports (i : Fin 5) :
    Covers grammar (restart tag i) (restart more (place i)) := by
  apply (agree_iff ..).mp
  revert i
  decide +kernel

theorem from_everywhere : AllStarts more := fun i => ⟨_,supports i⟩

theorem noncommuting :
    place (tag.next 0 ()) ≠ more.next (place 0) () := by decide

end PolicySearch.Gaps
