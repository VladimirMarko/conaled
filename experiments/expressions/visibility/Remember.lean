import Minimum
import Applications.Incremental.Future

namespace PolicySearch
open Incremental.Future

abbrev State := Bool × Fin 3

def tick (s : State) (i : Bool) := (zeros.next s.1 i,pulse.next s.2 i)
def see (s : State) : Option Bool := if s.1 then some (pulse.nullable s.2) else none
def key (s : State) : Option (Fin 3) := if s.1 then some s.2 else none

theorem stable : Stable tick see key where
  read := by unfold Refines; decide
  next := by unfold Refines; decide

theorem least {K : Type} (k : State → K) (h : Stable tick see k) : Refines k key := by
  have tests : ∀ s t : State, see s = see t → see (tick s false) = see (tick t false) →
      key s = key t := by decide
  intro s t e
  exact tests s t (h.read e) (h.read (h.next false e))

theorem future (s t : State) :
    answers tick see s = answers tick see t ↔ key s = key t :=
  ⟨fun h => least _ (stable_answers tick see) h,fun h => stable.least h⟩

theorem attainable (k : Option (Fin 3)) :
    ∃ w : List Bool, key (w.foldl tick (zeros.start,pulse.start)) = k := by
  cases k with
  | none => exact ⟨[true],rfl⟩
  | some i => exact ⟨history i,by revert i; decide⟩

private theorem dead : answers tick see (false,0) = answers tick see (false,1) :=
  (future _ _).mpr rfl

private theorem report_insufficient : ¬ Stable tick see see := by
  intro h
  have e := least _ h (s := (true,0)) (t := (true,2)) rfl
  exact absurd e (by decide)

end PolicySearch
