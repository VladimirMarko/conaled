import ClosedTable
import Installed
open Joint Frontier

theorem same_table : tested = observed := by rfl

theorem aligned (n : Lean.Name) (h : Reach (get tested) roots Slice.ends n) :
    Same (get tested) (get observed) n := by
  rw [← same_table]
  exact reachable n h

#print axioms aligned
