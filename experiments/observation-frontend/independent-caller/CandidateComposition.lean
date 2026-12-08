import SquareKit.ObservationFrontend
import CallerComposition

namespace IndependentCaller.Candidate

observation composed : Nat → Nat := composedSource

theorem composed_source :
    composed.source = composedObservation producer := composedSource_eq
theorem composed_correct : composed = composedObservation producer :=
  composed.correct.trans composed_source

example : composed 4 = 27 := by rw [composed_correct]; rfl
example : composed 0 = 11 := by rw [composed_correct]; rfl

#eval composed 4
#eval composed 0
#print axioms composed_correct

end IndependentCaller.Candidate
