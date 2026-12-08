import SquareKit.ObservationFrontend
import CallerConsumer

namespace IndependentCaller.Candidate

observation closure : Nat → Nat → Nat := closureSource

theorem closure_source : closure.source = closureObservation producer := closureSource_eq
theorem closure_correct : closure = closureObservation producer :=
  closure.correct.trans closure_source

example : closure 4 7 = 27 := by rw [closure_correct]; rfl
example : closure 0 1 = 9 := by rw [closure_correct]; rfl

#eval closure 4 7
#eval closure 0 1
#print axioms closure_correct

end IndependentCaller.Candidate
