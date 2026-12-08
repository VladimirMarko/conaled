import SquareKit.ObservationFrontend
import CallerConsumer

namespace IndependentCaller.Candidate

observation dependent : Nat → Nat × Nat := dependentSource

theorem dependent_source :
    dependent.source = dependentObservation dependentProducer := dependentSource_eq
theorem dependent_correct :
    dependent = dependentObservation dependentProducer :=
  dependent.correct.trans dependent_source

example : dependent 5 = (0, 16) := by rw [dependent_correct]; rfl

#eval dependent 5
#print axioms dependent_correct

end IndependentCaller.Candidate
