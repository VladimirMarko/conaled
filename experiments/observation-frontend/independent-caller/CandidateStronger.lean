import SquareKit.ObservationFrontend
import CallerConsumer

namespace IndependentCaller.Candidate

observation stronger : Nat → Nat :=
  fun n => (dependentProducer n).index

end IndependentCaller.Candidate
