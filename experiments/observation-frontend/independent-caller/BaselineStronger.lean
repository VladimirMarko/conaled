import CallerConsumer

namespace IndependentCaller.Baseline
open SquareKit.ExecutableRealization

def indexObservation (p : Nat → DependentBundle) : Nat → Nat :=
  fun n => (p n).index

def stronger : Realization indexObservation where
  model := Erased.mk dependentProducer
  value := fun n => (dependentProducer n).index
  correct := by simp only [Erased.out_mk]; rfl

end IndependentCaller.Baseline
