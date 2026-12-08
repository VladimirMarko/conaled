import CallerProvider

namespace IndependentCaller

def closureObservation (p : Nat → Bundle) : Nat → Nat → Nat :=
  fun n =>
    let record := p n
    fun input => record.nested.1.1 + record.nested.1.2 + input

noncomputable def closureSource : Nat → Nat → Nat :=
  fun n =>
    let record := producer n
    fun input => record.nested.1.1 + record.nested.1.2 + input

def dependentObservation (p : Nat → DependentBundle) : Nat → Nat × Nat :=
  fun n => ((p n).payload.val, (p n).tag)

noncomputable def dependentSource : Nat → Nat × Nat :=
  fun n =>
    let record := dependentProducer n
    (record.payload.val, record.tag)

theorem closureSource_eq :
    closureSource = closureObservation producer := rfl

theorem dependentSource_eq :
    dependentSource = dependentObservation dependentProducer := rfl

theorem closureSource_exact :
    closureSource = fun n input => (2 * n + 3) + (n + 5) + input := rfl

theorem dependentSource_exact :
    dependentSource = fun n => (0, n + 11) := rfl

end IndependentCaller
