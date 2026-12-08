import CallerConsumer

namespace IndependentCaller

def nextInput (n : Nat) : Nat := n + 1

noncomputable def namedComposition : Nat → Nat → Nat :=
  closureSource ∘ nextInput

noncomputable def composedSource (n : Nat) : Nat :=
  namedComposition n n

def composedObservation (p : Nat → Bundle) : Nat → Nat :=
  fun n => closureObservation p (nextInput n) n

theorem composedSource_eq :
    composedSource = composedObservation producer := rfl

theorem composedSource_exact :
    composedSource = fun n => (2 * (n + 1) + 3) + ((n + 1) + 5) + n := rfl

end IndependentCaller
