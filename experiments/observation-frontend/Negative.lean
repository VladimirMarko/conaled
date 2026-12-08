import Examples.ObservationFrontend

open Examples.ObservationFrontend Examples.ObservationFrontend.Providers

-- The original host-compiler baseline remains a failure.
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Examples.ObservationFrontend.chosen', which is 'noncomputable' -/
#guard_msgs in
def hostDirect : Nat := (3, Examples.ObservationFrontend.chosen).1

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
observation demanded : Nat → Nat := fun n => (oraclePair n).2

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'unavailable', which is 'noncomputable'
-/
#guard_msgs in
observation abstractFirst : Nat := unavailable.1

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
`Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
observation fullSort : List Record → List Record :=
  (Applications.Sorting.Head.sortingModel key id).spec

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
observation capturedOracle : Nat → Unit → Nat := fun n =>
  let p := oraclePair n
  fun _ => p.2

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
observation dependentIndex : Nat → Nat := fun n =>
  (Examples.SelectedObservation.dependent n).1

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
`Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
observation semanticInspection :
    SquareKit.ExecutableFunction.Function
      Examples.RecursiveCarrierComparison.OffImage.base
      Examples.RecursiveCarrierComparison.OffImage.base → Nat × Bool :=
  fun f => (f.spec.out 1, false)

/-- error: observation: unsupported effectful dependency IO; pure-total normalization does not preserve IO traces or exceptions -/
#guard_msgs in
observation effectful : IO Nat := pure 3

partial def spin (n : Nat) : Nat := spin n

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation discardedDivergence : Nat := (3, spin 0).1

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation demandedDivergence : Nat := spin 0

opaque hiddenSpin (n : Nat) : Nat := spin n

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation discardedOpaqueDivergence : Nat := (3, hiddenSpin 0).1

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation demandedOpaqueDivergence : Nat → Nat := hiddenSpin

opaque hiddenSpinAgain (n : Nat) : Nat := hiddenSpin n

/-- error: observation: unsupported partial definition spin; pure-total normalization does not preserve strict divergence -/
#guard_msgs in
observation nestedOpaqueDivergence : Nat → Nat := hiddenSpinAgain

opaque totalOpaque (n : Nat) : Nat := n + 1
observation totalOpaquePositive : Nat → Nat := totalOpaque
example : totalOpaquePositive = totalOpaquePositive.source := totalOpaquePositive.correct
#guard totalOpaquePositive 2 == 3

noncomputable opaque opaquePair : Nat × Nat :=
  (3, Examples.ObservationFrontend.chosen)

/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'opaquePair', which is 'noncomputable'
-/
#guard_msgs in
observation opaqueNormalizationBoundary : Nat := opaquePair.1
