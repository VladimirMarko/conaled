import Examples.ObservationFrontend

open Examples.RecursiveCarrierComparison
open SquareKit.RecursiveCarrierComparison

-- Logical transport exists, but the old primitive reads a semantic function
-- absent from the new runtime edge. The frontend cannot manufacture that edge.
/--
error: observation: missing executable capability in the selected result. Supply a checked observation_rule at the producer/primitive boundary.
`Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
observation missingRuntimeRealization :
    (New.encoding OffImage.base (.arr .base .base)).R → OffImage.base.R :=
  (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl

-- Reusing a weaker decoder-correct primitive would violate the exact requested
-- runtime observation; the existing #796 counterexample remains decisive.
example :
    OffImage.weakInspector.impl .inspect OffImage.newIdentity ≠
      (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl
        OffImage.newIdentity :=
  OffImage.weak_not_exact
