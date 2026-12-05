import Examples.SelectedObservation

open OracleComputation OracleComputation.SelectedObservation Examples.SelectedObservation

/-- These values are lowered from the pure source, not evaluated through the ideal oracle. -/
def firstResult : Option Nat := observe 20 firstCode 2
def composedResult : Option Nat :=
  (Source.lower none composed).bind (fun q => observe 20 q 2)
def effectiveResult : Option Nat :=
  (Source.lower (some effectivePrimitive.implementation) second).bind (fun q => observe 20 q 2)

def main : IO Unit :=
  IO.println s!"first={firstResult} composed={composedResult} effective={effectiveResult} captured={(capturedFirst 2).value} dependent={(dependentPayload 2).value}"
