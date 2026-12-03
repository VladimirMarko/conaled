import Examples.ExecutableHigherOrder
open Examples.ExecutableHigherOrder

def main : IO Unit := do
  let direct : Nat × Bool := (directReturned 7).impl (5, true)
  let vertical : Nat × Bool := (verticallyCompared 7).impl (5, true)
  let independentA := ((IndependentCaller.closure 3 4).impl (5, false)).1
  let independentB := ((IndependentCaller.closure 5 2).impl (7, true)).1
  IO.println s!"captured={runCaptured 7 5} twice={runTwice 7 5} composed={runComposed 7 5} left={runCase true} right={runCase false} let={runLet} decoder={runChosenDecoder 7 5} evidence={semanticEvidence.value true} direct={direct} vertical={vertical} independent-a={independentA} independent-b={independentB}"
