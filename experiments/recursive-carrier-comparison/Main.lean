import Examples.RecursiveCarrierComparison

open Examples.RecursiveCarrierComparison

def main (args : List String) : IO Unit := do
  let n := (args[0]?.getD "7").toNat!
  let x := (args[1]?.getD "5").toNat!
  IO.println s!"captured={runCaptured n x} twice={runTwice n x} primitive={runPrimitive n x} decoder={runChosenDecoder n x} left={runCase true} right={runCase false} let={runLet}"
