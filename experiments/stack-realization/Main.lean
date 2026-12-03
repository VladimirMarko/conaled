import Examples.StackRealization
import Examples.ExecutableRealization

def main : IO Unit := do
  let s := StackMachine.RealizationExamples.runSelected 40
  let i := StackMachine.RealizationExamples.runIndexed 40
  let c := StackMachine.RealizationExamples.runComposed 40
  let ic := StackMachine.RealizationExamples.runIndexedComposed 40
  let h := SquareKit.ExecutableRealization.Examples.runTwice 40
  let v := SquareKit.ExecutableRealization.Examples.runPasted 40
  let d := SquareKit.ExecutableRealization.Examples.runDecoded 40
  let e := SquareKit.ExecutableRealization.Examples.middleEvidence.value 40
  IO.println s!"stack={s} indexed={i} composed={c} indexed-composed={ic} horizontal={h} vertical={v} decoded={d} evidence={e}"
  IO.println (String.intercalate " " StackMachine.RealizationExamples.instructions)
  let h := StackMachine.HeldOut.runErased
  let hi := StackMachine.HeldOut.runIndexed
  let square := StackMachine.HeldOut.composed.value 6
  IO.println s!"heldout={h.1.1},{h.1.2} indexed-heldout={hi.1.1},{hi.1.2} tail={h.2.1.1},{h.2.1.2},{h.2.2.1} square={square}"
