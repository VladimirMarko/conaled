import Validation
import Explain
open SquareKit.Internal.GraphArtifactEquality Frontier SquareKit.Author

def hintsAlone (a b : Lean.ConstantInfo) : Bool :=
  match a,b with
  | .defnInfo x, .defnInfo y =>
    decide (x.hints ≠ y.hints) && constantEq a (.defnInfo {y with hints := x.hints})
  | _,_ => false

example : hintsAlone Base.SquareKit.Author.pushTail Live.SquareKit.Author.pushTail = true := by
  decide +kernel

example (w : Word) : pushTail w = (w, ()) := rfl

example : first (fun n => Before.items.lookup n) (fun n => After.items.lookup n)
    Before.keys Before.keys = some (``pushTail, .different) := by decide +kernel
