import Lean
open Lean

namespace Joint
private def privateMatch (x y : String) : Name :=
  .str (.str (.str (.num `_private.Init.Prelude 0) "Nat") x) y

def boundary : List Name :=
  [`SquareKit.DependentTheoryMaps.Expr.rename._f, privateMatch "pred_le_pred" "match_1_1", `Nat.pred,
  privateMatch "le_trans" "match_1_10", `propext, `Nat.beq,
  privateMatch "succ_le_succ" "match_1_7", `Nat.mod_lt,
  `SquareKit.DependentPairJudgments.Contextual.Algebra.eval._f, `StackMachine.runInstr.match_1,
  `StackMachine.Program.append._f, `FirstOrderCompiler.compile._f, `SquareKit.Author.binaryMeaning,
  `StackMachine.run._f, `Nat.div, `Nat.mod, `Char.ofNatAux, `Nat.decLt, `String.append, `String.utf8EncodeChar,
  `ByteArray.empty, `Nat.pow, `Nat.decEq, `Nat.add]
end Joint
