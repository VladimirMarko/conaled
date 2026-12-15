import Capture
import SquareKit.Internal.GraphEmission
open Lean Elab Command SquareKit.Internal GraphEmission GraphArtifactEquality

deriving instance ToExpr for ConstructorVal
deriving instance ToExpr for InductiveVal
deriving instance ToExpr for RecursorRule
deriving instance ToExpr for RecursorVal

def quoteRow : ConstantInfo → Except String Expr
  | .inductInfo i => pure (mkApp (mkConst ``ConstantInfo.inductInfo) (toExpr i))
  | .ctorInfo c => pure (mkApp (mkConst ``ConstantInfo.ctorInfo) (toExpr c))
  | .recInfo r => pure (mkApp (mkConst ``ConstantInfo.recInfo) (toExpr r))
  | c => recordExpr c

elab "#slice " pre:ident : command => do
  let mut seen : List Name := []
  let mut todo := [`SquareKit.Author.pushTail]
  let record := mkConst ``ConstantInfo
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Name) record
  let ls := mkApp (mkConst ``List [.zero]) pair
  let mut table := mkApp (mkConst ``List.nil [.zero]) pair
  for _ in [:512] do
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    let ci ← getConstInfo n
    todo := dependencies ci ++ ci.all ++ todo
    seen := n :: seen
    let row := pre.getId ++ n
    let val ← ofExcept (quoteRow ci)
    install row record val
    let item := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Name) record
      (toExpr n) (mkConst row)
    table := mkApp3 (mkConst ``List.cons [.zero]) pair item table
  unless todo.isEmpty do throwError "fuel"
  logInfo m!"captured {seen.length} records, payload index {seen.reverse.idxOf `SquareKit.Author.payload}"
  install (pre.getId ++ `items) ls table
  install (pre.getId ++ `keys) (mkApp (mkConst ``List [.zero]) (mkConst ``Name)) (toExpr seen.reverse)
