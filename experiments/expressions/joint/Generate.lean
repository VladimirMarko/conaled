import Projection
import Load
import Frontier
import Capture
import SquareKit.Internal.GraphEmission
open Lean Elab Command SquareKit.Internal GraphEmission GraphArtifactEquality


elab "#captureJoint " pre:ident " using " view:ident : command => do
  let erase := view.getId == `projected
  unless erase || view.getId == `exactRows || view.getId == `supplierOnly do throwError "unknown view"
  let env ← importModules #[{module := `Project}] {}
  let mut ends : List Name := []
  let mut seen : List Name := []
  let mut todo := [`AuthorText.user_run, `AuthorText.user_example, `SquareKit.Author.pushTail]
  if view.getId == `supplierOnly then todo := [`SquareKit.Author.pushTail]
  let record := mkConst ``ConstantInfo
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Name) record
  let ls := mkApp (mkConst ``List [.zero]) pair
  let mut table := mkApp (mkConst ``List.nil [.zero]) pair
  for _ in [:30000] do
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    let some raw := env.find? n | throwError "missing {n}"
    let ci := if erase then Joint.project raw else raw
    unless Frontier.permitted ci do
      unless ends.contains n do ends := n :: ends
      continue
    todo := (Frontier.children ci).eraseDups ++ todo
    seen := n :: seen
    let row := pre.getId ++ n
    let val ← ofExcept (quoteRow ci)
    install row record val
    install (pre.getId ++ `children ++ n) (mkApp (mkConst ``List [.zero]) (mkConst ``Name))
      (toExpr (Frontier.children ci))
    let item := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Name) record
      (toExpr n) (mkConst row)
    table := mkApp3 (mkConst ``List.cons [.zero]) pair item table
  unless todo.isEmpty do throwError "fuel"
  logInfo m!"captured {seen.length} records, payload index {seen.reverse.idxOf `SquareKit.Author.payload}"
  install (pre.getId ++ `items) ls table
  install (pre.getId ++ `keys) (mkApp (mkConst ``List [.zero]) (mkConst ``Name)) (toExpr seen.reverse)
  install (pre.getId ++ `ends) (mkApp (mkConst ``List [.zero]) (mkConst ``Name)) (toExpr ends)
