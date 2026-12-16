import Derived
import Live
import Spelling

open Lean AuthorSource NamedRows

run_cmd do
  let some es := readFile (← IO.FS.readBinFile "input.forms") | throwError "parse"
  let rs ← ofExcept (NamedRows.select es)
  let record := mkConst ``ConstantInfo
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Name) record
  let ls := mkApp (mkConst ``List [.zero]) pair
  let mut table := mkApp (mkConst ``List.nil [.zero]) pair
  for (n,_) in requests rs do
    let row := `Emitted ++ n
    let a ← getConstInfo n
    let val ← ofExcept (recordExpr a)
    install row record val
    let item := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Name) record
      (toExpr n) (mkConst row)
    table := mkApp3 (mkConst ``List.cons [.zero]) pair item table
  install `Emitted.items ls table

noncomputable def combined : Snapshot := fun n => (Live.items ++ Emitted.items).lookup n

def authored (rs : List Row) := rs.map fun r => (r.name, index r.expr)

theorem written : (authored picked).all (agrees combined) = true := by decide +kernel
theorem emitted : (requests picked).all (agrees combined) = true := by decide +kernel
