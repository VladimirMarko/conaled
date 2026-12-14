import Examples.CheckedSource
import PreparedTheory

/-! Two independent claims about the current source, using previously checked rows. -/
namespace PreparedClient
open SquareKit.FiniteTheory FileEvidence

def current := include_str "rows.theory"

theorem read : rows current = PreparedTheory.data := PreparedTheory.current current rfl

theorem client : Certified current "pass" "client" :=
  (of_rows read _ _).mp (by decide +kernel)

theorem reject_prior : ¬ Certified current "pass" "prior" :=
  fun h => (by decide +kernel : check "pass" "prior" (parseRows PreparedTheory.data) ≠ true)
    ((of_rows read _ _).mpr h)

end PreparedClient
