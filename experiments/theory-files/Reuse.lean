import TokenRows

/-! Reuse successively more of the reader. The same certificate type
survives all four ways of checking the first comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace FileReplay
open SquareKit.FiniteTheory FirstOrderCompiler FileEvidence

theorem direct : Certified rowsFile "pass" "client" :=
  certify _ _ _ (by decide +kernel)

theorem tokenized : Certified rowsFile "pass" "client" :=
  (of_rows rows_read _ _).mp (by decide +kernel)

def ops : Vocabulary := [⟨"get", .binary⟩]
def get : Op ops (.prod .base .base) .base := .call ⟨"get",.binary⟩ (by decide)
def prior : Program ops :=
  .letE (.prim get (.pair (.var .here) (.var (.there .here))))
    (.prim get (.pair (.var .here) (.var (.there (.there .here)))))
def mL : Model 2 := [("get",[0,1,2,0,1,2,0,1,2])]
def mR : Model 2 := [("get",[0,2,1,0,2,1,0,2,1])]
def mB : Model 2 := [("get",[0,1,0,0,1,0,0,1,0])]
def swap : Change ops := ⟨.var .here,.var (.there .here)⟩
def book : Book 2 ops :=
  { limits := [3,1,1]
    models := [("B",mB),("R",mR),("L",mL)]
    views := [("exact",[0,1,2]),("coarse",[0,1,1])]
    routes := [("strict",⟨"exact","L",[],"R"⟩),("fail",⟨"coarse","B",[],"B"⟩),
      ("pass",⟨"coarse","L",[],"R"⟩)]
    programs := [("client", substitute prior swap.state swap.pick),("prior",prior)]
    changes := [("client",swap)] }

theorem resolved : parseRows rowsData = .ok ⟨2, ops, book⟩ := by rfl

theorem file : parse rowsFile = .ok ⟨2, ops, book⟩ := parsed rows_read resolved

theorem with_book : Certified rowsFile "pass" "client" :=
  (of_book file _ _).mp (by decide +kernel)

def query : Query 2 ops :=
  ⟨⟨"coarse","L",[],"R"⟩, [0,1,1], mL, [], mR, book.limit, substitute prior swap.state swap.pick⟩

theorem found : resolve book "pass" "client" = .ok query := by rfl

theorem laws : Laws ops (view query.labels) query.source query.target := by decide +kernel

theorem ranges :
    Closed query.limit query.source query.term ∧ Closed query.limit query.target query.term := by
  decide +kernel

theorem with_query : Certified rowsFile "pass" "client" :=
  (of_query file found).mp ⟨laws, ranges⟩

-- A change of program invalidates the answer even on the same route.
theorem reject_prior : ¬ Certified rowsFile "pass" "prior" :=
  fun h => (by decide +kernel : check "pass" "prior" (.ok ⟨2, ops, book⟩) ≠ true)
    ((of_book file _ _).mpr h)

theorem reject_route : ¬ Certified rowsFile "fail" "client" :=
  fun h => (by decide +kernel : check "fail" "client" (.ok ⟨2, ops, book⟩) ≠ true)
    ((of_book file _ _).mpr h)

theorem nested : Certified sparseFile "round" "nested" :=
  (of_rows sparse_read _ _).mp (by decide +kernel)

theorem broken : ¬ Certified sparseFile "broken" "nested" :=
  fun h => (by decide +kernel : check "broken" "nested" (parseRows sparseData) ≠ true)
    ((of_rows sparse_read _ _).mpr h)

open Comparison in
theorem bridge : Verified matrixFile "path" "negative" ⟨0,0,1,1⟩ (.success 1 2) :=
  (checkRows_iff matrix_read _ _ _ _).mp (by decide +kernel)

open Comparison in
theorem no_bridge : Verified matrixFile "path" "negative" ⟨0,0,0,1⟩ .blocked :=
  (checkRows_iff matrix_read _ _ _ _).mp (by decide +kernel)

end FileReplay
