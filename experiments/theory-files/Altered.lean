import Reuse

/-! Recheck the source link separately from the comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace FileReplay
open SquareKit.FiniteTheory FileEvidence

def limitedFile : String :=
  "size 3\nop get 2\nlimit 1 1 1\nmodel L\nget 0 1 2 0 1 2 0 1 2\nmodel R\nget 0 2 1 0 2 1 0 2 1\nmodel B\nget 0 1 0 0 1 0 0 1 0\nobserve coarse 0 1 1\nobserve exact 0 1 2\ncompare pass L R coarse\ncompare fail B B coarse\ncompare strict L R exact\nprogram prior\nlet z get:v:x\nreturn get:z:x\nsubst client prior v x\n"

def limitedData := rowsData.map fun row =>
  if row = ["limit", "3", "1", "1"] then ["limit", "1", "1", "1"] else row

theorem limited_read : rows limitedFile = limitedData := by decide +kernel

example : rows limitedFile ≠ rowsData := by
  rw [limited_read]
  decide +kernel

def changedFile : String :=
  "size 3\nop get 2\nlimit 3 1 1\nmodel L\nget 1 1 2 0 1 2 0 1 2\nmodel R\nget 0 2 1 0 2 1 0 2 1\nmodel B\nget 0 1 0 0 1 0 0 1 0\nobserve coarse 0 1 1\nobserve exact 0 1 2\ncompare pass L R coarse\ncompare fail B B coarse\ncompare strict L R exact\nprogram prior\nlet z get:v:x\nreturn get:z:x\nsubst client prior v x\n"

def changedData := rowsData.map fun row =>
  if row = ["get", "0", "1", "2", "0", "1", "2", "0", "1", "2"] then ["get", "1", "1", "2", "0", "1", "2", "0", "1", "2"] else row

theorem changed_read : rows changedFile = changedData := by decide +kernel

example : rows changedFile ≠ rowsData := by
  rw [changed_read]
  decide +kernel

theorem refreshed : Certified limitedFile "pass" "client" :=
  (of_rows limited_read _ _).mp (by decide +kernel)

theorem invalid : ¬ Certified changedFile "pass" "client" :=
  fun h => (by decide +kernel : check "pass" "client" (parseRows changedData) ≠ true)
    ((of_rows changed_read _ _).mpr h)

-- The original query is tied to both names, even after a book has been checked.
example : resolve book "pass" "prior" ≠ .ok query :=
  fun e => reject_prior ((of_query file e).mp ⟨laws, ranges⟩)

example : resolve book "fail" "client" ≠ .ok query :=
  fun e => reject_route ((of_query file e).mp ⟨laws, ranges⟩)

end FileReplay
