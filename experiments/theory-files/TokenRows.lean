import Examples.CheckedSource

/-! Untrusted literal rows, each checked against the original file. -/
set_option autoImplicit false
set_option warningAsError true
namespace FileReplay
open SquareKit.FiniteTheory

def rowsFile := include_str "rows.theory"
def rowsData : List Row :=
  [["size", "3"],
   ["op", "get", "2"],
   ["limit", "3", "1", "1"],
   ["model", "L"],
   ["get", "0", "1", "2", "0", "1", "2", "0", "1", "2"],
   ["model", "R"],
   ["get", "0", "2", "1", "0", "2", "1", "0", "2", "1"],
   ["model", "B"],
   ["get", "0", "1", "0", "0", "1", "0", "0", "1", "0"],
   ["observe", "coarse", "0", "1", "1"],
   ["observe", "exact", "0", "1", "2"],
   ["compare", "pass", "L", "R", "coarse"],
   ["compare", "fail", "B", "B", "coarse"],
   ["compare", "strict", "L", "R", "exact"],
   ["program", "prior"],
   ["let", "z", "get:v:x"],
   ["return", "get:z:x"],
   ["subst", "client", "prior", "v", "x"]]

theorem rows_read : rows rowsFile = rowsData := by decide +kernel

def sparseFile := include_str "sparse.theory"
def sparseData : List Row :=
  [["size", "3"],
   ["op", "seed", "0"],
   ["op", "flip", "1"],
   ["op", "blend", "2"],
   ["limit", "3", "3", "0"],
   ["model", "A"],
   ["seed", "0"],
   ["flip", "1", "0", "0"],
   ["blend", "0", "1", "1", "1", "0", "0", "1", "0", "0"],
   ["model", "B"],
   ["seed", "0"],
   ["flip", "2", "0", "0"],
   ["blend", "0", "2", "1", "2", "0", "0", "1", "0", "0"],
   ["model", "D"],
   ["seed", "0"],
   ["flip", "1", "0", "0"],
   ["blend", "0", "1", "1", "1", "0", "0", "0", "0", "0"],
   ["observe", "sparse", "4", "99", "99"],
   ["compare", "ab", "A", "B", "sparse"],
   ["compare", "ba", "B", "A", "sparse"],
   ["compare", "ad", "A", "D", "sparse"],
   ["compare", "da", "D", "A", "sparse"],
   ["via", "round", "ab", "ba"],
   ["via", "broken", "ad", "da"],
   ["program", "nested"],
   ["let", "x", "flip:x"],
   ["return", "blend:x:v"],
   ["program", "flat"],
   ["return", "blend:x:v"]]

theorem sparse_read : rows sparseFile = sparseData := by decide +kernel

def matrixFile := include_str "paths.relations"
def matrixData : List Row :=
  [["op", "reflect", "1"],
   ["models"],
   ["model", "bit", "2"],
   ["limit", "2", "2"],
   ["reflect", "1", "0"],
   ["model", "tone", "3"],
   ["limit", "0", "3", "3"],
   ["reflect", "2", "1", "0"],
   ["model", "shade", "4"],
   ["limit", "4", "4", "4", "4"],
   ["reflect", "3", "2", "1", "0"],
   ["relate", "blur", "bit", "tone", "1", "1", "0", "0", "1", "1"],
   ["relate", "split", "tone", "shade", "1", "0", "0", "0", "0", "1", "1", "0", "0", "0", "0", "1"],
   ["via", "path", "blur", "split"],
   ["relate", "direct", "bit", "shade", "1", "1", "1", "0", "0", "1", "1", "1"],
   ["relate", "strict", "bit", "shade", "1", "1", "1", "0", "0", "1", "0", "1"],
   ["program", "negative"],
   ["let", "x", "reflect:v"],
   ["return", "x"]]

theorem matrix_read : rows matrixFile = matrixData := by decide +kernel

end FileReplay
