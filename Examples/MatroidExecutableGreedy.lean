import Applications.Matroid.ExecutableGreedy

/-! # Binary independence and signed-cost basis selection by computation -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidExecutableGreedy
open Applications Applications.Matroid ColumnReduction FieldPlucker

/-- Label 0 is a loop, labels 1 and 2 are parallel, and column 3 is the sum of 1 and 4. -/
def columns : Fin 5 → Fin 2 → ZMod 2 := ![![0,0], ![1,0], ![1,0], ![1,1], ![0,1]]
def weight : Fin 5 → ℤ := ![-5,0,0,1,-2]
def candidates : List (Fin 5) := [0,2,1,3,4]

theorem order : orderedBasis columns [0,1,1,2,3,4] = [1,3] := by decide +kernel
theorem duplicate : independent columns [1,1,3] = true := by decide +kernel
theorem parallel : independent columns [1,2] = false := by decide +kernel
theorem zero_column : independent columns [0] = false := by decide +kernel
theorem circuit : independent columns [1,3,4] = false := by decide +kernel

theorem sorted : minimumBasis columns weight candidates = [4,2] := by
  rw [minimumBasis,completeBasis,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem reversed_tie : minimumBasis columns weight [0,1,2,3,4] = [4,1] := by
  rw [minimumBasis,completeBasis,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem prescribed : completeBasis columns weight [3] candidates = [3,4] := by
  rw [completeBasis,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem no_rows :
    minimumBasis (fun _ : Fin 5 => (0 : Fin 0 → ZMod 2)) weight candidates = [] := by
  rw [minimumBasis,completeBasis,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem empty : independent columns [] = true := by decide +kernel

theorem full : ∃ b, minor columns b ≠ 0 := by
  refine ⟨![1,4],?_⟩
  change (Matrix.of (fun i j => columns (![1,4] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  decide

theorem optimal : (columnMatroid columns full).IsBase (labels [4,2]) ∧
    ∀ B, (columnMatroid columns full).IsBase B →
      labelCost weight (labels [4,2]) ≤ labelCost weight B := by
  rw [← sorted]
  exact minimumBasis_minimum columns weight full candidates (by decide +kernel)

/-- Repeated coordinate columns have a unique optimum, the last copy
of each coordinate. This exercises the compiled sort and stored pivots. -/
def repeatedCoordinates (i : Fin 128) (j : Fin 32) : ZMod 2 :=
  if i.val % 32 = j.val then 1 else 0

#eval show IO Unit from do
  unless independent columns [1,1,3] && !independent columns [1,2] do
    throw <| IO.userError "Unexpected result for duplicate or parallel labels"
  let xs := minimumBasis repeatedCoordinates (fun i => -Int.ofNat i.val) (List.finRange 128)
  unless xs.map Fin.val == (List.range 32).map (fun i => 127 - i) do
    throw <| IO.userError "Expected coordinate representatives 127 through 96"

end Examples.MatroidExecutableGreedy
