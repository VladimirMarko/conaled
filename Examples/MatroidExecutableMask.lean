import Applications.Matroid.ExecutableMask
import Examples.MatroidExecutableGreedy

/-! # Signed masks with singular binary Gram blocks -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidExecutableMask
open Applications Applications.Matroid ColumnReduction FieldPlucker Optimization
open MatroidExecutableGreedy

def pair (_ : Fin 2) (_ : Fin 1) : ZMod 2 := 1

/-- Two equal nonzero columns cancel in the Gram sum. -/
theorem zero_block : gramBlock pair (fun _ => 1) [0,1] 0 0 = 0 := by decide +kernel

theorem first_copy : optimalMask pair (fun _ => 1) [0,1] = [0] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem second_copy : optimalMask pair (fun _ => 1) [1,0,1] = [1] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

/-- One surviving copy already gives invertible Gram, so keep the initial mask. -/
theorem invertible : optimalMask pair ![-2,1] [0,1] = [0] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

/-- Outside the two negative labels, parallel columns 1 and 2 cancel,
leaving the rank-one Gram contribution from column 3. -/
theorem singular : gramBlock columns weight candidates = ![![1,1],![1,1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem signed : optimalMask columns weight candidates = [0,2,4] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

/-- Only the basis {1,3} survives. The negative loop is retained in the mask. -/
theorem optimal_odd :
    labels [0,2,4] ∈ minimizers {T | Odd (avoidingCount (columnMatroid columns full) T)}
      (labelCost weight) := by
  rw [← signed]
  exact optimalMask_odd weight candidates (by decide +kernel) columns full

/-- When every label has negative cost, the solver removes a basis
from the initial mask so that an odd number of bases survive. -/
theorem remove : optimalMask columns (fun _ => -1) candidates = [0,1,4] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem no_rows : optimalMask (fun _ : Fin 5 => (0 : Fin 0 → ZMod 2)) weight candidates = [0,4] := by
  rw [optimalMask,Sorting.sortOn_eq_insertionOn]
  decide +kernel

#eval show IO Unit from do
  unless optimalMask columns weight candidates == [0,2,4] do
    throw <| IO.userError "Expected a mask leaving one basis"
  let xs := optimalMask repeatedCoordinates (fun _ => 1) (List.finRange 128)
  unless xs.map Fin.val == List.range 32 do
    throw <| IO.userError "Expected the first of four copies of each coordinate"

end Examples.MatroidExecutableMask
