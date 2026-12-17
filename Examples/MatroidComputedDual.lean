import Applications.Matroid.ComputedDual
import Examples.MatroidContainingMask

/-! # Computed duals, systematic coding and repeated signed optimization -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidComputedDual
open Applications.Matroid ColumnReduction FieldPlucker MatroidContainingMask

/-- A binary generator in systematic form. The last bit is parity. -/
def generator : Fin 3 → Fin 2 → ZMod 2 := ![![1,0],![0,1],![1,1]]

def parity := computedDual (Equiv.refl _) generator [0,1,2]

theorem parity_row : parity.toArray.map Vector.toArray = #[#[1,1,1]] := by
  decide +kernel

theorem codeword (x : Fin 3 → ZMod 2) :
    x ∈ rowSpace generator ↔ x 0 + x 1 + x 2 = 0 := by
  rw [← computedDual_check (Equiv.refl _) generator [0,1,2] (by decide +kernel),mem_dependencySpace]
  have h : ∀ i : Fin (freeLabels (Equiv.refl _) generator [0,1,2]).length,
      ∀ e, readDual (Equiv.refl _) parity e i = 1 := by decide +kernel
  change (∀ i, ∑ e, readDual (Equiv.refl _) parity e i * x e = 0) ↔ _
  have : Nonempty (Fin (freeLabels (Equiv.refl _) generator [0,1,2]).length) :=
    ⟨⟨0,by decide +kernel⟩⟩
  simp [h,Fin.sum_univ_succ,add_assoc]

/-- Scaling a pivot, skipping its parallel copy and a loop, then
pivoting again must preserve signs in the dependency rows. -/
def signed : Fin 5 → Fin 2 → ℚ := ![![1,1],![2,2],![0,0],![0,2],![3,-1]]

def scan : List (Fin 5) := [0,1,2,1,3,4]

theorem signed_pivots : orderedBasis signed scan = [0,3] := by decide +kernel

theorem signed_coefficients :
    ((recover (Equiv.refl _) signed scan).run (signed 4)).coeff.toArray = #[3,0,0,-2,0] := by
  decide +kernel

/-- List.dedup keeps the last occurrence of the repeated label. -/
theorem free_order : freeLabels (Equiv.refl _) signed scan = [2,1,4] := by decide +kernel

theorem signed_dual :
    (computedDual (Equiv.refl _) signed scan).toArray.map Vector.toArray =
      #[#[0,0,1,0,0],#[-2,1,0,0,0],#[-3,0,0,2,1]] := by
  decide +kernel

theorem redundant_rows :
    (computedDual (Equiv.refl _) (![![1,1],![1,1]] : Fin 2 → Fin 2 → ℚ) [0,1]).toArray.map
      Vector.toArray = #[#[-1,1]] := by decide +kernel

theorem no_labels :
    (computedDual (Equiv.refl _) (fun _ : Fin 0 ↦ fun _ : Fin 2 ↦ (0 : ZMod 2)) []).toArray =
      #[] := by decide +kernel

theorem zero_rows :
    (computedDual (Equiv.refl _) (fun _ : Fin 2 ↦ fun _ : Fin 0 ↦ (0 : ℚ)) [0,1]).toArray.map
      Vector.toArray = #[#[1,0],#[0,1]] := by decide +kernel

theorem tied :
    solvePrepared (Equiv.refl _) (prepareDual (Equiv.refl _) generator [0,1,2])
      (fun _ ↦ -1) [2,1,0,2] = [1,0] := by
  rw [solvePrepared,optimalMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

/-- For the systematic generator [I D] the prepared rows give exactly
the same optimal labels as the direct negative transpose. -/
theorem systematic {k : Type*} [Field k] [DecidableEq k] {r s : ℕ} (D : Fin s → Fin r → k)
    (w : Fin r ⊕ Fin s → ℤ) (xs : List (Fin r ⊕ Fin s)) (hc : ∀ e, e ∈ xs) :
    labels (solvePrepared finSumFinEquiv (prepareDual finSumFinEquiv (primal D) xs) w xs) =
      labels (optimalMask (dual D) w xs) :=
  (solvePrepared_eq finSumFinEquiv _ xs hc (primal_full D) w xs hc).trans (agreement D w xs hc)

/-- Apply a lower bidiagonal row operation to the systematic benchmark
so that the pivot columns themselves require elimination. -/
def input (r s : ℕ) : Fin r ⊕ Fin s → Fin r → ZMod 2 :=
  let D := fun (j : Fin s) (i : Fin r) ↦
    if (i.val * 7 + j.val * 3 + i.val * j.val) % 11 < 5 then (1 : ZMod 2) else 0
  fun e i ↦ primal D e i + if 0 < i.val then primal D e ⟨i.val - 1,by omega⟩ else 0

/-- The same covering list prepares the dual once for all shifted costs. -/
def runMany (r s count : ℕ) (useBlock : Bool) : List (List ℕ) :=
  let v := input r s
  let xs := (List.finRange r).map Sum.inl ++ (List.finRange s).map Sum.inr
  let id := fun e : Fin r ⊕ Fin s ↦ (finSumFinEquiv e).val
  let cost := fun (j : ℕ) e ↦ (((id e + j) % 7 : ℕ) : ℤ) - 3
  if useBlock then
    (List.range count).map fun j ↦ (optimalContainingMask finSumFinEquiv v (cost j) xs).map id
  else
    let table := prepareDual finSumFinEquiv v xs
    (List.range count).map fun j ↦ (solvePrepared finSumFinEquiv table (cost j) xs).map id

#eval show IO Unit from do
  for (r,s) in [(4,12),(8,8),(12,4)] do
    let answers := runMany r s 7 false
    unless answers == runMany r s 7 true && answers.head? == some (run r s true) do
      throw <| IO.userError "Prepared dual, block or systematic answer disagrees"

end Examples.MatroidComputedDual
