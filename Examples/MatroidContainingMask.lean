import Applications.Matroid.ContainingMask
import Examples.MatroidOddTrees

/-! # Odd containing-tree masks and a direct dual for systematic columns -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidContainingMask
open Applications.Matroid FieldPlucker Graphic ColumnReduction Examples.MatroidOddTrees Set

theorem containing_bridge :
    oddContainingTreeMask (Equiv.refl _) bridge ![-1,-5,2] [0,1,2] = some [1] := by
  rw [oddContainingTreeMask,optimalContainingMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

/-- The cheap loop can be forbidden but cannot be prescribed. The cheap
bridge can be prescribed but cannot be forbidden. -/
theorem separation :
    oddTreeMask bridge ![-1,-5,2] [0,1,2] = some [0] ∧
    labels [1] ∈ Optimization.minimizers {T | Odd (containingTrees bridge T)}
      (labelCost ![-1,-5,2]) :=
  ⟨signed_bridge,(oddContainingTreeMask_optimal _ _ _ _ (by decide +kernel) containing_bridge).2⟩

theorem repeated_tie :
    oddContainingTreeMask (Equiv.refl _) links (fun _ : Fin 2 ↦ 1) [1,0,1] = some [1] := by
  rw [oddContainingTreeMask,optimalContainingMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem disconnected :
    oddContainingTreeMask (Equiv.refl _) (fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2)))
      (fun _ ↦ 0) [0] = none := by
  rw [oddContainingTreeMask]
  decide +kernel

theorem empty :
    oddContainingTreeMask (Equiv.refl _) (fun _ : Fin 0 ↦ ((0 : Fin 1), (0 : Fin 1)))
      (fun _ ↦ 0) [] = some [] := by
  rw [oddContainingTreeMask,optimalContainingMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

section Systematic
variable {k : Type*} [Field k] {r s : ℕ} (D : Fin s → Fin r → k)

/-- The first r columns are already a basis in standard coordinates. -/
def primal : Fin r ⊕ Fin s → Fin r → k :=
  Sum.elim (fun i ↦ Pi.single i 1) D

/-- Read the negative transpose directly from D. -/
def dual : Fin r ⊕ Fin s → Fin s → k :=
  Sum.elim (fun i j ↦ -D j i) (fun j ↦ Pi.single j 1)

theorem primal_full : ∃ b, minor (primal D) b ≠ 0 := by
  refine ⟨Sum.inl,?_⟩
  change (Matrix.of fun i j : Fin r ↦ (Pi.single i 1 : Fin r → k) j).det ≠ 0
  rw [show (Matrix.of fun i j : Fin r ↦ (Pi.single i 1 : Fin r → k) j) = 1 by
    ext i j; simp [Pi.single_apply,Matrix.one_apply,eq_comm]]
  simp

theorem dual_full : ∃ b, minor (dual D) b ≠ 0 := by
  refine ⟨Sum.inr,?_⟩
  change (Matrix.of fun i j : Fin s ↦ (Pi.single i 1 : Fin s → k) j).det ≠ 0
  rw [show (Matrix.of fun i j : Fin s ↦ (Pi.single i 1 : Fin s → k) j) = 1 by
    ext i j; simp [Pi.single_apply,Matrix.one_apply,eq_comm]]
  simp

theorem direct_dual : rowSpace (dual D) = dependencySpace (primal D) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (mem_dependencySpace _ _).mpr
    intro i
    simp [Fintype.sum_sum_type,primal,dual,Pi.single_apply]
  rw [rowSpace_finrank _ (dual_full D),dependencySpace_finrank _ (primal_full D)]
  simp

theorem agreement [DecidableEq k] (w : Fin r ⊕ Fin s → ℤ) (xs : List (Fin r ⊕ Fin s))
    (hc : ∀ e, e ∈ xs) :
    labels (optimalContainingMask finSumFinEquiv (primal D) w xs) =
      labels (optimalMask (dual D) w xs) :=
  optimalContainingMask_eq_dual _ _ _ _ (primal_full D) hc _ (dual_full D) (direct_dual D)

end Systematic

/-- Compare both executions on the same signed binary input. -/
def run (r s : ℕ) (useBlock : Bool) : List ℕ :=
  let D := fun (j : Fin s) (i : Fin r) ↦
    if (i.val * 7 + j.val * 3 + i.val * j.val) % 11 < 5 then (1 : ZMod 2) else 0
  let id := fun e : Fin r ⊕ Fin s ↦ (finSumFinEquiv e).val
  let w := fun e ↦ ((id e % 7 : ℕ) : ℤ) - 3
  let xs := (List.finRange r).map Sum.inl ++ (List.finRange s).map Sum.inr
  let answer := if useBlock then optimalContainingMask finSumFinEquiv (primal D) w xs
    else optimalMask (dual D) w xs
  answer.map id

#eval show IO Unit from do
  for (r,s) in [(4,12),(8,8),(12,4)] do
    unless run r s true == run r s false do
      throw <| IO.userError "Containing scan disagrees with direct dual"

end Examples.MatroidContainingMask
