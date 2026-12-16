import Applications.Sorting.Sort
import Applications.Matroid.ColumnReduction

/-! # Executable minimum-weight column bases -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker
variable {k E : Type*} [Field k] [DecidableEq k] {r : ℕ}
  (v : E → Fin r → k) (w : E → ℤ)

/-- Process the prescribed labels first and sort the remaining candidates
stably by weight. Every label of an independent prefix is retained once. -/
def completeBasis (seed xs : List E) : List E :=
  orderedBasis v (seed ++ Sorting.sortOn w xs)

/-- Greedy selection without prescribed labels. The list fixes the tie order. -/
def minimumBasis (xs : List E) : List E := completeBasis v w [] xs

variable [Fintype E] (hv : ∃ b, minor v b ≠ 0)

theorem completeBasis_minimum (seed xs : List E)
    (hi : (columnMatroid v hv).Indep (labels seed))
    (hc : ∀ B, (columnMatroid v hv).IsBase B → labels seed ⊆ B →
      ∀ i ∈ B \ labels seed, i ∈ xs) :
    (columnMatroid v hv).IsBase (labels (completeBasis v w seed xs)) ∧
      labels seed ⊆ labels (completeBasis v w seed xs) ∧
      ∀ B, (columnMatroid v hv).IsBase B → labels seed ⊆ B →
        labelCost w (labels (completeBasis v w seed xs)) ≤ labelCost w B := by
  classical
  obtain ⟨hs,hperm⟩ := Sorting.sortOn_correct w xs
  unfold completeBasis
  rw [orderedBasis_append v hv seed _ hi]
  exact greedyScan_minimum w _ hs hi (fun B hb h i he => hperm.mem_iff.mpr (hc B hb h i he))

theorem minimumBasis_minimum (xs : List E) (hc : ∀ e, e ∈ xs) :
    (columnMatroid v hv).IsBase (labels (minimumBasis v w xs)) ∧
      ∀ B, (columnMatroid v hv).IsBase B →
        labelCost w (labels (minimumBasis v w xs)) ≤ labelCost w B := by
  simpa [minimumBasis] using completeBasis_minimum v w hv [] xs
    (by simp) (fun _ _ _ e _ => hc e)

end Applications.Matroid.ColumnReduction
