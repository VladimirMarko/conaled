import Applications.Matroid.TrellisCost
import Applications.Matroid.OddTrees
import Applications.Matroid.PositiveCircuits

/-! # Computing trellis costs with stored column elimination -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction SubsetOrder Module Set
variable {k E : Type*} [Field k] [DecidableEq k] [DecidableEq E]
  {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → k)

/-- No choice of independent rows is required. -/
def measured (all : List E) (v : E → Fin r → k) (rank : ℕ) (xs : List E) : ℕ :=
  (orderedBasis v xs).length + (orderedBasis v (all.filter (· ∉ xs))).length - rank

/-- Share the ambient rank across the entire subset table. -/
def optimize (o : Objective) : Entry E :=
  let all := (List.finRange n).map p.symm
  let rank := (orderedBasis v all).length
  solve p (fun xs t ↦ charge o (measured all v rank xs) t)

/-- The two ranks at a subset scan exactly n input columns together. -/
theorem rank_columns (m : ℕ) :
    let xs := members p m
    let all := (List.finRange n).map p.symm
    xs.length + (all.filter (· ∉ xs)).length = n := by
  intro xs all
  have hd := (List.nodup_finRange n).map p.symm.injective
  have h : (all.filter (fun x ↦ decide (x ∈ xs))).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (hd.filter _) (nodup p m)).mpr
    simp [Equiv.symm_apply_eq,xs]
  have he := (List.filter_append_perm (fun x ↦ decide (x ∈ xs)) all).length_eq
  rw [List.length_append,h.length_eq] at he
  simpa [all] using he

variable [Fintype E]

theorem measured_eq (all : List E) (ha : ∀ x, x ∈ all) (xs : List E) :
    measured all v (orderedBasis v all).length xs = dimension (rowSpace v) xs := by
  have h : labels (all.filter (· ∉ xs)) = (labels xs)ᶜ := by ext; simp [ha]
  have he : labels all = univ := by ext; simp [ha]
  unfold measured dimension
  rw [orderedBasis_length,orderedBasis_length,orderedBasis_length,h,he,image_univ,
    ← finrank_puncture_rowSpace,← finrank_puncture_rowSpace,← finrank_rowSpace_eq,
    ← finrank_codeState_add,Nat.add_sub_cancel]

theorem optimize_eq (o : Objective) : optimize p v o = solve p (cost (rowSpace v) o) := by
  unfold optimize
  apply congrArg (solve p)
  funext xs t
  exact congrArg (fun d ↦ charge o d t) (measured_eq v _ (by simp [Equiv.symm_apply_eq]) xs)

theorem optimize_check (o : Objective) :
    optimize p v o = solve p (cost (dependencySpace v) o) := by
  rw [optimize_eq]
  apply congrArg (solve p)
  funext xs t
  exact congrArg (fun d ↦ charge o d t) (show dimension (rowSpace v) xs =
      dimension (dependencySpace v) xs by
    unfold dimension
    rw [← rowSpace_orthogonal]
    exact (finrank_codeState_dual _ _).symm)

/-- With the same tie order, either input presentation gives the very
same minimizing list, even in the presence of redundant rows. -/
theorem optimize_dual {s : ℕ} (w : E → Fin s → k) (h : rowSpace w = dependencySpace v)
    (o : Objective) : optimize p w o = optimize p v o := by
  rw [optimize_eq p w,h,optimize_check]

end Applications.Matroid.TrellisOrder
