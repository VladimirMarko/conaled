import Applications.Matroid.CodeMinors
import Applications.Matroid.DualSupport

/-! # Tract deletion and contraction on actual field subspaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Coefficients PluckerCoordinates StrongCoefficientMatroid
variable {k E : Type*} [Field k] [Fintype E] {r s : ℕ} {e : E}

theorem toSubspace_dualAt (P : StrongCoefficientMatroid k E r) (h : Fintype.card E = r+s) :
    (toSubspace (P.dualAt h)).val = codeDual (toSubspace P).val := by
  rw [StrongCoefficientMatroid.dualAt,toSubspace_castRank_val,tractDual_eq_dual,toSubspace_dual]
  rfl

theorem weakStrongEquiv_delete (P : WeakCoefficientMatroid k E r)
    (he : ¬ P.native.IsColoop e) :
    weakStrongEquiv (P.delete e he) =
      (weakStrongEquiv P).delete e (by rwa [native_weakStrongEquiv]) := by
  apply toWeak_injective
  simp only [toWeak_delete,toWeak_weakStrongEquiv]

theorem weakStrongEquiv_contract (P : WeakCoefficientMatroid k E (r+1))
    (he : P.native.IsNonloop e) :
    weakStrongEquiv (P.contract e he) =
      (weakStrongEquiv P).contract e (by rwa [native_weakStrongEquiv]) := by
  apply toWeak_injective
  simp only [toWeak_contract,toWeak_weakStrongEquiv]

variable [Fintype (remaining e)]

theorem toSubspace_delete (P : StrongCoefficientMatroid k E r) (he : ¬ P.native.IsColoop e) :
    (toSubspace (P.delete e he)).val = puncture (toSubspace P).val (remaining e) := by
  obtain ⟨v,hv,rfl⟩ := exists_maximalMinors P
  have hs := (spans_remaining_iff (maximalMinors_strong v hv).weak).mpr he
  let w := v ∘ (Subtype.val : remaining e → E)
  have hw : ∃ b, minor w b ≠ 0 := ((maximalMinors v hv).restrictTo _ hs).nonzero
  rw [delete_mk,toSubspace_mk,toSubspace_mk,coordinateSubspace_minors]
  change (coordinateSubspace (maximalMinors w hw) (maximalMinors_strong w hw)).val =
    puncture (rowSpace v) (remaining e)
  rw [coordinateSubspace_minors,puncture_rowSpace]
  rfl

theorem toSubspace_contract (P : StrongCoefficientMatroid k E (r+1))
    (he : P.native.IsNonloop e) :
    (toSubspace (P.contract e he)).val = shortened (toSubspace P).val (remaining e) := by
  have h : Fintype.card E = r+1+(Fintype.card E - (r+1)) :=
    (Nat.add_sub_of_le P.rank_le_card).symm
  have hd := congrArg (fun Q ↦ (toSubspace Q).val) (P.dual_contract he h)
  rw [toSubspace_dualAt,toSubspace_delete,toSubspace_dualAt] at hd
  rw [← codeDual_twice (toSubspace (P.contract e he)).val,hd,codeDual_puncture,codeDual_twice]

theorem toSubspace_contractLoop (P : StrongCoefficientMatroid k E r)
    (he : P.native.IsLoop e) :
    (toSubspace (P.contractLoop e he)).val =
      shortened (toSubspace P).val (remaining e) := by
  rw [StrongCoefficientMatroid.contractLoop,toSubspace_delete]
  symm
  apply (shortened_eq_puncture_iff_delete_eq_contract _ _).mpr
  rw [coordinateMatroid_toSubspace,remaining,compl_compl]
  exact (_root_.Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr he)).symm

theorem toSubspace_deleteColoop (P : StrongCoefficientMatroid k E (r+1))
    (he : P.native.IsColoop e) :
    (toSubspace (P.deleteColoop e he)).val =
      puncture (toSubspace P).val (remaining e) := by
  rw [StrongCoefficientMatroid.deleteColoop,toSubspace_contract]
  apply (shortened_eq_puncture_iff_delete_eq_contract _ _).mpr
  rw [coordinateMatroid_toSubspace,remaining,compl_compl]
  exact (_root_.Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he)).symm

theorem weakSubspaceEquiv_delete (P : WeakCoefficientMatroid k E r)
    (he : ¬ P.native.IsColoop e) :
    (weakSubspaceEquiv (P.delete e he)).val =
      puncture (weakSubspaceEquiv P).val (remaining e) := by
  simp only [weakSubspaceEquiv,Equiv.trans_apply,weakStrongEquiv_delete]
  exact toSubspace_delete (weakStrongEquiv P) (e := e) (by rwa [native_weakStrongEquiv])

theorem weakSubspaceEquiv_contract (P : WeakCoefficientMatroid k E (r+1))
    (he : P.native.IsNonloop e) :
    (weakSubspaceEquiv (P.contract e he)).val =
      shortened (weakSubspaceEquiv P).val (remaining e) := by
  simp only [weakSubspaceEquiv,Equiv.trans_apply,weakStrongEquiv_contract]
  exact toSubspace_contract (weakStrongEquiv P) (e := e) (by rwa [native_weakStrongEquiv])

theorem weakSubspaceEquiv_contractLoop (P : WeakCoefficientMatroid k E r)
    (he : P.native.IsLoop e) :
    (weakSubspaceEquiv (P.contractLoop e he)).val =
      shortened (weakSubspaceEquiv P).val (remaining e) := by
  unfold WeakCoefficientMatroid.contractLoop
  simp only [weakSubspaceEquiv,Equiv.trans_apply,weakStrongEquiv_delete]
  exact toSubspace_contractLoop (weakStrongEquiv P) (e := e) (by rwa [native_weakStrongEquiv])

theorem weakSubspaceEquiv_deleteColoop (P : WeakCoefficientMatroid k E (r+1))
    (he : P.native.IsColoop e) :
    (weakSubspaceEquiv (P.deleteColoop e he)).val =
      puncture (weakSubspaceEquiv P).val (remaining e) := by
  unfold WeakCoefficientMatroid.deleteColoop
  simp only [weakSubspaceEquiv,Equiv.trans_apply,weakStrongEquiv_contract]
  exact toSubspace_deleteColoop (weakStrongEquiv P) (e := e) (by rwa [native_weakStrongEquiv])

end Applications.Matroid.FieldPlucker
