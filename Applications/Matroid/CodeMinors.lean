import Applications.Matroid.CodeRank
import Applications.Matroid.TractMinors

/-! # Labelled matroid minors of a linear code -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Module
open scoped _root_.Matroid
variable {k E : Type*} [Field k] [Fintype E] (C : Submodule k (E → k)) (S : Set E)
  [Fintype S]

theorem coordinateMatroid_puncture :
    coordinateMatroid (puncture C S) = (coordinateMatroid C).restrictSubtype S := by
  apply _root_.Matroid.ext_indep (by simp [coordinateMatroid])
  intro I _
  rw [_root_.Matroid.restrictSubtype_indep_iff,_root_.Matroid.indep_iff_eRk_eq_encard,
    _root_.Matroid.indep_iff_eRk_eq_encard,coordinateMatroid_eRk,coordinateMatroid_eRk,
    Subtype.val_injective.injOn.encard_image,puncture_puncture]
  let f := LinearEquiv.funCongrLeft k k (retained S I)
  rw [← ((puncture C (Subtype.val '' I)).equivMapOfInjective f.toLinearMap f.injective).finrank_eq]

omit [Fintype E] [Fintype S] in
private theorem restrictSubtype_delete {M : _root_.Matroid E} (h : M.E = univ) :
    (M ＼ Sᶜ).restrictSubtype S = M.restrictSubtype S := by
  rw [_root_.Matroid.delete_eq_restrict,show M.E \ Sᶜ = S by ext; simp [h]]
  apply _root_.Matroid.ext_indep (by simp)
  intro I _
  simp only [_root_.Matroid.restrictSubtype_indep_iff,_root_.Matroid.restrict_indep_iff]
  exact and_iff_left (image_subset_iff.mpr fun x _ ↦ x.property)

theorem coordinateMatroid_shortened :
    coordinateMatroid (shortened C S) = ((coordinateMatroid C) ／ Sᶜ).restrictSubtype S := by
  have hg : (coordinateMatroid C ／ Sᶜ).E = S := by ext; simp [coordinateMatroid]
  apply _root_.Matroid.dual_injective
  rw [← coordinateMatroid_codeDual,codeDual_shortened,coordinateMatroid_puncture,
    coordinateMatroid_codeDual,_root_.Matroid.restrictSubtype_dual' hg,
    _root_.Matroid.dual_contract,restrictSubtype_delete S (by simp [coordinateMatroid])]

theorem coordinateMatroid_rank :
    (coordinateMatroid C).eRank.toNat = finrank k C := by
  let P := ofSubspace (⟨C,rfl⟩ : RankSubspace k E (finrank k C))
  have h := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Coefficients.Krasner.support k) P)
  rw [StrongCoefficientMatroid.native_map] at h
  exact h

theorem shortened_eq_puncture_iff :
    shortened C S = puncture C S ↔
      ((coordinateMatroid C) ／ Sᶜ).restrictSubtype S = (coordinateMatroid C).restrictSubtype S := by
  rw [← coordinateMatroid_shortened,← coordinateMatroid_puncture]
  refine ⟨congrArg coordinateMatroid,fun h ↦
    Submodule.eq_of_le_of_finrank_le (shortened_le C S) ?_⟩
  rw [← coordinateMatroid_rank,← coordinateMatroid_rank,h]

theorem shortened_eq_puncture_iff_delete_eq_contract :
    shortened C S = puncture C S ↔ (coordinateMatroid C) ＼ Sᶜ = (coordinateMatroid C) ／ Sᶜ := by
  rw [shortened_eq_puncture_iff,
    ← restrictSubtype_delete S (show (coordinateMatroid C).E = univ by simp [coordinateMatroid])]
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  apply _root_.Matroid.ext_indep (by simp)
  intro I hi
  have his : I ⊆ S := hi.trans (by exact fun x hx ↦ not_not.mp hx.2)
  rw [← _root_.Matroid.restrictSubtype_indep_iff_of_subset his,← h,
    _root_.Matroid.restrictSubtype_indep_iff_of_subset his]

end Applications.Matroid.FieldPlucker
