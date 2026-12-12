import SquareKit.Internal.Cubical.SmoothMappingTriangle
import SquareKit.Internal.Cubical.SmoothMappingParameter

/-! Restriction acts by precomposing with the leaf at every parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K B : Context.{u}} {C : Ordinary.{u}} (p : B ⟶ K) (q : C ⟶ δ K)

theorem transpose_post {S : Over K} {Y Z : Over (δ K)} (x : S ⟶ points Y) (m : Y ⟶ Z) :
    transpose S Z (x ≫ pointMap m) = transpose S Y x ≫ m := by
  apply (transpose _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (congrArg (· ≫ pointMap m) ((transpose _ _).symm_apply_apply x)).symm

abbrev forward := restrict (delta p) (motive p q)

theorem read_value {S : Over K} {A D M : Ordinary.{u}} {f : A ⟶ δ K} {b : D ⟶ δ K}
    {r : M ⟶ D} {c : M ⟶ C} (i : A ⟶ D) (l : i ≫ b = f)
    (h : IsPullback c r q b) (x : S ⟶ points (space f i r)) :
    (readMap S i l h x).val = (read _ _ _ _ (transpose S _ x)).val ≫ c := rfl

theorem restrict_read {S : Over K} {A M : Ordinary.{u}} {f : A ⟶ δ K}
    {r : M ⟶ trees f} {c : M ⟶ C} (h : IsPullback c r q (baseMap f))
    (x : S ⟶ points (sectionSpace f r)) :
    (readMap S _ (leaf_over f) h (x ≫ restrict f r)).val = leafAt f (crisp S) ≫
      (readMap S _ (Category.id_comp (baseMap f)) h x).val := by
  unfold restrict
  rw [read_value, read_value, transpose_post, restrictSections_apply, read_onLeaves, Category.assoc]

theorem forward_apply {S : Over K} (x : S ⟶ sections p q) :
    (branchRead p q S (x ≫ forward p q)).val =
      leafAt (delta p) (crisp S) ≫ (sectionRead p q S x).val :=
  restrict_read q (IsPullback.of_hasPullback q (projectionMap p)) x
end SquareKit.Cubical.SmoothModes.Mapping
