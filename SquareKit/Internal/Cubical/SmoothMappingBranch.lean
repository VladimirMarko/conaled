import SquareKit.Internal.Cubical.SmoothDescendedAction
import SquareKit.Internal.Cubical.SmoothLeafSections
import SquareKit.Internal.Cubical.SmoothMappingRead

/-! Identify branch parameters with maps of cubical sets into the actual
point fiber, before any localization of the domain. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K B : Context.{u}} {C : Ordinary.{u}} (p : B ⟶ K) (q : C ⟶ δ K)

abbrev motive := pullback.snd q (projectionMap p)
abbrev sections := points (sectionSpace (delta p) (motive p q))
abbrev branches := points (branchSpace (delta p) (motive p q))
abbrev sectionRead (S : Over K) :=
  readMap S (𝟙 _) (Category.id_comp (projectionMap p)) (IsPullback.of_hasPullback q (projectionMap p))
abbrev branchRead (S : Over K) :=
  readMap S (includeLeaf (delta p)) (leaf_over _) (IsPullback.of_hasPullback q (projectionMap p))

variable (S : Over K)
theorem parameter_square : IsPullback (delta (pullback.fst S.hom p)) (delta (pullback.snd S.hom p))
    (delta S.hom) (delta p) :=
  IsPullback.of_forall_isPullback_app fun _ => IsPullback.of_hasPullback _ _

abbrev arguments := Over.mk (pullback.snd S.hom p ≫ p)

def branch : (S ⟶ branches p q) ≃ (arguments p S ⟶ points (Over.mk q)) :=
  let e := (parameter_square p S).isoPullback
  (branchRead p q S).trans (({
    toFun := fun y => Over.homMk (e.hom ≫ y.val) (by
      erw [Category.assoc, y.property, ← Category.assoc, IsPullback.isoPullback_hom_snd]
      rfl)
    invFun := fun z => ⟨e.inv ≫ z.left, by
      erw [Category.assoc, Over.w]
      change e.inv ≫ delta (pullback.snd S.hom p) ≫ delta p = _
      rw [← Category.assoc, IsPullback.isoPullback_inv_snd]⟩
    left_inv := fun y => Subtype.ext (e.inv_hom_id_assoc _)
    right_inv := fun z => Over.OverMorphism.ext (e.hom_inv_id_assoc _)
  } : {y : pullback (delta S.hom) (delta p) ⟶ C // y ≫ q = pullback.snd _ _ ≫ delta p} ≃
      (crisp (arguments p S) ⟶ Over.mk q)).trans (transpose _ _).symm)

theorem branch_apply (x : S ⟶ branches p q) :
    (branch p q S x).left = ((parameter_square p S).isoPullback.hom ≫
      (branchRead p q S x).val).app here := rfl
end SquareKit.Cubical.SmoothModes.Mapping
