import SquareKit.Internal.GeometricDirectChange

/-! The two projections of a dependent direct image determine its action
on arbitrary squares, including changes of context. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory Limits
universe u v w z
variable {F : Type u} {B : Type v} [Category.{w} F] [Category.{z} B]
    [HasPullbacks B] (h : GeometricMorphism F B) {X Y : B}

abbrev direct (T : Over (h.inverseImage.obj Y)) := (h.onSlices Y).directImage.obj T
abbrev front (T : Over (h.inverseImage.obj Y)) : (h.direct T).left ⟶ h.directImage.obj T.left :=
  pullback.fst (h.directImage.map T.hom) (h.adjunction.unit.app Y)

theorem direct_square (T : Over (h.inverseImage.obj Y)) :
    IsPullback (h.front T) (h.direct T).hom (h.directImage.map T.hom) (h.adjunction.unit.app Y) :=
  IsPullback.of_hasPullback _ _

theorem transpose_front (S : Over Y) (T : Over (h.inverseImage.obj Y))
    (f : (Over.post h.inverseImage).obj S ⟶ T) :
    ((h.onSlices Y).adjunction.homEquiv S T f).left ≫ h.front T =
      h.adjunction.homEquiv S.left T.left f.left := by
  change ((Over.postAdjunctionLeft h.adjunction).homEquiv S T f).left ≫ h.front T = _
  unfold Over.postAdjunctionLeft
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv, Equiv.trans_apply]
  unfold Over.mapPullbackAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  simp [front]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp [Over.postAdjunctionRight]

variable (σ : X ⟶ Y) [HasPullbacks F] (T : Over (h.inverseImage.obj Y))

theorem directChange_front :
    ((h.directChange σ).hom.app T).left ≫ h.front ((Over.pullback (h.inverseImage.map σ)).obj T) ≫
      h.directImage.map (pullback.fst T.hom (h.inverseImage.map σ)) =
      pullback.fst (h.direct T).hom σ ≫ h.front T := by
  let A := (Over.pullback σ).obj (h.direct T)
  let a := (Over.mapPullbackAdj σ).comp (h.onSlices Y).adjunction
  let f := (a.homEquiv A T).symm (𝟙 _)
  have e := h.directChange_transpose σ A T f
  dsimp only at e
  rw [show a.homEquiv A T f = 𝟙 _ from (a.homEquiv A T).apply_symm_apply _, Category.id_comp] at e
  erw [e, Adjunction.comp_homEquiv, Equiv.trans_apply, ← Category.assoc, transpose_front]
  rw [← h.adjunction.homEquiv_naturality_right]
  have k : (h.onSlices Y).adjunction.homEquiv ((Over.map σ).obj A) T f =
      ((Over.mapPullbackAdj σ).homEquiv A (h.direct T)).symm (𝟙 _) := by
    unfold f a
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  have w := h.transpose_front ((Over.map σ).obj A) T f
  rw [k] at w
  unfold Over.mapPullbackAdj at w ⊢
  rw [Adjunction.mkOfHomEquiv_homEquiv] at w ⊢
  simp only [Equiv.coe_fn_mk]
  erw [pullback.lift_fst]
  change h.adjunction.homEquiv _ _ (𝟙 _ ≫ f.left) = _
  erw [Category.id_comp]
  simpa using w.symm
end SquareKit.Internal.GeometricMorphism
