import SquareKit.Internal.GeometricDisplay

/-! Direct image of a square. Use arbitrary cartesian representatives
so composition does not depend on the chosen pullback objects. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory Limits
universe u v w z
variable {F : Type u} {B : Type v} [Category.{w} F] [Category.{z} B]
    [HasPullbacks B] (h : GeometricMorphism F B) {X Y Z : B}
    {S : Over (h.inverseImage.obj X)} {T : Over (h.inverseImage.obj Y)}
    {U : Over (h.inverseImage.obj Z)}
    {σ : X ⟶ Y} {τ : Y ⟶ Z} {m : S.left ⟶ T.left} {n : T.left ⟶ U.left}
    (e : m ≫ T.hom = S.hom ≫ h.inverseImage.map σ)
    (k : n ≫ U.hom = T.hom ≫ h.inverseImage.map τ)

def directMap : (h.direct S).left ⟶ (h.direct T).left :=
  (h.direct_square T).lift (h.front S ≫ h.directImage.map m) ((h.direct S).hom ≫ σ) (by
    rw [Category.assoc, ← h.directImage.map_comp, e, h.directImage.map_comp,
      ← Category.assoc, (h.direct_square S).w, Category.assoc, Category.assoc]
    exact congrArg ((h.direct S).hom ≫ ·) (h.adjunction.unit.naturality σ).symm)

theorem directMap_front : h.directMap e ≫ h.front T = h.front S ≫ h.directImage.map m :=
  (h.direct_square T).lift_fst _ _ _

theorem directMap_over : h.directMap e ≫ (h.direct T).hom = (h.direct S).hom ≫ σ :=
  (h.direct_square T).lift_snd _ _ _

theorem directMap_id (S : Over (h.inverseImage.obj X)) :
    h.directMap (S := S) (T := S) (m := 𝟙 _) (σ := 𝟙 _) (by simp) = 𝟙 _ := by
  apply (h.direct_square S).hom_ext
  · rw [directMap_front, h.directImage.map_id, Category.comp_id, Category.id_comp]
  · rw [directMap_over, Category.comp_id, Category.id_comp]

theorem directMap_comp :
    h.directMap e ≫ h.directMap k =
      h.directMap (S := S) (T := U) (m := m ≫ n) (σ := σ ≫ τ) (by
        rw [Functor.map_comp, Category.assoc, k, ← Category.assoc, e, Category.assoc]) := by
  apply (h.direct_square U).hom_ext
  · rw [Category.assoc, directMap_front, ← Category.assoc, directMap_front, directMap_front,
      Functor.map_comp, Category.assoc]
  · rw [Category.assoc, directMap_over, ← Category.assoc, directMap_over, directMap_over, Category.assoc]

theorem directMap_square (b : IsPullback m S.hom T.hom (h.inverseImage.map σ)) :
    IsPullback (h.directMap b.w) (h.direct S).hom (h.direct T).hom σ := by
  apply IsPullback.of_right _ (h.directMap_over b.w) (h.direct_square T)
  erw [directMap_front, h.adjunction.unit.naturality]
  exact (h.direct_square S).paste_horiz (b.map h.directImage)

section
variable [HasPullbacks F] (σ : X ⟶ Y) (T : Over (h.inverseImage.obj Y))

abbrev projectionMap :=
  h.directMap (S := (Over.pullback (h.inverseImage.map σ)).obj T) (T := T) (σ := σ)
    (m := pullback.fst T.hom (h.inverseImage.map σ)) pullback.condition

theorem directChange_projection :
    ((h.directChange σ).hom.app T).left ≫ h.projectionMap σ T = pullback.fst (h.direct T).hom σ := by
  apply (h.direct_square T).hom_ext
  · erw [Category.assoc, projectionMap, directMap_front]
    exact h.directChange_front σ T
  · erw [Category.assoc, projectionMap, directMap_over, ← Category.assoc, Over.w]
    exact pullback.condition.symm

theorem directChange_square :
    IsPullback (h.projectionMap σ T)
      (h.direct ((Over.pullback (h.inverseImage.map σ)).obj T)).hom (h.direct T).hom σ :=
  h.directMap_square (S := (Over.pullback (h.inverseImage.map σ)).obj T) (T := T)
    (IsPullback.of_hasPullback _ _)
end
end SquareKit.Internal.GeometricMorphism
