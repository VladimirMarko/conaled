import SquareKit.Internal.GeometricAction

/-! Compare successive dependent direct images with the direct image
of the composite. Both projections specify the comparison. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Internal.GeometricMorphism
open CategoryTheory Limits
universe u v w u' v' w'
variable {F : Type u} {B : Type v} {C : Type w}
    [Category.{u'} F] [Category.{v'} B] [Category.{w'} C]
    [HasPullbacks B] [HasPullbacks C] (h : GeometricMorphism F B) (g : GeometricMorphism B C)
    {X Y : C} (T : Over ((h.comp g).inverseImage.obj Y))

abbrev twice := g.direct (h.direct (Y := g.inverseImage.obj Y) T)

theorem composite_square :
    IsPullback (g.front (h.direct T) ≫ g.directImage.map (h.front T)) (h.twice g T).hom
      ((h.comp g).directImage.map T.hom) ((h.comp g).adjunction.unit.app Y) := by
  have l := (g.direct_square (h.direct (Y := g.inverseImage.obj Y) T)).paste_horiz
    ((h.direct_square T).map g.directImage)
  erw [show (h.comp g).adjunction = g.adjunction.comp h.adjunction from rfl, Adjunction.comp_unit_app]
  exact l

def directComp : h.twice g T ≅ (h.comp g).direct T :=
  Over.isoMk (h.composite_square g T).isoPullback (h.composite_square g T).isoPullback_hom_snd

theorem directComp_front :
    (h.directComp g T).hom.left ≫ (h.comp g).front T =
      g.front (h.direct T) ≫ g.directImage.map (h.front T) :=
  (h.composite_square g T).isoPullback_hom_fst

variable {T} {S : Over ((h.comp g).inverseImage.obj X)} {σ : X ⟶ Y}
    {m : S.left ⟶ T.left} (e : m ≫ T.hom = S.hom ≫ (h.comp g).inverseImage.map σ)

theorem directComp_natural :
    (h.directComp g S).hom.left ≫ (h.comp g).directMap e =
      g.directMap (h.directMap_over (σ := g.inverseImage.map σ) (S := S) (T := T) e) ≫
        (h.directComp g T).hom.left := by
  apply ((h.comp g).direct_square T).hom_ext
  · erw [Category.assoc, directMap_front, ← Category.assoc, directComp_front, Category.assoc,
      Category.assoc, directComp_front, ← Category.assoc (g.directMap _), directMap_front, Category.assoc,
      ← g.directImage.map_comp (h.directMap _), directMap_front, g.directImage.map_comp]
    rfl
  · erw [Category.assoc, directMap_over, ← Category.assoc, Over.w, Category.assoc, Over.w, directMap_over]
end SquareKit.Internal.GeometricMorphism
