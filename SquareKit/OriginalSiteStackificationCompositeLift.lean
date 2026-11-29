import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! Coherent enlargement of both fiber universes. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Bicategory
universe a b r w
attribute [local instance] uliftCategory

abbrev Lift (D : Cat.{r,w}) := ULiftHom.{a} (ULift.{b} D)

instance liftCategory (D : Cat.{r,w}) : Category.{max a r} (Lift.{a,b} D) :=
  ULiftHom.category

def liftEquivalence (D : Cat.{r,w}) : D ≌ Lift.{a,b} D :=
  ULiftHomULiftCategory.equiv D

def liftFunctor {D E : Cat.{r,w}} (f : D ⟶ E) : Lift.{a,b} D ⥤ Lift.{a,b} E :=
  (liftEquivalence D).inverse ⋙ f.toFunctor ⋙ (liftEquivalence E).functor

def liftNatTrans {D E : Cat.{r,w}} {f g : D ⟶ E} (η : f ⟶ g) :
    liftFunctor.{a,b} f ⟶ liftFunctor.{a,b} g where
  app x := ⟨η.toNatTrans.app x.objDown.down⟩
  naturality x y h := by
    apply ULift.ext
    exact η.toNatTrans.naturality h.down

def liftIdIso (D : Cat.{r,w}) : liftFunctor.{a,b} (𝟙 D) ≅ 𝟭 (Lift.{a,b} D) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)

def liftCompIso {D E K : Cat.{r,w}} (f : D ⟶ E) (g : E ⟶ K) :
    liftFunctor.{a,b} (f ≫ g) ≅ liftFunctor.{a,b} f ⋙ liftFunctor.{a,b} g :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)

def liftCat : Cat.{r,w} ⥤ᵖ Cat.{max a r,max b w} where
  obj D := Cat.of (Lift.{a,b} D)
  map f := (liftFunctor f).toCatHom
  map₂ η := (liftNatTrans η).toCatHom₂
  map₂_id f := by
    ext x
    rfl
  map₂_comp η θ := by
    ext x
    rfl
  mapId D := Cat.Hom.isoMk (liftIdIso D)
  mapComp f g := Cat.Hom.isoMk (liftCompIso f g)
  map₂_whisker_left := by
    intro D E K f g h η
    ext x
    simp [liftNatTrans, liftCompIso, liftFunctor, liftEquivalence]
    apply ULift.ext
    simp [ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor]
  map₂_whisker_right η h := by
    ext x
    simp [liftNatTrans, liftCompIso, liftFunctor, liftEquivalence]
    apply ULift.ext
    simp [ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor]
  map₂_associator f g h := by
    ext x
    simp [liftNatTrans, liftCompIso, liftFunctor, liftEquivalence]
    apply ULift.ext
    simp [ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor]
    rfl
  map₂_left_unitor f := by
    ext x
    simp [liftNatTrans, liftCompIso, liftIdIso, liftFunctor, liftEquivalence]
    apply ULift.ext
    simp [ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor]
    rfl
  map₂_right_unitor f := by
    ext x
    simp [liftNatTrans, liftCompIso, liftIdIso, liftFunctor, liftEquivalence]
    apply ULift.ext
    simp [ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor]
    rfl

universe u v
open Opposite
open scoped Pseudofunctor.StrongTrans
variable {C : Type u} [Category.{v} C]

abbrev liftInput (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) := F.comp (liftCat.{a,b})

def liftStrong {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}} (α : F ⟶ G) :
    liftInput.{a,b} F ⟶ liftInput.{a,b} G where
  app X := (liftFunctor (α.app X)).toCatHom
  naturality f := (liftCat.mapComp (F.map f) (α.app _)).symm ≪≫
    liftCat.map₂Iso (α.naturality f) ≪≫ liftCat.mapComp (α.app _) (G.map f)
  naturality_naturality {x y f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext z
    simp [liftInput, liftCat, liftFunctor, liftNatTrans, liftIdIso, liftCompIso,
      liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    apply ULift.ext
    change (𝟙 _ ≫ (α.naturality (𝟙 X)).hom.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z)) ≫
      (G.mapId X).hom.toNatTrans.app ((α.app X).toFunctor.obj (ULift.down (ULiftHom.objDown.{max w b,a} z)))) =
      (α.app X).toFunctor.map ((F.mapId X).hom.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z))) ≫
        (α.app X).toFunctor.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp]
    have h := congrArg (fun k => k.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z))) (α.naturality_id X)
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Category.comp_id, Category.id_comp, Functor.map_id, Category.assoc, eqToHom_refl] using! h
  naturality_comp {A B D} f g := by
    ext z
    simp [liftInput, liftCat, liftFunctor, liftNatTrans, liftIdIso, liftCompIso,
      liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    apply ULift.ext
    change (𝟙 _ ≫ (α.naturality (f ≫ g)).hom.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z)) ≫
      (G.mapComp f g).hom.toNatTrans.app ((α.app A).toFunctor.obj (ULift.down (ULiftHom.objDown.{max w b,a} z)))) =
      (α.app D).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z))) ≫
        (α.app D).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
        (α.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj (ULift.down (ULiftHom.objDown.{max w b,a} z))) ≫
        (G.map g).toFunctor.map (𝟙 _) ≫
        (G.map g).toFunctor.map ((α.naturality f).hom.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z)))
    simp only [Functor.map_id, Category.id_comp]
    have h := congrArg (fun k => k.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z))) (α.naturality_comp f g)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
      Category.comp_id, Category.id_comp] at h
    convert h using 1 <;> simp

end SquareKit.OriginalSiteStackificationComposite
