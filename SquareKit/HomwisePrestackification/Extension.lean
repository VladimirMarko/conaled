import SquareKit.HomwisePrestackification.ExtensionHoms

/-! # Extension of native strong transformations -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open Internal StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable {F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}}
variable (α : F ⟶ T) [T.IsPrestack J]

/-- Every native strong transformation into a prestack extends. -/
def extension : prestackify J F ⟶ T where
  app X := (extensionComponent J α X.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (extensionComparison J α f.as.unop)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext M
    have h := congrArg (fun k => k.toNatTrans.app M.obj) (α.naturality_id X)
    simp [extensionComparison, extensionComponent, prestackify, restrictionIdIso,
      inputId, comparison, component]
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Category.comp_id,
      Category.id_comp, eqToHom_refl] using! h
  naturality_comp f g := by
    ext M
    have h := congrArg (fun k => k.toNatTrans.app M.obj) (α.naturality_comp f g)
    simp [extensionComparison, extensionComponent, prestackify, restrictionCompIso,
      inputComp, Pseudofunctor.mapComp'_eq_mapComp, comparison, component]
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Category.comp_id,
      Category.id_comp, eqToHom_refl] using! h

@[simp]
theorem extension_app_obj (X : C) (M : Fiber J F X) :
    (component (extension J α) X).obj M = (component α X).obj M.obj := rfl

@[simp]
theorem extension_app_map {X : C} {M N : F.obj (.mk (op X))}
    (f : ofObj J F M ⟶ ofObj J F N) :
    (component (extension J α) X).map f = extendArrow J α f := rfl

/-- Recovery on the input is by identity object components and the actual unit. -/
def extensionComponentRecovery (X : C) :
    unitFunctor J F X ⋙ component (extension J α) X ≅ component α X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    change extendArrow J α (unitHom J F f) ≫ 𝟙 _ = 𝟙 _ ≫ (component α X).map f
    rw [extendArrow_unit, Category.comp_id, Category.id_comp])

/-- The original full strong transformation is recovered along the unit. -/
def extensionRecovery : unit J F ≫ extension J α ≅ α :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (extensionComponentRecovery J α X.as.unop)) (by
      intro X Y f
      ext M
      simp [extensionComponentRecovery, comparison, component, unit, unitComparison,
        extension, extensionComparison, extensionComponent]
      erw [extendArrow_id]
      exact (Category.id_comp _).symm)

end SquareKit.HomwisePrestackification
