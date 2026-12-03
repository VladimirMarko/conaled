import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-! The full smooth finite-presentation indexing category and geometric base change.
All morphisms over the base are retained. No topology or motivic localization is imposed. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Motivic
universe u

/-- Smooth finite presentation: smoothness supplies the local condition; the
quasi-compact and quasi-separated conditions are retained globally. -/
def smoothFP : MorphismProperty Scheme.{u} := @Smooth ⊓ (@QuasiCompact ⊓ @QuasiSeparated)

instance : smoothFP.IsStableUnderComposition := by unfold smoothFP; infer_instance
instance : smoothFP.IsMultiplicative where
  id_mem _ := ⟨inferInstance, inferInstance, inferInstance⟩
instance : smoothFP.IsStableUnderBaseChange := by unfold smoothFP; infer_instance

/-- All smooth finitely presented objects, with every morphism over `S`. -/
abbrev SmoothSite (S : Scheme.{u}) := smoothFP.Over ⊤ S

namespace SmoothSite
variable {S T U V : Scheme.{u}}
instance (X : SmoothSite S) : Smooth X.hom := X.prop.1
instance (X : SmoothSite S) : QuasiCompact X.hom := X.prop.2.1
instance (X : SmoothSite S) : QuasiSeparated X.hom := X.prop.2.2
instance (X : SmoothSite S) : LocallyOfFinitePresentation X.hom := inferInstance

/-- Bundle a native smooth finitely presented morphism. -/
def mk {X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [QuasiCompact f] [QuasiSeparated f] :
    SmoothSite S := MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance, inferInstance⟩

/-- Geometric base change along an arbitrary scheme morphism. -/
abbrev baseChange (f : T ⟶ S) : SmoothSite S ⥤ SmoothSite T :=
  MorphismProperty.Over.pullback smoothFP ⊤ f

/-- The native comparison from one pullback to two successive pullbacks. -/
abbrev baseChangeComp (f : T ⟶ S) (g : U ⟶ T) :
    baseChange (g ≫ f) ≅ baseChange f ⋙ baseChange g :=
  MorphismProperty.Over.pullbackComp g f

/-- Identity base change is canonically the identity, by its first projection. -/
def baseChangeId (S : Scheme.{u}) : baseChange (𝟙 S) ≅ 𝟭 (SmoothSite S) :=
  NatIso.ofComponents
    (fun X ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst X.hom (𝟙 S)))
      (by simpa using pullback.condition (f := X.hom) (g := 𝟙 S)))
    (by intro X Y k; apply MorphismProperty.Over.Hom.ext; simp [baseChange])

@[reassoc (attr := simp)]
lemma baseChangeComp_fst (f : T ⟶ S) (g : U ⟶ T) (X : SmoothSite S) :
    ((baseChangeComp f g).hom.app X).left ≫
      pullback.fst (pullback.snd X.hom f) g ≫ pullback.fst X.hom f =
        pullback.fst X.hom (g ≫ f) := by simp [baseChangeComp]

@[reassoc (attr := simp)]
lemma baseChangeComp_snd (f : T ⟶ S) (g : U ⟶ T) (X : SmoothSite S) :
    ((baseChangeComp f g).hom.app X).left ≫
      pullback.snd (pullback.snd X.hom f) g = pullback.snd X.hom (g ≫ f) := by
  simp [baseChangeComp]

@[simp]
lemma baseChangeId_left (X : SmoothSite S) :
    ((baseChangeId S).hom.app X).left = pullback.fst X.hom (𝟙 S) := rfl
/-- Reassociation of the base morphism uses the native pullback comparison. -/
abbrev baseChangeCongr {f g : T ⟶ S} (e : f = g) : baseChange f ≅ baseChange g :=
  MorphismProperty.Over.pullbackCongr e

/-- The two expansions of a triple base change agree, including reassociation. -/
lemma baseChange_triple (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (X : SmoothSite S) :
    (baseChangeComp (g ≫ f) h).hom.app X ≫
      (baseChange h).map ((baseChangeComp f g).hom.app X) =
    (baseChangeCongr (Category.assoc h g f).symm).hom.app X ≫
      (baseChangeComp f (h ≫ g)).hom.app X ≫
        (baseChangeComp g h).hom.app ((baseChange f).obj X) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [baseChange, baseChangeComp, baseChangeCongr,
        MorphismProperty.Over.pullbackCongr, Category.assoc]
    · simp [baseChange, baseChangeComp, baseChangeCongr,
        MorphismProperty.Over.pullbackCongr, Category.assoc]
  · simp [baseChange, baseChangeComp, baseChangeCongr,
      MorphismProperty.Over.pullbackCongr, Category.assoc]

/-- Removing identity base change at the new base agrees with its unit comparison. -/
lemma baseChange_unit_left (f : T ⟶ S) (X : SmoothSite S) :
    (baseChangeComp f (𝟙 T)).hom.app X ≫
      (baseChangeId T).hom.app ((baseChange f).obj X) =
    (baseChangeCongr (Category.id_comp f)).hom.app X := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext <;>
    simp [baseChangeComp, baseChangeCongr, MorphismProperty.Over.pullbackCongr,
      baseChangeId, Category.assoc, pullback.condition]

/-- Removing identity base change at the old base agrees with its unit comparison. -/
lemma baseChange_unit_right (f : T ⟶ S) (X : SmoothSite S) :
    (baseChangeComp (𝟙 S) f).hom.app X ≫
      (baseChange f).map ((baseChangeId S).hom.app X) =
    (baseChangeCongr (Category.comp_id f)).hom.app X := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext <;>
    simp [baseChange, baseChangeComp, baseChangeCongr,
      MorphismProperty.Over.pullbackCongr, baseChangeId, Category.assoc]
end SmoothSite
end AlgebraicGeometry.Motivic
