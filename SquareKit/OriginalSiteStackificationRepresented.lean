import SquareKit.SheafGroupoidOriginalSiteMorphisms
import SquareKit.OriginalSiteStackificationReflection
import SquareKit.OriginalSiteStackificationPointwise
/-! The direct completion agrees with original-site represented principal bundles. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.OriginalSite
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G : Operations J) [G.Laws]
attribute [local instance] isStack presentation_isPrestack

/-- Direct original-site descent completion of the represented prestack. -/
abbrev completion := OriginalSiteStackification.presentationPseudofunctor (presentation G) J

/-- Glue the actual regular-bundle images of each representing descent datum. -/
def comparison : completion G ⟶ pseudofunctor G :=
  OriginalSiteStackification.extension.{u,v,0,max (u+1) (v+1)} J (unit G)

/-- The comparison agrees coherently with the existing regular-bundle unit. -/
def comparisonUnit :
    OriginalSiteStackification.unit.{u,v,0,max (u+1) (v+1)} J (presentation G) ≫ comparison G ≅
      unit G :=
  OriginalSiteStackification.extensionRecovery.{u,v,0,max (u+1) (v+1)} J (unit G)

/-- All principal bundles and their equivariant arrows are recovered in each fiber. -/
def comparisonEquivalence (X : C) :
    CategoryTheory.Equivalence ((completion G).obj (.mk (op X))) ((pseudofunctor G).obj (.mk (op X))) :=
  OriginalSiteStackification.comparisonEquivalence.{u,v,0,max (u+1) (v+1)} J (unit G)
    (unitFullyFaithful G) (fun _U P =>
      ⟨localPresentationSieve G P, localPresentationSieve_mem G P, fun i => i.property⟩) X

instance comparison_isEquivalence (X : LocallyDiscrete Cᵒᵖ) :
    ((comparison G).app X).toFunctor.IsEquivalence :=
  (comparisonEquivalence G X.as.unop).isEquivalence_functor

/-- The fiber equivalences assemble into a native coherent equivalence. -/
def completionEquivalence : Bicategory.Equivalence (completion G) (pseudofunctor G) :=
  OriginalSiteStackificationComposite.pointwiseEquivalence (comparison G)

variable (T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v,max (u+1) (v+1)}) [T.IsStack J]
instance unitPrecomp_isEquivalence : (Bicategory.precomp T (unit G)).IsEquivalence := by
  have : (Bicategory.precomp T (comparison G)).IsEquivalence :=
    OriginalSiteStackificationComposite.pointwisePrecomp_isEquivalence _ T
  have : (Bicategory.precomp T
      (OriginalSiteStackification.unit.{u,v,0,max (u+1) (v+1)} J (presentation G))).IsEquivalence :=
    OriginalSiteStackification.unitPrecomp_isEquivalence.{u,v,0,max (u+1) (v+1)} J
      (P := presentation G) (Q := T)
  let e : Bicategory.precomp T (unit G) ≅ Bicategory.precomp T (comparison G) ⋙
      Bicategory.precomp T (OriginalSiteStackification.unit.{u,v,0,max (u+1) (v+1)} J (presentation G)) :=
    (Bicategory.precomposing (presentation G) (pseudofunctor G) T).mapIso (comparisonUnit G).symm ≪≫
      Bicategory.associatorNatIsoRight
        (OriginalSiteStackification.unit.{u,v,0,max (u+1) (v+1)} J (presentation G)) (comparison G) T
  exact Functor.isEquivalence_of_iso e.symm

/-- The actual represented unit reflects full mapping categories on the original site. -/
def universalEquivalence : (pseudofunctor G ⟶ T) ≌ (presentation G ⟶ T) :=
  (Bicategory.precomp T (unit G)).asEquivalence

@[simp] theorem universalEquivalence_functor :
    (universalEquivalence G T).functor = Bicategory.precomp T (unit G) := rfl
end SquareKit.SheafGroupoid.OriginalSite
