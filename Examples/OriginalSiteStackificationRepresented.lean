import SquareKit.OriginalSiteStackificationRepresented
import Examples.SheafGroupoidOriginalSite

/-! Consumers of the full original-site represented comparison. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.OriginalSiteStackificationRepresented
open CategoryTheory Opposite Bicategory SquareKit
open SquareKit.SheafGroupoid
open scoped Pseudofunctor.StrongTrans
attribute [local instance] OriginalSite.presentation_isPrestack
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G : Operations J) [G.Laws]

example : Bicategory.Equivalence (OriginalSite.completion G) (OriginalSite.pseudofunctor G) :=
  OriginalSite.completionEquivalence G

example :
    OriginalSiteStackification.unit.{u,v,0,max (u+1) (v+1)} J (OriginalSite.presentation G) ≫
      OriginalSite.comparison G ≅ OriginalSite.unit G :=
  OriginalSite.comparisonUnit G

variable (T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v,max (u+1) (v+1)}) [T.IsStack J]

example : (OriginalSite.pseudofunctor G ⟶ T) ≌ (OriginalSite.presentation G ⟶ T) :=
  OriginalSite.universalEquivalence G T

example (α β : OriginalSite.pseudofunctor G ⟶ T)
    (Γ : OriginalSite.unit G ≫ α ⟶ OriginalSite.unit G ≫ β) :
    ∃ Δ : α ⟶ β, OriginalSite.unit G ◁ Δ = Γ :=
  ⟨(Bicategory.precomp T (OriginalSite.unit G)).preimage Γ,
    (Bicategory.precomp T (OriginalSite.unit G)).map_preimage Γ⟩

section Concrete
open TopologicalSpace
variable (X : TopCat.{0}) (H : Type) [Group H]

/-- The comparison recovers the same regular-bundle arrow used by the concrete #729 unit. -/
example (U : Opens X) (g : LocallyConstant U H) :
    (((OriginalSiteStackification.unit.{0,0,0,1} (LocallyConstantSheaf.site X)
        (OriginalSite.presentation (ArrowSheafification.Completion.operations X H))) ≫
      OriginalSite.comparison (ArrowSheafification.Completion.operations X H)).app
        (.mk (op U))).toFunctor.map (ArrowSheafification.Completion.loop X H (op U) g) ≫
      ((OriginalSite.comparisonUnit (ArrowSheafification.Completion.operations X H)).hom.as.app
        (.mk (op U))).toNatTrans.app (ArrowSheafification.Completion.point X H (op U)) =
    ((OriginalSite.comparisonUnit (ArrowSheafification.Completion.operations X H)).hom.as.app
      (.mk (op U))).toNatTrans.app (ArrowSheafification.Completion.point X H (op U)) ≫
      (Bundle.regularFunctor (ArrowSheafification.Completion.operations X H)).map
        (ArrowSheafification.Completion.loop X H (op U) g) :=
  ((OriginalSite.comparisonUnit (ArrowSheafification.Completion.operations X H)).hom.as.app
    (.mk (op U))).toNatTrans.naturality (ArrowSheafification.Completion.loop X H (op U) g)
end Concrete
end Examples.OriginalSiteStackificationRepresented
