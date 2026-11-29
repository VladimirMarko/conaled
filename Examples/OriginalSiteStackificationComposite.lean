import SquareKit.OriginalSiteStackificationArrowRecovery
import SquareKit.OriginalSiteStackificationComposite
import Examples.HomwisePrestackification

/-! Original opens controls for the composite unit. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v r w
namespace Examples.OriginalSiteStackificationComposite
open CategoryTheory Opposite TopologicalSpace SquareKit Bicategory
open SquareKit.HomwisePrestackification
open SquareKit.HomwisePrestackification.ArrowRecovery
open Examples.ArrowSheafification
open scoped Pseudofunctor.StrongTrans

example : (SquareKit.OriginalSiteStackificationComposite.completion.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (rawInput X G)).IsStack Examples.HomwisePrestackification.OriginalSite.J := inferInstance
example (U : Opens X) : IsGroupoid
    ((SquareKit.OriginalSiteStackificationComposite.completion.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (rawInput X G)).obj (.mk (op U))) := inferInstance

theorem raw_empty_identifies :
    ((SquareKit.OriginalSiteStackificationComposite.unit.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (rawInput X G)).app (.mk (op ⊥))).toFunctor.map
      (X := rawPoint X G ⊥) (Y := rawPoint X G ⊥) flip =
    ((SquareKit.OriginalSiteStackificationComposite.unit.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (rawInput X G)).app (.mk (op ⊥))).toFunctor.map
      (X := rawPoint X G ⊥) (Y := rawPoint X G ⊥) (1 : G) := by
  exact congrArg
    (OriginalSiteStackification.unitFunctor
      (prestackify Examples.HomwisePrestackification.OriginalSite.J (rawInput X G))
      Examples.HomwisePrestackification.OriginalSite.J (X := ⊥)).map
    Examples.HomwisePrestackification.OriginalSite.raw_empty_identifies

theorem raw_not_faithful :
    ¬ ((SquareKit.OriginalSiteStackificationComposite.unit.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (rawInput X G)).app (.mk (op ⊥))).toFunctor.Faithful := by
  intro h
  exact flip_ne_one (Functor.map_injective _ raw_empty_identifies)

theorem normalized_not_full :
    ¬ ((SquareKit.OriginalSiteStackificationComposite.unit.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G)).app (.mk (op ⊤))).toFunctor.Full := by
  intro h
  let q := OriginalSiteStackification.unitFunctor (prestackify Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G)) Examples.HomwisePrestackification.OriginalSite.J (X := ⊤)
  let e := OriginalSiteStackification.unitFullyFaithful (prestackify Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G)) Examples.HomwisePrestackification.OriginalSite.J (X := ⊤)
  let f := ((SquareKit.OriginalSiteStackificationComposite.unit.{0,0,0,0} Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G)).app (.mk (op ⊤))).toFunctor
  have hf := f.map_preimage (q.map Examples.HomwisePrestackification.OriginalSite.newArrow)
  apply Examples.HomwisePrestackification.OriginalSite.newArrow_not_original
  refine ⟨f.preimage (q.map Examples.HomwisePrestackification.OriginalSite.newArrow), ?_⟩
  exact e.map_injective hf

/-- The independently sized input needs sheafification only at its original arrow universe. -/
example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ Y : C, HasSheafify (J.over Y) (Type r)]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective (Type r)]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) {Y : C} (M N : F.obj (.mk (op Y))) :
    Presheaf.IsLocallyInjective (J.over Y)
      (SquareKit.OriginalSiteStackificationComposite.originalHomMap J F M N) ∧
    Presheaf.IsLocallySurjective (J.over Y)
      (SquareKit.OriginalSiteStackificationComposite.originalHomMap J F M N) :=
  ⟨inferInstance, inferInstance⟩

theorem original_raw_empty_identifies :
    (SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor
      Examples.HomwisePrestackification.OriginalSite.J (rawInput X G) ⊥).map
        (X := rawPoint X G ⊥) (Y := rawPoint X G ⊥) flip =
    (SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor
      Examples.HomwisePrestackification.OriginalSite.J (rawInput X G) ⊥).map
        (X := rawPoint X G ⊥) (Y := rawPoint X G ⊥) (1 : G) := by
  rw [SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor_map,
    SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor_map,
    Examples.HomwisePrestackification.OriginalSite.raw_empty_identifies]

theorem original_raw_not_faithful :
    ¬ (SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor
      Examples.HomwisePrestackification.OriginalSite.J (rawInput X G) ⊥).Faithful := by
  intro h
  exact flip_ne_one (Functor.map_injective _ original_raw_empty_identifies)

theorem original_normalized_not_full :
    ¬ (SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor
      Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G) ⊤).Full := by
  intro h
  let q := SquareKit.OriginalSiteStackificationComposite.correctedFiberFunctor
    Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G) ⊤
  let e := SquareKit.OriginalSiteStackificationComposite.correctedFiberFullyFaithful
    Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G) ⊤
  let f := SquareKit.OriginalSiteStackificationComposite.originalUnitFunctor
    Examples.HomwisePrestackification.OriginalSite.J (normalizedInput X G) ⊤
  have hf := f.map_preimage (q.map Examples.HomwisePrestackification.OriginalSite.newArrow)
  apply Examples.HomwisePrestackification.OriginalSite.newArrow_not_original
  refine ⟨f.preimage (q.map Examples.HomwisePrestackification.OriginalSite.newArrow), ?_⟩
  exact e.map_injective hf

end Examples.OriginalSiteStackificationComposite

namespace Examples.OriginalSiteStackificationComposite.FullReflection
open CategoryTheory Opposite Bicategory SquareKit
open SquareKit.OriginalSiteStackificationComposite
open scoped Pseudofunctor.StrongTrans
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w})
variable (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r,max u v r w}) [Q.IsStack J]

/-- Target homs need not descend to the original input's smaller hom universe. -/
example : (originalCompletion J F ⟶ Q) ≌ (enlargedInput F ⟶ Q) :=
  originalUniversalEquivalence J F Q

/-- Every modification is recovered, without an invertibility premise. -/
example (α β : originalCompletion J F ⟶ Q)
    (Γ : originalUnit J F ≫ α ⟶ originalUnit J F ≫ β) :
    ∃ Δ : α ⟶ β, originalUnit J F ◁ Δ = Γ := by
  have := originalAllTargetsPrecomp_isEquivalence J F Q
  exact ⟨(Bicategory.precomp Q (originalUnit J F)).preimage Γ,
    (Bicategory.precomp Q (originalUnit J F)).map_preimage Γ⟩

example [F.IsStack J] : originalUnit J F ≫ originalRecovery J F ≅ 𝟙 (enlargedInput F) :=
  originalRecoveryUnit J F

example [F.IsStack J] : originalRecovery J F ≫ originalUnit J F ≅ 𝟙 (originalCompletion J F) :=
  originalRecoveryCounit J F
end Examples.OriginalSiteStackificationComposite.FullReflection

namespace Examples.OriginalSiteStackificationComposite.ConcreteRecovery
open CategoryTheory Opposite TopologicalSpace SquareKit
open SquareKit.HomwisePrestackification.ArrowRecovery
open SquareKit.OriginalSiteStackificationComposite
open SquareKit.OriginalSiteStackificationComposite.ArrowRecovery
variable (X : TopCat.{0}) (G : Type) [Group G]

example (U : Opens X) (g : G) :
    rawStackBundleEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (rawInput X G) U).map g) =
      (ArrowSheafification.Completion.completedUnit X G (op U)).map
        (X := SingleObj.star G) (Y := SingleObj.star G) g :=
  raw_stack_completed_unit X G U g

example (U : Opens X) (g : ArrowSheafification.constants X G U) :
    normalizedStackBundleEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (normalizedInput X G) U).map g) =
      (ArrowSheafification.Completion.normalizedUnit X G (op U) ⋙
        SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g :=
  normalized_stack_completed_unit X G U g
end Examples.OriginalSiteStackificationComposite.ConcreteRecovery
