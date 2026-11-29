import SquareKit.OriginalSiteStackificationReflection
import Examples.HomwisePrestackification

/-! Ordinary completion fills the original empty-cover and joint-cover object gaps. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace Examples.OriginalSiteStackification
open CategoryTheory Opposite Bicategory
open SquareKit.OriginalSiteStackification

section Universes
universe u v r w t
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [P.IsPrestack J]

example : (presentationPseudofunctor P J).IsStack J :=
  presentationIsStack.{u,v,r,w} J P

example [∀ X : C, IsGroupoid (P.obj (.mk (op X)))] (X : C) :
    IsGroupoid ((presentationPseudofunctor P J).obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid (Presentation P J X))

/-- The cover index universe is independent of the output fiber universe. -/
example {X : C} {I : Type t} {U : I → C} (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ J X) :
    (presentationPseudofunctor P J).obj (.mk (op X)) ≌
      (presentationPseudofunctor P J).DescentData f :=
  completionEquivalence.{u,v,r,w,t} J P f hf

open scoped Pseudofunctor.StrongTrans
variable (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [Q.IsStack J]

/-- This is the full native category of transformations and modifications. -/
example : (presentationPseudofunctor P J ⟶ Q) ≌ (P ⟶ Q) :=
  universalEquivalence.{u,v,r,w} J

/-- Every modification, with no invertibility hypothesis, is recovered by precomposition. -/
example {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ) :
    ∃ Δ : β ⟶ γ, (Bicategory.precomp Q (unit.{u,v,r,w} J P)).map Δ = Γ :=
  (Bicategory.precomp Q (unit.{u,v,r,w} J P)).map_surjective Γ

example : unit.{u,v,r,w} J Q ≫ recovery.{u,v,r,w} J Q ≅ 𝟙 Q :=
  recoveryUnitIso.{u,v,r,w} J Q

example : recovery.{u,v,r,w} J Q ≫ unit.{u,v,r,w} J Q ≅
    𝟙 (presentationPseudofunctor Q J) := recoveryCounit.{u,v,r,w} J Q

end Universes

namespace WeakIsotropy
private theorem preserves_noncommuting {D E : Type*} [Category D] [Category E] (L : D ⥤ E)
    (hL : L.FullyFaithful) {d : D} (p q : d ⟶ d) (hne : p ≫ q ≠ q ≫ p) :
    L.map p ≫ L.map q ≠ L.map q ≫ L.map p := by
  intro h
  apply hne
  apply hL.map_injective
  rw [L.map_comp, L.map_comp]
  exact h

open Examples.HomwisePrestackification.WeakAction

abbrev isotropyInput : LocallyDiscrete Baseᵒᵖ ⥤ᵖ Cat.{0,0} :=
  ((Functor.const Baseᵒᵖ).obj (Cat.of B)).toPseudofunctor'

def completedA := unitMap isotropyInput ⊥ (X := point) a
def completedB := unitMap isotropyInput ⊥ (X := point) b

/-- Noncommuting isotropy survives actual original-site object completion. -/
theorem completed_noncommuting : completedA ≫ completedB ≠ completedB ≫ completedA :=
  preserves_noncommuting (unitFunctor isotropyInput ⊥ (X := point))
    (unitFullyFaithful isotropyInput ⊥ (X := point)) a b noncommuting_arrows

end WeakIsotropy

namespace OriginalOpens
open Examples.HomwisePrestackification.OriginalSite
open SquareKit.HomwisePrestackification

abbrev emptyCorrected := prestackify J emptyInput
abbrev jointCorrected := prestackify J partialInput

/-- The same original-site inputs previously checked as non-effective are now stacks. -/
example : (presentationPseudofunctor emptyCorrected J).IsStack J :=
  presentationIsStack.{0,0,0,0} J emptyCorrected

example : (presentationPseudofunctor jointCorrected J).IsStack J :=
  presentationIsStack.{0,0,0,0} J jointCorrected

/-- Empty descent creates an object over the original empty open. -/
def emptyObject := familyPresentation emptyCorrected J emptyCover empty_covering emptyDescent

/-- The two singleton opens glue over their original joint cover. -/
def jointObject := familyPresentation jointCorrected J jointCover joint_covering correctedJointDescent

/-- Recovery compares actual canonical descent with the actual image of the input cocycle. -/
def emptyRecovery :
    ((presentationPseudofunctor emptyCorrected J).toDescentData emptyCover).obj emptyObject ≅
      (SquareKit.StackDescentTransformation.map
        (SquareKit.OriginalSiteStackification.unit.{0,0,0,0} J emptyCorrected) emptyCover).obj emptyDescent :=
  familyUnitEffectiveness.{0,0,0,0,0} J emptyCorrected emptyCover empty_covering emptyDescent

def jointRecovery :
    ((presentationPseudofunctor jointCorrected J).toDescentData jointCover).obj jointObject ≅
      (SquareKit.StackDescentTransformation.map
        (SquareKit.OriginalSiteStackification.unit.{0,0,0,0} J jointCorrected) jointCover).obj correctedJointDescent :=
  familyUnitEffectiveness.{0,0,0,0,0} J jointCorrected jointCover joint_covering correctedJointDescent

example : ¬ emptyCorrected.IsStack J := empty_corrected_not_stack
example : ¬ jointCorrected.IsStack J := joint_corrected_not_stack

end OriginalOpens
end Examples.OriginalSiteStackification
