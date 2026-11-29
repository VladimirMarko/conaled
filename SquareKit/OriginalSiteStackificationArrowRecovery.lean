import SquareKit.OriginalSiteStackificationCompositeReflection
import SquareKit.HomwisePrestackification.ArrowRecovery
/-! The concrete arrow-correction units survive original-site object descent. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.OriginalSiteStackificationComposite.ArrowRecovery
open CategoryTheory Opposite TopologicalSpace
open HomwisePrestackification
open HomwisePrestackification.ArrowRecovery
open scoped Pseudofunctor.StrongTrans
variable (X : TopCat.{0}) (G : Type) [Group G]

abbrev rawStack := originalCompletion (LocallyConstantSheaf.site X) (rawInput X G)
abbrev normalizedStack := originalCompletion (LocallyConstantSheaf.site X) (normalizedInput X G)
abbrev rawStackPoint (U : Opens X) :=
  (originalUnitFunctor (LocallyConstantSheaf.site X) (rawInput X G) U).obj (rawPoint X G U)
abbrev normalizedStackPoint (U : Opens X) :=
  (originalUnitFunctor (LocallyConstantSheaf.site X) (normalizedInput X G) U).obj (normalizedPoint X G U)

/-- Every arrow between raw-unit images has exactly one locally constant label. -/
def rawStackLabelEquiv (U : Opens X) :
    (rawStackPoint X G U ⟶ rawStackPoint X G U) ≃ LocallyConstant U G :=
  (correctedFiberFullyFaithful (LocallyConstantSheaf.site X) (rawInput X G) U).homEquiv.symm.trans
    (rawLabelEquiv X G U)

/-- Normalization retains the same complete set of corrected arrows. -/
def normalizedStackLabelEquiv (U : Opens X) :
    (normalizedStackPoint X G U ⟶ normalizedStackPoint X G U) ≃ LocallyConstant U G :=
  (correctedFiberFullyFaithful (LocallyConstantSheaf.site X) (normalizedInput X G) U).homEquiv.symm.trans
    (normalizedLabelEquiv X G U)

/-- The actual raw composite unit retains the original constant-label map. -/
theorem raw_stack_unit (U : Opens X) (g : G) :
    rawStackLabelEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (rawInput X G) U).map g) =
      LocallyConstant.const U g := by
  rw [originalUnitFunctor_map]
  change rawLabelEquiv X G U
    (((correctedFiberFullyFaithful _ _ U).homEquiv).symm
      ((correctedFiberFullyFaithful _ _ U).homEquiv (unitHom _ _ g))) = _
  rw [Equiv.symm_apply_apply]
  exact raw_unit X G U g

/-- The actual normalized composite unit retains the original inclusion. -/
theorem normalized_stack_unit (U : Opens X) (g : ArrowSheafification.constants X G U) :
    normalizedStackLabelEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (normalizedInput X G) U).map g) = g.val := by
  rw [originalUnitFunctor_map]
  change normalizedLabelEquiv X G U
    (((correctedFiberFullyFaithful _ _ U).homEquiv).symm
      ((correctedFiberFullyFaithful _ _ U).homEquiv (unitHom _ _ g))) = _
  rw [Equiv.symm_apply_apply]
  exact normalized_unit X G U g

/-- All arrows at the raw-unit image agree with regular principal-bundle arrows. -/
def rawStackBundleEquiv (U : Opens X) :
    (rawStackPoint X G U ⟶ rawStackPoint X G U) ≃
      ((SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).obj
        (ArrowSheafification.Completion.point X G (op U)) ⟶
       (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).obj
        (ArrowSheafification.Completion.point X G (op U))) :=
  ((rawStackLabelEquiv X G U).trans (ArrowSheafification.Completion.loopEquiv X G (op U))).trans
    (SheafGroupoid.Bundle.regularFullyFaithful (ArrowSheafification.Completion.operations X G)).homEquiv

/-- All arrows at the normalized-unit image agree with regular principal-bundle arrows. -/
def normalizedStackBundleEquiv (U : Opens X) :
    (normalizedStackPoint X G U ⟶ normalizedStackPoint X G U) ≃
      ((SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).obj
        (ArrowSheafification.Completion.point X G (op U)) ⟶
       (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).obj
        (ArrowSheafification.Completion.point X G (op U))) :=
  ((normalizedStackLabelEquiv X G U).trans (ArrowSheafification.Completion.loopEquiv X G (op U))).trans
    (SheafGroupoid.Bundle.regularFullyFaithful (ArrowSheafification.Completion.operations X G)).homEquiv

/-- The new composite and the existing represented bundle unit agree on every raw arrow. -/
theorem raw_stack_completed_unit (U : Opens X) (g : G) :
    rawStackBundleEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (rawInput X G) U).map g) =
      (ArrowSheafification.Completion.completedUnit X G (op U)).map
        (X := SingleObj.star G) (Y := SingleObj.star G) g := by
  change (SheafGroupoid.Bundle.regularFunctor _).map
    (ArrowSheafification.Completion.loop X G (op U) (rawStackLabelEquiv X G U _)) = _
  rw [raw_stack_unit]
  rfl

/-- The new composite and the existing bundle unit agree on every normalized arrow. -/
theorem normalized_stack_completed_unit (U : Opens X) (g : ArrowSheafification.constants X G U) :
    normalizedStackBundleEquiv X G U
      ((originalUnitFunctor (LocallyConstantSheaf.site X) (normalizedInput X G) U).map g) =
      (ArrowSheafification.Completion.normalizedUnit X G (op U) ⋙
        SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g := by
  change (SheafGroupoid.Bundle.regularFunctor _).map
    (ArrowSheafification.Completion.loop X G (op U) (normalizedStackLabelEquiv X G U _)) = _
  rw [normalized_stack_unit]
  rfl

theorem raw_stack_label_comp (U : Opens X)
    (f g : rawStackPoint X G U ⟶ rawStackPoint X G U) :
    rawStackLabelEquiv X G U (f ≫ g) =
      rawStackLabelEquiv X G U g * rawStackLabelEquiv X G U f := by
  let h := correctedFiberFullyFaithful (LocallyConstantSheaf.site X) (rawInput X G) U
  obtain ⟨a, rfl⟩ := h.homEquiv.surjective f
  obtain ⟨b, rfl⟩ := h.homEquiv.surjective g
  change rawLabelEquiv X G U (h.preimage (h.homEquiv a ≫ h.homEquiv b)) = _
  change rawLabelEquiv X G U (h.preimage ((correctedFiberFunctor _ _ U).map a ≫
    (correctedFiberFunctor _ _ U).map b)) = _
  rw [← CategoryTheory.Functor.map_comp, h.preimage_map]
  simpa [rawStackLabelEquiv, h, Equiv.trans_apply, Functor.FullyFaithful.homEquiv] using! raw_label_comp X G U a b

theorem normalized_stack_label_comp (U : Opens X)
    (f g : normalizedStackPoint X G U ⟶ normalizedStackPoint X G U) :
    normalizedStackLabelEquiv X G U (f ≫ g) =
      normalizedStackLabelEquiv X G U g * normalizedStackLabelEquiv X G U f := by
  let h := correctedFiberFullyFaithful (LocallyConstantSheaf.site X) (normalizedInput X G) U
  obtain ⟨a, rfl⟩ := h.homEquiv.surjective f
  obtain ⟨b, rfl⟩ := h.homEquiv.surjective g
  change normalizedLabelEquiv X G U (h.preimage (h.homEquiv a ≫ h.homEquiv b)) = _
  change normalizedLabelEquiv X G U (h.preimage ((correctedFiberFunctor _ _ U).map a ≫
    (correctedFiberFunctor _ _ U).map b)) = _
  rw [← CategoryTheory.Functor.map_comp, h.preimage_map]
  simpa [normalizedStackLabelEquiv, h, Equiv.trans_apply, Functor.FullyFaithful.homEquiv] using! normalized_label_comp X G U a b

end SquareKit.OriginalSiteStackificationComposite.ArrowRecovery
