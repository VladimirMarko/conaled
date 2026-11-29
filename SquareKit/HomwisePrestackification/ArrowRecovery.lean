import SquareKit.HomwisePrestackification.GroupPresheaf
import SquareKit.ArrowSheafification

/-!
# Recovery of the raw and normalized constant-group units

The small native groupoid inputs map to locally constant labels. The resulting
equivalences use the general homwise correction and commute with both existing
represented units from `ArrowSheafification`.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification.ArrowRecovery

open CategoryTheory Opposite TopologicalSpace Bicategory
open StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

variable (X : TopCat.{0}) (G : Type) [Group G]

abbrev rawGroup : (Opens X)ᵒᵖ ⥤ GrpCat :=
  (Functor.const (Opens X)ᵒᵖ).obj (GrpCat.of G)

abbrev rawInput := GroupPresheaf.input (rawGroup X G)
abbrev normalizedInput := GroupPresheaf.input (ArrowSheafification.normalized X G)
abbrev labelInput := GroupPresheaf.input (LocallyConstantGroup.data X G)

instance label_isSheaf :
    Fact (Presheaf.IsSheaf (LocallyConstantSheaf.site X)
      (LocallyConstantGroup.data X G ⋙ forget GrpCat)) :=
  ⟨LocallyConstantSheaf.data_isSheaf X G⟩

def normalizedMap : ArrowSheafification.normalized X G ⟶ LocallyConstantGroup.data X G where
  app U := GrpCat.ofHom (ArrowSheafification.constants X G U.unop).subtype

instance raw_locallyInjective :
    Presheaf.IsLocallyInjective (LocallyConstantSheaf.site X)
      (Functor.whiskerRight (LocallyConstantGroup.unit X G) (forget GrpCat)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (LocallyConstantSheaf.site X)
    (LocallyConstantSheaf.unit X G))

instance raw_locallySurjective :
    Presheaf.IsLocallySurjective (LocallyConstantSheaf.site X)
      (Functor.whiskerRight (LocallyConstantGroup.unit X G) (forget GrpCat)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (LocallyConstantSheaf.site X)
    (LocallyConstantSheaf.unit X G))

instance normalized_locallyInjective :
    Presheaf.IsLocallyInjective (LocallyConstantSheaf.site X)
      (Functor.whiskerRight (normalizedMap X G) (forget GrpCat)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (LocallyConstantSheaf.site X)
    (ArrowSheafification.inclusion X G))

instance normalized_locallySurjective :
    Presheaf.IsLocallySurjective (LocallyConstantSheaf.site X)
      (Functor.whiskerRight (normalizedMap X G) (forget GrpCat)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (LocallyConstantSheaf.site X)
    (ArrowSheafification.inclusion X G))

/-- The raw comparison is a native strong transformation on the original opens. -/
def rawComparison : prestackify (LocallyConstantSheaf.site X) (rawInput X G) ⟶ labelInput X G :=
  extension _ (GroupPresheaf.map (LocallyConstantGroup.unit X G))

def normalizedComparison :
    prestackify (LocallyConstantSheaf.site X) (normalizedInput X G) ⟶ labelInput X G :=
  extension _ (GroupPresheaf.map (normalizedMap X G))

def rawEquivalence (U : Opens X) :
    Fiber (LocallyConstantSheaf.site X) (rawInput X G) U ≌ SingleObj (LocallyConstant U G) :=
  GroupPresheaf.completionEquivalence (LocallyConstantGroup.unit X G) _ U

def normalizedEquivalence (U : Opens X) :
    Fiber (LocallyConstantSheaf.site X) (normalizedInput X G) U ≌ SingleObj (LocallyConstant U G) :=
  GroupPresheaf.completionEquivalence (normalizedMap X G) _ U

abbrev rawPoint (U : Opens X) : (rawInput X G).obj (.mk (op U)) := SingleObj.star G
abbrev normalizedPoint (U : Opens X) : (normalizedInput X G).obj (.mk (op U)) :=
  SingleObj.star (ArrowSheafification.constants X G U)

@[simp]
theorem raw_unit (U : Opens X) (g : G) :
    (rawEquivalence X G U).functor.map
        (unitHom (LocallyConstantSheaf.site X) (rawInput X G)
          (M := rawPoint X G U) (N := rawPoint X G U) g) =
      LocallyConstant.const U g :=
  GroupPresheaf.completionEquivalence_unit (LocallyConstantGroup.unit X G) _ g

@[simp]
theorem normalized_unit (U : Opens X) (g : ArrowSheafification.constants X G U) :
    (normalizedEquivalence X G U).functor.map
        (unitHom (LocallyConstantSheaf.site X) (normalizedInput X G)
          (M := normalizedPoint X G U) (N := normalizedPoint X G U) g) = g.val :=
  GroupPresheaf.completionEquivalence_unit (normalizedMap X G) _ g

def rawRepresented (U : Opens X) :=
  (rawEquivalence X G U).functor ⋙ ArrowSheafification.Completion.labelFunctor X G (op U)

def normalizedRepresented (U : Opens X) :=
  (normalizedEquivalence X G U).functor ⋙ ArrowSheafification.Completion.labelFunctor X G (op U)

/-- The general unit recovers #729's actual raw represented unit. -/
theorem raw_represented_unit (U : Opens X) (g : G) :
    (rawRepresented X G U).map
        (unitHom (LocallyConstantSheaf.site X) (rawInput X G)
          (M := rawPoint X G U) (N := rawPoint X G U) g) =
      (ArrowSheafification.Completion.rawUnit X G (op U)).map g := by
  change ArrowSheafification.Completion.loop X G (op U)
      ((rawEquivalence X G U).functor.map (unitHom _ _ g)) =
    ArrowSheafification.Completion.loop X G (op U) (LocallyConstant.const U g)
  rw [raw_unit]

/-- The normalized represented unit is recovered with its empty-open identification. -/
theorem normalized_represented_unit (U : Opens X) (g : ArrowSheafification.constants X G U) :
    (normalizedRepresented X G U).map
        (unitHom (LocallyConstantSheaf.site X) (normalizedInput X G)
          (M := normalizedPoint X G U) (N := normalizedPoint X G U) g) =
      (ArrowSheafification.Completion.normalizedUnit X G (op U)).map g := by
  change ArrowSheafification.Completion.loop X G (op U)
      ((normalizedEquivalence X G U).functor.map (unitHom _ _ g)) =
    ArrowSheafification.Completion.loop X G (op U) g.val
  rw [normalized_unit]

/-- Every corrected automorphism has exactly one locally constant label. -/
def rawLabelEquiv (U : Opens X) :
    (ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U)) ≃ LocallyConstant U G :=
  extensionHomEquiv _ (GroupPresheaf.map (LocallyConstantGroup.unit X G)) _ _

def normalizedLabelEquiv (U : Opens X) :
    (ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U)) ≃
        LocallyConstant U G :=
  extensionHomEquiv _ (GroupPresheaf.map (normalizedMap X G)) _ _

theorem raw_label_comp (U : Opens X)
    (f g : ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U)) :
    rawLabelEquiv X G U (f ≫ g) = rawLabelEquiv X G U g * rawLabelEquiv X G U f :=
  (rawEquivalence X G U).functor.map_comp f g

theorem normalized_label_comp (U : Opens X)
    (f g : ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U)) :
    normalizedLabelEquiv X G U (f ≫ g) =
      normalizedLabelEquiv X G U g * normalizedLabelEquiv X G U f :=
  (normalizedEquivalence X G U).functor.map_comp f g

theorem raw_completed_unit (U : Opens X) (g : G) :
    (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        ((rawRepresented X G U).map
          (unitHom (LocallyConstantSheaf.site X) (rawInput X G)
            (M := rawPoint X G U) (N := rawPoint X G U) g)) =
      (ArrowSheafification.Completion.completedUnit X G (op U)).map g := by
  rw [raw_represented_unit]
  rfl

theorem normalized_completed_unit (U : Opens X) (g : ArrowSheafification.constants X G U) :
    (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        ((normalizedRepresented X G U).map
          (unitHom (LocallyConstantSheaf.site X) (normalizedInput X G)
            (M := normalizedPoint X G U) (N := normalizedPoint X G U) g)) =
      (ArrowSheafification.Completion.normalizedUnit X G (op U) ⋙
        SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map g := by
  rw [normalized_represented_unit]
  rfl

/-- Subsequent represented object completion retains every corrected raw automorphism. -/
theorem raw_completed_injective (U : Opens X) : Function.Injective
    (fun f : ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U) ⟶
        ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U) =>
      (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        ((rawRepresented X G U).map f)) := by
  intro f g h
  apply (rawLabelEquiv X G U).injective
  exact ArrowSheafification.Completion.completed_loop_injective X G (op U) h

theorem normalized_completed_injective (U : Opens X) : Function.Injective
    (fun f : ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U) ⟶
        ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U) =>
      (SheafGroupoid.Bundle.regularFunctor (ArrowSheafification.Completion.operations X G)).map
        ((normalizedRepresented X G U).map f)) := by
  intro f g h
  apply (normalizedLabelEquiv X G U).injective
  exact ArrowSheafification.Completion.completed_loop_injective X G (op U) h

theorem raw_label_restriction {U V : Opens X} (q : V ⟶ U)
    (f : ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (rawInput X G) (rawPoint X G U)) :
    rawLabelEquiv X G V ((restriction (LocallyConstantSheaf.site X) (rawInput X G) q).map f) =
      (LocallyConstantGroup.data X G).map q.op (rawLabelEquiv X G U f) := by
  have h := extendArrow_restriction (LocallyConstantSheaf.site X)
    (GroupPresheaf.map (LocallyConstantGroup.unit X G)) q f
  change rawLabelEquiv X G V ((restriction (LocallyConstantSheaf.site X) (rawInput X G) q).map f) =
    1 * (show LocallyConstant V G from
      (LocallyConstantGroup.data X G).map q.op (rawLabelEquiv X G U f)) * 1 at h
  simpa only [one_mul, mul_one] using! h

theorem normalized_label_restriction {U V : Opens X} (q : V ⟶ U)
    (f : ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U) ⟶
      ofObj (LocallyConstantSheaf.site X) (normalizedInput X G) (normalizedPoint X G U)) :
    normalizedLabelEquiv X G V
        ((restriction (LocallyConstantSheaf.site X) (normalizedInput X G) q).map f) =
      (LocallyConstantGroup.data X G).map q.op (normalizedLabelEquiv X G U f) := by
  have h := extendArrow_restriction (LocallyConstantSheaf.site X)
    (GroupPresheaf.map (normalizedMap X G)) q f
  change normalizedLabelEquiv X G V
      ((restriction (LocallyConstantSheaf.site X) (normalizedInput X G) q).map f) =
    1 * (show LocallyConstant V G from
      (LocallyConstantGroup.data X G).map q.op (normalizedLabelEquiv X G U f)) * 1 at h
  simpa only [one_mul, mul_one] using! h

/-- The raw native correction retains the full modification-valued universal property. -/
def rawUniversal (T : LocallyDiscrete (Opens X)ᵒᵖ ⥤ᵖ Cat.{0, 0})
    [T.IsPrestack (LocallyConstantSheaf.site X)] :
    (prestackify (LocallyConstantSheaf.site X) (rawInput X G) ⟶ T) ≌ (rawInput X G ⟶ T) :=
  universalEquivalence _ _ T

def normalizedUniversal (T : LocallyDiscrete (Opens X)ᵒᵖ ⥤ᵖ Cat.{0, 0})
    [T.IsPrestack (LocallyConstantSheaf.site X)] :
    (prestackify (LocallyConstantSheaf.site X) (normalizedInput X G) ⟶ T) ≌
      (normalizedInput X G ⟶ T) :=
  universalEquivalence _ _ T

end SquareKit.HomwisePrestackification.ArrowRecovery
