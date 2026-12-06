import Examples.RestrictedGroupNerveNaturality.Original.PreservationInputs
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedPaths
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedValues

section SuppliedNewValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def newComparisonTerm := Term.map
  (Functor.whiskerLeft (oldIndex a f E t σ).mapElements (newWholeMap a σ s))
  (preservationInput a σ f E s t P)
noncomputable def newComparisonPath := Term.map (comparisonChart a f E s t σ) (newComparisonTerm a σ f E s t P)
set_option linter.defProp false in
noncomputable def newEndpointCore := RecoveryWholeValues.map_chart_index
  (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
  (homogeneousPath (objects .carrier _) (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a)))
  (homogeneousPath (objects .carrier Δ) (objectOf .carrier (σ ≫ a) (s.reindex σ)) (objectOf .carrier (σ ≫ a) (t.reindex σ)))
  (preservationToWhole .carrier (σ ≫ a) (s.reindex σ))
  (oldIndex a f E t σ ≫ newFields a σ)
  (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ))
  (new_index a f E t σ)
  (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ))
  (preservationInput a σ f E s t P)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedNewValues

section SuppliedNewInput
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).inv
    (homogeneousReindex P σ))
set_option linter.defProp false in
noncomputable def newEndpointAfterInput :=
  (newEndpointCore a σ f E s t P).trans
    (congrArg (fun q => Term.map
      (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ))
      (Term.map (Functor.whiskerLeft
        (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)).mapElements
        (preservationToWhole .carrier (σ ≫ a) (s.reindex σ))) q)) hp)
set_option linter.defProp false in
noncomputable def newEndpointEquality :=
  (newEndpointAfterInput a σ f E s t P hp).trans
    (wholeChart_apply (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (s.reindex σ) (t.reindex σ) (homogeneousReindex P σ))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedNewInput

section SuppliedChartComparison
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def chartComparison
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ)))) :=
  homogeneousPathMap (comparisonChart a f E s t σ) (comparison a σ f E s t P H)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedChartComparison

section SuppliedNaturality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ))))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).inv
    (homogeneousReindex P σ))
noncomputable def suppliedNaturality :=
  Term.map (OriginalSquareRectification.endpointIso
    (oldEndpointLiteral a σ f E s t P) (newEndpointEquality a σ f E s t P hp)).hom
    (homogeneousPathMap
      ((eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
        (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))))
          (new_index a f E t σ))).hom ≫
        wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ))
      (comparison a σ f E s t P H))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedNaturality

section SuppliedValueJoin
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def supplied_values_join
    (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P)
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (heq_of_eq (supplied_selected_values a s t f E P h r)).trans
    ((selected_input_value a s t f E P hw h r).trans
      (heq_of_eq (supplied_normalized_values a s t f E P h r).symm))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedValueJoin

section SuppliedExplicit
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem supplied_explicit
    (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P) :
    Term.map (explicitMap .carrier a s a t) (structured a f E s t P) =
      suppliedPath a f E s t P := by
  apply RecoveryWholeValues.term_ext (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier a t)
  intro x y h r
  exact eq_of_heq (supplied_values_join a s t f E P hw h r)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedExplicit

section SuppliedGenericPath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open Examples.RestrictedGroupNerveComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem generic_path : Pointed.GenericField.structuredPath a a s t f E P =
    Term.map (explicitMap .carrier a s a t) (structured a f E s t P) := rfl
theorem generic_supplied
    (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P) :
    Pointed.GenericField.structuredPath a a s t f E P = suppliedPath a f E s t P :=
  (generic_path a f E s t P).trans (supplied_explicit a s t f E P hw)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedGenericPath

section GenericForwardNaturality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ))))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).inv
    (homogeneousReindex P σ))
variable (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P)
  (hw' : reorderedWitness (σ ≫ a) (s.reindex σ) (t.reindex σ) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (homogeneousReindex P σ) =
    Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).inv (homogeneousReindex P σ))
noncomputable def genericNaturality :=
  Term.map (OriginalSquareRectification.endpointIso
    (congrArg (Examples.RestrictedGroupNerveComparison.PointedCarrierSubstitution.reindexPath a a s t σ)
      (generic_supplied a f E s t P hw)).symm
    (generic_supplied (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (s.reindex σ) (t.reindex σ) (homogeneousReindex P σ) hw').symm).hom
    (suppliedNaturality a σ f E s t P H hp)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end GenericForwardNaturality
