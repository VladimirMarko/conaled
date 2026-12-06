import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedCharts
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeChartValues
import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedWholeChart

/- SuppliedWholeEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def witnessAtOldIndex
    (P : Term (homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ))) :
    Term (reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) (oldIndex a f E t σ)) :=
  Term.map (eqToIso (congrArg
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))) (new_index a f E t σ))).inv
    (Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (Term.reindex s σ) (Term.reindex t σ)).inv P)
noncomputable def compareSupplied
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
    (P : Term (homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ))) :=
  RecoveryActualWholeMaps.atSub a σ s H (oldIndex a f E t σ) (witnessAtOldIndex a f E s t σ P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedChartContext -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  reindex_cast_actual (Δ := Δ)
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
    (targetStructure .carrier (σ ≫ a))
    (oldIndex a f E t σ ≫ RecoveryPointedFields.newFields a σ)
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)) (new_index a f E t σ)
    (eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)))
      (new_index a f E t σ))) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((oldIndex a f E t σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def chartContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  chart_comparison_actual (Δ := Δ)
    (rawAlong a s (RecoveryPointedFields.oldFields a σ))
    (rawAlong (σ ≫ a) (Term.reindex s σ) (RecoveryPointedFields.newFields a σ))
    (RecoveryPointedFields.mappedSource_eq a σ s) (RecoveryPointedFields.target_eq a σ)
    (RecoveryPointedFields.preservationIso a σ s) rfl
    (oldIndex a f E t σ) x p
set_option linter.defProp false in
noncomputable def composeContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  composition_element (Ξ := Δ)
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
    (targetStructure .carrier (σ ≫ a))
    (RecoveryPointedFields.newFields a σ) (oldIndex a f E t σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((oldIndex a f E t σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def oldComposeContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  composition_element (Ξ := Δ)
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (RecoveryPointedFields.oldFields a σ) (oldIndex a f E t σ) x p
set_option linter.defProp false in
noncomputable def preservationContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  (castContextual a f E s t σ x p).trans (heq_of_eq
    ((composeContextual a f E s t σ x p).trans ((chartContextual a f E s t σ x p).trans
      (oldComposeContextual a f E s t σ x p).symm)))
end SquareKit.Cubical.Cartesian.RecoverySuppliedChart
end

/- SuppliedChartOld -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def oldWitness := Term.map (witnessIso a f E s t).inv P
set_option linter.defProp false in
noncomputable def oldDataComposition (x : Δ.Elements) :=
  composition_element
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a) (dataIndex a f E t) σ x
    ((oldWitness a f E s t P).val (σ.mapElements.obj x))
set_option linter.defProp false in
noncomputable def oldWitnessReindexObservation (x : Δ.Elements) :=
  reindex_value_congr (C := liftedDecode a) σ x
    ((rawAlong a s (dataIndex a f E t)).hom.app (σ.mapElements.obj x)
      ((witnessIso a f E s t).inv.app (σ.mapElements.obj x) (P.val (σ.mapElements.obj x))))
    (P.val (σ.mapElements.obj x))
    (witnessInvObservation a f E s t (σ.mapElements.obj x) (P.val (σ.mapElements.obj x)))
set_option linter.defProp false in
noncomputable def oldBodyObservation (x : Δ.Elements) :=
  (oldDataComposition a f E s t σ P x).trans (oldWitnessReindexObservation a f E s t σ P x)
end SquareKit.Cubical.Cartesian.RecoverySuppliedChart
end

/- WitnessThroughCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessRawThroughCast
    (ρ : Γ ⟶ total (targetData .carrier a)) (e : ρ = dataIndex a f E t)
    (c : reindex (preservationWitnesses .carrier a s) ρ ≅
      reindex (preservationWitnesses .carrier a s) (dataIndex a f E t))
    (hc : c = eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) e))
    (x : Γ.Elements) (p : (reindex (preservationWitnesses .carrier a s) ρ).obj x) :=
  (heq_of_eq (witnessHomObservation a f E s t x (c.hom.app x p))).trans
    (reindex_cast_actual
      (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) ρ (dataIndex a f E t) e c hc x p)
end SquareKit.Cubical.Cartesian.RecoverySuppliedChart
end

/- SuppliedChartNew -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def newIndexCast := eqToIso (congrArg
  (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))) (new_index a f E t σ))
noncomputable def newWitnessChart :
    reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) (oldIndex a f E t σ) ≅
    homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ a))
        (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ) :=
  newIndexCast a f E s t σ ≪≫
    witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)
variable (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def observedInput :=
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ)).hom
    (Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P))
set_option linter.defProp false in
noncomputable def newWitnessObservation (x : Δ.Elements) :=
  witnessHomObservation (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ) x
    ((newIndexCast a f E s t σ).hom.app x ((preservationInput a σ f E s t P).val x))
set_option linter.defProp false in
noncomputable def newCastWitnessObservation (x : Δ.Elements) :=
  witnessRawThroughCast (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ)
    (oldIndex a f E t σ ≫ newFields a σ) (new_index a f E t σ)
    (newIndexCast a f E s t σ) rfl x ((preservationInput a σ f E s t P).val x)
set_option linter.defProp false in
noncomputable def newBodyObservation (x : Δ.Elements) :=
  (newCastWitnessObservation a f E s t σ P x).trans (heq_of_eq
    ((composeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
      ((chartContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
        (oldComposeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).symm)))
set_option linter.defProp false in
noncomputable def wholeBodyObservation (x : Δ.Elements) :=
  (newBodyObservation a f E s t σ P x).trans (heq_of_eq (oldBodyObservation a f E s t σ P x))
end SquareKit.Cubical.Cartesian.RecoverySuppliedChart
end

/- SuppliedNewValues -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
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
  (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
  (homogeneousPath (objects .carrier _) (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a)))
  (homogeneousPath (objects .carrier Δ) (objectOf .carrier (σ ≫ a) (Term.reindex s σ)) (objectOf .carrier (σ ≫ a) (Term.reindex t σ)))
  (preservationToWhole .carrier (σ ≫ a) (Term.reindex s σ))
  (oldIndex a f E t σ ≫ newFields a σ)
  (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ))
  (new_index a f E t σ)
  (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ))
  (preservationInput a σ f E s t P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedNewInput -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
    (homogeneousReindex P σ))
set_option linter.defProp false in
noncomputable def newEndpointAfterInput :=
  (newEndpointCore a σ f E s t P).trans
    (congrArg (fun q => Term.map
      (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ))
      (Term.map (Functor.whiskerLeft
        (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)).mapElements
        (preservationToWhole .carrier (σ ≫ a) (Term.reindex s σ))) q)) hp)
set_option linter.defProp false in
noncomputable def newEndpointEquality :=
  (newEndpointAfterInput a σ f E s t P hp).trans
    (wholeChart_apply (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedChartComparison -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def chartComparison
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  homogeneousPathMap (comparisonChart a f E s t σ) (comparison a σ f E s t P H)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
    (homogeneousReindex P σ))
noncomputable def suppliedNaturality :=
  Term.map (PathMapCoherence.endpointIso
    (oldEndpointLiteral a σ f E s t P) (newEndpointEquality a σ f E s t P hp)).hom
    (homogeneousPathMap
      ((eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
        (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))))
          (new_index a f E t σ))).hom ≫
        wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ))
      (comparison a σ f E s t P H))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedValueJoin -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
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
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedExplicit -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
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
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedGenericPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open Examples.RestrictedGroupNerveComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def genericPath := Term.map (explicitMap .carrier a s a t) (structured a f E s t P)
theorem generic_path : genericPath a f E s t P =
    Term.map (explicitMap .carrier a s a t) (structured a f E s t P) := rfl
theorem generic_supplied
    (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P) :
    genericPath a f E s t P = suppliedPath a f E s t P :=
  (generic_path a f E s t P).trans (supplied_explicit a s t f E P hw)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- GenericForwardNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole RecoveryActualPreservation RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
variable (hp : Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv
    (homogeneousReindex P σ))
variable (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P)
  (hw' : reorderedWitness (σ ≫ a) (Term.reindex s σ) (Term.reindex t σ) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (homogeneousReindex P σ) =
    Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)).inv (homogeneousReindex P σ))
noncomputable def genericNaturality :=
  Term.map (PathMapCoherence.endpointIso
    (congrArg (RecoverySuppliedWhole.reindexPath a a s t σ)
      (generic_supplied a f E s t P hw)).symm
    (generic_supplied (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ) hw').symm).hom
    (suppliedNaturality a σ f E s t P H hp)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
