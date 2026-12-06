import Examples.RestrictedGroupNerveNaturality.Original.ExtensionBase
import Examples.RestrictedGroupNerveNaturality.Original.MapEvaluation
import Examples.RestrictedGroupNerveNaturality.Original.PreservationIso

section Specialized
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def seedIso := identityWitnessIso .carrier a s ≪≫ (identityFieldPathIso .carrier a s).symm
noncomputable def seedMap := (seedIso a s).hom ≫ (identityFieldEquivalence .carrier a s).1
noncomputable def mapSection : Term (RecoveryPointedFields.mapMotive a s) :=
  RecoveryMapExtensionSubstitution.sectionOf (equivalenceTotal a) (carrierPoint a)
    (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
    (seedMap a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
    (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2
    (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
    (uaFieldsFilling .carrier a s).1
theorem map_eq : (preservationFieldsEquivalence .carrier a s).1 = EquivalenceFamilies.decodeMap (app (mapSection a s)) :=
  RecoveryActualPreservationIso.map_iso (equivalenceTotal a) (carrierPoint a)
    (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
    (identityFieldPath .carrier a s) (seedIso a s) (identityFieldEquivalence .carrier a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
    (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2
    (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
    (uaFieldsFilling .carrier a s).1 (uaFieldsFilling .carrier a s).2
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end Specialized

section ActualExtensionData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def seed := mapSeed (carrierPoint a) (targetData .carrier a)
  (preservationWitnesses .carrier a s) (uaFields .carrier a s) (seedMap a s)
noncomputable def motiveFilling : Filling (mapMotive a s) :=
  piFilling (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2
    (mapsFilling (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
      (uaFieldsFilling .carrier a s).1)
theorem motiveFilling_lawful : (motiveFilling a s).Lawful :=
  piFilling_lawful (targetDataFilling .carrier a).1 (targetDataFilling .carrier a).2 _
    (mapsFilling_lawful (preservationWitnessesFilling .carrier a s).1 (preservationWitnessesFilling .carrier a s).2
      (uaFieldsFilling .carrier a s).1 (uaFieldsFilling .carrier a s).2)
theorem mapSection_eq : mapSection a s =
    extendSection (equivalenceTotal a) (carrierPoint a) (mapMotive a s) (seed a s)
      (carrierBaseFilling a) (carrierBaseFilling_lawful a) (motiveFilling a s) := rfl
variable (σ : Δ ⟶ Γ)
noncomputable def oldSeed := RecoveryIdentitySubstitution.point (carrierBase a) (carrierPoint a)
  (mapMotive a s) (seed a s) σ
noncomputable def mappedSeed :=
  Term.map (RecoveryExtensionBase.pointIso (RecoveryCarrierBase.comparison a σ).hom
    ((carrierPoint a).reindex σ) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
    (mapMotive (σ ≫ a) (s.reindex σ))).hom
    (RecoveryMotiveTransport.point (reindex (carrierBase a) σ) ((carrierPoint a).reindex σ)
      (mapMotiveIso a σ s) (oldSeed a s σ))
theorem mapSection_reindex : (mapSection a s).reindex (RecoverySIPData.oldSub a σ) =
    extendSection ((equivalenceTotal a).reindex σ) ((carrierPoint a).reindex σ)
      (reindex (mapMotive a s) (RecoverySIPData.oldSub a σ)) (oldSeed a s σ)
      ((carrierBaseFilling a).reindex σ) ((carrierBaseFilling_lawful a).reindex σ)
      ((motiveFilling a s).reindex (RecoverySIPData.oldSub a σ)) :=
  (congrArg (fun t => t.reindex (RecoverySIPData.oldSub a σ)) (mapSection_eq a s)).trans
    (RecoverySectionSubstitution.extendSection_reindex (equivalenceTotal a) (carrierPoint a)
      (mapMotive a s) (seed a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
      (motiveFilling a s) (motiveFilling_lawful a s) σ)
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end ActualExtensionData

section ActualExtensionComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def sectionCore :=
  RecoveryExtensionBase.comparisonSections (RecoveryCarrierBase.comparison a σ).hom
    ((carrierPoint a).reindex σ) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
    (mapMotive (σ ≫ a) (s.reindex σ))
    ((equivalenceTotal a).reindex σ) (equivalenceTotal (σ ≫ a))
    ((carrierBaseFilling a).reindex σ) ((carrierBaseFilling_lawful a).reindex σ)
    (carrierBaseFilling (σ ≫ a)) (carrierBaseFilling_lawful (σ ≫ a))
    (seed (σ ≫ a) (s.reindex σ)) (motiveFilling (σ ≫ a) (s.reindex σ))
    (motiveFilling_lawful (σ ≫ a) (s.reindex σ))
    (reindex (mapMotive a s) (RecoverySIPData.oldSub a σ)) (mapMotiveIso a σ s)
    (oldSeed a s σ) ((motiveFilling a s).reindex (RecoverySIPData.oldSub a σ))
    ((motiveFilling_lawful a s).reindex (RecoverySIPData.oldSub a σ))
noncomputable def mapSectionComparison := fun H =>
  sectionCore a s σ H
    ((mapSection a s).reindex (RecoverySIPData.oldSub a σ))
    (mapSection (σ ≫ a) (s.reindex σ))
    (mapSection_reindex a s σ) (mapSection_eq (σ ≫ a) (s.reindex σ))
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end ActualExtensionComparison

section ActualMapEvaluation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryPiMapEvaluation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldNormalization := RecoveryPiMapsSubstitution.comparison (targetData .carrier a)
  (preservationWitnesses .carrier a s) (uaFields .carrier a s) (RecoverySIPData.oldSub a σ)
noncomputable def newNormalization := RecoveryPiMapsSubstitution.comparison (targetData .carrier (σ ≫ a))
  (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (uaFields .carrier (σ ≫ a) (s.reindex σ))
  (RecoverySIPData.newSub a σ)
noncomputable def midNormalization := piSecondIso (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
  (functionCongr (preservationIso a σ s) (uaFieldsIso a σ s))
noncomputable def oldNormalizedSection := Term.map (newNormalization a s σ).hom
  (Term.map (mapMotiveIso a σ s).hom ((mapSection a s).reindex (RecoverySIPData.oldSub a σ)))
noncomputable def newNormalizedSection := Term.map (newNormalization a s σ).hom
  ((mapSection (σ ≫ a) (s.reindex σ)).reindex (RecoverySIPData.newSub a σ))
theorem old_normalized : oldNormalizedSection a s σ =
    Term.map (midNormalization a s σ).hom
      (Term.map (oldNormalization a s σ).hom ((mapSection a s).reindex (RecoverySIPData.oldSub a σ))) :=
  cancel_composite (oldNormalization a s σ) (midNormalization a s σ) (newNormalization a s σ)
    ((mapSection a s).reindex (RecoverySIPData.oldSub a σ))
theorem old_decoded : EquivalenceFamilies.decodeMap (app (oldNormalizedSection a s σ)) =
    (preservationIso a σ s).inv ≫
      Functor.whiskerLeft (oldFields a σ).mapElements (preservationFieldsEquivalence .carrier a s).1 ≫
      (uaFieldsIso a σ s).hom := by
  have h := congrArg (fun t => EquivalenceFamilies.decodeMap (app t)) (old_normalized a s σ)
  have e := decode_app_conjugation _ (preservationIso a σ s) (uaFieldsIso a σ s)
    (Term.map (oldNormalization a s σ).hom ((mapSection a s).reindex (RecoverySIPData.oldSub a σ)))
  have d := (decode_app_comparison (targetData .carrier a) (preservationWitnesses .carrier a s)
    (uaFields .carrier a s) (RecoverySIPData.oldSub a σ) (mapSection a s)).trans
      (congrArg (Functor.whiskerLeft (oldFields a σ).mapElements) (map_eq a s).symm)
  exact h.trans (e.trans (congrArg (fun f => (preservationIso a σ s).inv ≫ f ≫ (uaFieldsIso a σ s).hom) d))
theorem new_decoded : EquivalenceFamilies.decodeMap (app (newNormalizedSection a s σ)) =
    Functor.whiskerLeft (newFields a σ).mapElements
      (preservationFieldsEquivalence .carrier (σ ≫ a) (s.reindex σ)).1 :=
  (decode_app_comparison (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (uaFields .carrier (σ ≫ a) (s.reindex σ))
    (RecoverySIPData.newSub a σ) (mapSection (σ ≫ a) (s.reindex σ))).trans
      (congrArg (Functor.whiskerLeft (newFields a σ).mapElements) (map_eq (σ ≫ a) (s.reindex σ)).symm)
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end ActualMapEvaluation

section ActualRecordComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldPreservationRecord :
    Σ f : reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ) ⟶
      reindex (uaFields .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ), HomotopyEquivalence f :=
  ⟨_, ((preservationFieldsEquivalence .carrier a s).2.reindex (oldFields a σ)).conjugateIso
    (preservationIso a σ s).symm (uaFieldsIso a σ s)⟩
noncomputable def newPreservationRecord := RecoveryEquivalenceWitness.reindexRecord
  (preservationFieldsEquivalence .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)
theorem old_map_encoded : app (oldNormalizedSection a s σ) = encodeMap (oldPreservationRecord a s σ).1 :=
  (encode_decodeMap (app (oldNormalizedSection a s σ))).symm.trans
    (congrArg encodeMap (old_decoded a s σ))
theorem new_map_encoded : app (newNormalizedSection a s σ) = encodeMap (newPreservationRecord a s σ).1 :=
  (encode_decodeMap (app (newNormalizedSection a s σ))).symm.trans
    (congrArg encodeMap (new_decoded a s σ))
noncomputable def recordsFromSections
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ)) (RecoverySIPData.newSub a σ))
      (Term.map (mapMotiveIso a σ s).hom ((mapSection a s).reindex (RecoverySIPData.oldSub a σ)))
      ((mapSection (σ ≫ a) (s.reindex σ)).reindex (RecoverySIPData.newSub a σ)))) :
    Term (homogeneousPath _ (equivSections _ _ (oldPreservationRecord a s σ))
      (equivSections _ _ (newPreservationRecord a s σ))) := by
  let h := RecoveryRightInput.appPath (homogeneousPathMap (newNormalization a s σ).hom H)
  let p := pathLam (pathApp h) ((pathApp_zero h).trans (old_map_encoded a s σ))
    ((pathApp_one h).trans (new_map_encoded a s σ))
  exact RecoveryEquivalenceWitness.liftPath _ _ p
    ((preservationWitnessesFilling .carrier (σ ≫ a) (s.reindex σ)).1.reindex (newFields a σ))
    ((preservationWitnessesFilling .carrier (σ ≫ a) (s.reindex σ)).2.reindex (newFields a σ))
    ((uaFieldsFilling .carrier (σ ≫ a) (s.reindex σ)).1.reindex (newFields a σ))
    ((uaFieldsFilling .carrier (σ ≫ a) (s.reindex σ)).2.reindex (newFields a σ))
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end ActualRecordComparison

section ActualPreservationFromSeed
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def recordsFromSeed := fun H =>
  recordsFromSections a s σ (mapSectionComparison a s σ H)
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end ActualPreservationFromSeed

section SeedContractBridge
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native.SIP RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)

theorem mappedSeed_body_eq : mappedSeed a s σ =
    Term.map (RecoveryExtensionBase.pointIso (RecoveryCarrierBase.comparison a σ).hom
      ((carrierPoint a).reindex σ) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
      (mapMotive (σ ≫ a) (s.reindex σ))).hom
      (RecoveryMotiveTransport.point (reindex (carrierBase a) σ) ((carrierPoint a).reindex σ)
        (mapMotiveIso a σ s) (oldSeed a s σ)) := rfl

noncomputable def recordsFromMappedSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ)))) :=
  recordsFromSeed a s σ
    (Term.map (OriginalSquareRectification.endpointIso (mappedSeed_body_eq a s σ) rfl).hom H)

noncomputable def seedContract
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ)))) :
    Term (homogeneousPath _ (equivSections _ _ (oldPreservationRecord a s σ))
      (equivSections _ _ (newPreservationRecord a s σ))) := recordsFromMappedSeed a s σ H
end SquareKit.Cubical.Presheaf.RecoveryActualPreservation

end SeedContractBridge
