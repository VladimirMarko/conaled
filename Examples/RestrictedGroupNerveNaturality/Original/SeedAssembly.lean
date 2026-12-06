import Examples.RestrictedGroupNerveNaturality.Original.ActualWholeMaps
import Examples.RestrictedGroupNerveNaturality.Original.ChartSeed
import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity
import Examples.RestrictedGroupNerveNaturality.Original.IdentityOutput
import Examples.RestrictedGroupNerveNaturality.Original.SeedCharts
import Examples.RestrictedGroupNerveNaturality.Original.SeedMaps
import Examples.RestrictedGroupNerveNaturality.Original.SourceInputComparison
import Examples.RestrictedGroupNerveNaturality.Original.WholeMaps
import Examples.RestrictedGroupNerveNaturality.Original.WholePreservation

section NativeSeedFromChart
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def seedP0 := RecoveryChartSeed.chartMaps a s σ
  (reindex (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)) (delta a σ))
noncomputable def seedP1 := seedP0 a s σ
  (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)))
noncomputable def seedA1 := seedP1 a s σ
  (identityFieldPath .carrier (σ ≫ a) (s.reindex σ))
noncomputable def seedB0 := seedA1 a s σ (reindex (nativeFields a s) (delta a σ))
noncomputable def seedU0 := seedB0 a s σ
  (reindex (reindex (uaFields .carrier a s) (identityFieldBase .carrier a)) (delta a σ))
noncomputable def seedAssemblyFamilies := seedU0 a s σ
  (reindex (uaFields .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)))
noncomputable def seedInputOld := seedAssemblyFamilies a s σ
  (Functor.isoWhiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s))
noncomputable def seedInputNew := seedInputOld a s σ
  (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ))
noncomputable def seedInputComparison := seedInputNew a s σ (RecoverySourceSeed.preservationAtPoint a s σ)
noncomputable def seedOutputOld := seedInputComparison a s σ
  (Functor.isoWhiskerLeft (delta a σ).mapElements (identityChart a s))
noncomputable def seedOutputNew := seedOutputOld a s σ (identityChart (σ ≫ a) (s.reindex σ))
noncomputable def seedOutputComparison := seedOutputNew a s σ (fieldsAtPoint a s σ)
noncomputable def seedMapOld := seedOutputComparison a s σ
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
noncomputable def seedMapNew := seedMapOld a s σ (proposedMap (σ ≫ a) (s.reindex σ))
noncomputable def seedSourceMap := seedMapNew a s σ (RecoverySourceSeed.fieldPathComparison a s σ).hom
noncomputable def seedAssemblyCore := seedSourceMap a s σ (nativeComparison a s σ).hom
noncomputable def seedEndpoints := seedAssemblyCore a s σ rfl rfl
noncomputable def seedAssembly
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom) :=
  seedEndpoints a s σ hs (RecoveryIdentityWhole.output_chart a s σ)
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end NativeSeedFromChart

section NativeActualSeedMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def actualMaps
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (s.reindex σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (s.reindex σ)) :=
  mapPathEndpoints _ _ (seedAssembly a s σ hs)
    (RecoveryActualSeedChart.conjugated a s σ)
    (RecoveryActualPreservation.seedMap (σ ≫ a) (s.reindex σ))
    (actualConjugated_map a s σ h).symm (actualSeed_map (σ ≫ a) (s.reindex σ) h').symm
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end NativeActualSeedMaps

section NativeSeedEncodingContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (s.reindex σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (s.reindex σ))
noncomputable def encodingPathCore := mapPathContext _ _ (actualMaps a s σ hs h h')
noncomputable def encodingContextCore := encodingPathCore a s σ hs h h'
  (total (reindex (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
noncomputable def encodingFamilyCore := encodingContextCore a s σ hs h h'
  (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
  (reindex (uaFields .carrier (σ ≫ a) (s.reindex σ))
    (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
noncomputable def encodingMapsCore := encodingFamilyCore a s σ hs h h'
  (RecoveryActualSeedChart.conjugated a s σ) (RecoveryActualPreservation.seedMap (σ ≫ a) (s.reindex σ))
noncomputable def encodingContextEq := encodingMapsCore a s σ hs h h' rfl
noncomputable def encodingFamiliesEq := encodingContextEq a s σ hs h h' HEq.rfl HEq.rfl
noncomputable def encodingMaps := encodingFamiliesEq a s σ hs h h' HEq.rfl HEq.rfl
noncomputable def mappedSeedComparison := RecoveryActualSeedChart.mappedSeedH a s σ (encodingMaps a s σ hs h h')
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end NativeSeedEncodingContext

section ActualSeedComplete
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def actualMapsComplete := actualMaps a s σ (RecoverySourceSeed.source_square a s σ)
  (RecoveryIdentityLoop.loop_eq_proposed a s)
  (RecoveryIdentityLoop.loop_eq_proposed (σ ≫ a) (Term.reindex s σ))
noncomputable def mappedSeedComplete := mappedSeedComparison a s σ (RecoverySourceSeed.source_square a s σ)
  (RecoveryIdentityLoop.loop_eq_proposed a s)
  (RecoveryIdentityLoop.loop_eq_proposed (σ ≫ a) (Term.reindex s σ))
noncomputable def wholeMapsComplete := RecoveryActualWholeMaps.fromSeed a σ s (mappedSeedComplete a s σ)
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end ActualSeedComplete

section NativeSeedActualClosure
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (s.reindex σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (s.reindex σ))
noncomputable def actualRecords := RecoveryActualPreservation.seedContract a s σ
  (mappedSeedComparison a s σ hs h h')
noncomputable def actualWhole := RecoveryActualWhole.fromSeed a σ s
  (mappedSeedComparison a s σ hs h h')
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end NativeSeedActualClosure

section NativeWholeMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (s.reindex σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (s.reindex σ))
noncomputable def wholeMapsCore := RecoveryWholeMaps.fromRecords
  (RecoveryActualPreservation.oldPreservationRecord a s σ)
  (RecoveryActualPreservation.newPreservationRecord a s σ)
  (RecoveryActualWhole.newReconstruction a σ s)
  (RecoveryActualWhole.oldWholeMap a σ s) (RecoveryActualWhole.newWholeMap a σ s)
  (RecoveryActualWhole.old_whole_map a σ s) (RecoveryActualWhole.new_whole_map a σ s)
noncomputable def wholeMaps := wholeMapsCore a s σ (actualRecords a s σ hs h h')
end SquareKit.Cubical.Presheaf.RecoverySeedAssembled

end NativeWholeMaps
