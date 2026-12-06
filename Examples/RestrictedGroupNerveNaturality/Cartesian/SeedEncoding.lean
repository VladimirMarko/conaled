import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedMapComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.OutputChart
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldEndpoints
import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationRecords
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison

/- NativeSeedFromChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def seedP0 := RecoveryChartSeed.chartMaps a s σ
  (reindex (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)) (delta a σ))
noncomputable def seedP1 := seedP0 a s σ
  (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
noncomputable def seedA1 := seedP1 a s σ
  (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ))
noncomputable def seedB0 := seedA1 a s σ (reindex (nativeFields a s) (delta a σ))
noncomputable def seedU0 := seedB0 a s σ
  (reindex (reindex (uaFields .carrier a s) (identityFieldBase .carrier a)) (delta a σ))
noncomputable def seedAssemblyFamilies := seedU0 a s σ
  (reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
noncomputable def seedInputOld := seedAssemblyFamilies a s σ
  (Functor.isoWhiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s))
noncomputable def seedInputNew := seedInputOld a s σ
  (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ))
noncomputable def seedInputComparison := seedInputNew a s σ (RecoverySourceSeed.preservationAtPoint a s σ)
noncomputable def seedOutputOld := seedInputComparison a s σ
  (Functor.isoWhiskerLeft (delta a σ).mapElements (identityChart a s))
noncomputable def seedOutputNew := seedOutputOld a s σ (identityChart (σ ≫ a) (Term.reindex s σ))
noncomputable def seedOutputComparison := seedOutputNew a s σ (fieldsAtPoint a s σ)
noncomputable def seedMapOld := seedOutputComparison a s σ
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
noncomputable def seedMapNew := seedMapOld a s σ (proposedMap (σ ≫ a) (Term.reindex s σ))
noncomputable def seedSourceMap := seedMapNew a s σ (RecoverySourceSeed.fieldPathComparison a s σ).hom
noncomputable def seedAssemblyCore := seedSourceMap a s σ (nativeComparison a s σ).hom
noncomputable def seedEndpoints := seedAssemblyCore a s σ rfl rfl
noncomputable def seedAssembly
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom) :=
  seedEndpoints a s σ hs (RecoveryIdentityWhole.output_chart a s σ)
end SquareKit.Cubical.Cartesian.RecoverySeedAssembled
end

/- IdentityFieldActual -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def loop := identityFieldLoop .carrier a s
noncomputable def fromLoop := fieldsFromLoop (base a s) (left a s) (right a)
  (selectedPath a s) (loop a s) (filling a) (filling_lawful a)
attribute [local irreducible] identityFieldEquivalence fromLoop fieldsReindexIso fieldsFromLoop
theorem identity_map_raw : (identityFieldEquivalence .carrier a s).1 =
    (Iso.refl _).hom ≫ (fromLoop a s).1 ≫ (fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
      (uaPath .carrier a s) (identityFieldBase .carrier a)).inv := by
  unfold identityFieldEquivalence fromLoop base left right selectedPath loop filling
  rfl
theorem identity_map : (identityFieldEquivalence .carrier a s).1 =
    (fromLoop a s).1 ≫ (fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
      (uaPath .carrier a s) (identityFieldBase .carrier a)).inv :=
  (identity_map_raw a s).trans (Category.id_comp _)
theorem loop_eq_proposed : loop a s = RecoveryIdentityLoop.proposedLoop a s := by
  apply pathApp_injective
  exact (identityFieldLoop_body .carrier a s).trans (RecoveryIdentityLoop.proposedLoop_body a s).symm
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- ProposedActualMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem proposedMap_eq_fromLoop (h : loop a s = RecoveryIdentityLoop.proposedLoop a s) :
    proposedMap a s = (fromLoop a s).1 := by
  exact congrArg (fun k => (fieldsFromLoop (base a s) (left a s) (right a)
    (selectedPath a s) k (filling a) (filling_lawful a)).1) h.symm
theorem actualIdentity_map (h : loop a s = RecoveryIdentityLoop.proposedLoop a s) :
    (identityFieldEquivalence .carrier a s).1 = proposedMap a s ≫ (identityChart a s).inv := by
  rw [identity_map, ← proposedMap_eq_fromLoop a s h]
  rfl
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- SeedEncodingPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRightInput
open CategoryTheory EquivalenceFamilies
universe u
noncomputable def lamPath {Γ : Context.{u}} {A : Family Γ} {B : Family (total A)}
    {s t : Term B} (p : Term (homogeneousPath B s t)) :
    Term (homogeneousPath (pi A B) (lam s) (lam t)) :=
  Term.map (FunctionPaths.decomposition (lam s) (lam t)).inv (lam p)
end SquareKit.Cubical.Cartesian.RecoveryRightInput
namespace SquareKit.Cubical.Cartesian.RecoverySeedEncoding
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
  (R Q : Family (total T))
  (f g : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
noncomputable def fromMaps
    (H : Term (homogeneousPath (maps (reindex R (liftSub T (pair (𝟙 Γ) a)))
      (reindex Q (liftSub T (pair (𝟙 Γ) a)))) (encodeMap f) (encodeMap g))) :
    Term (homogeneousPath (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a))
      (mapSeed a T R Q f) (mapSeed a T R Q g)) :=
  homogeneousPathMap (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).inv
    (RecoveryRightInput.lamPath (homogeneousPathMap
      (piReindexIso R (reindex Q (projection R)) (liftSub T (pair (𝟙 Γ) a))).inv H))
end SquareKit.Cubical.Cartesian.RecoverySeedEncoding
end

/- SeedEncodingNormalization -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedEncoding
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
  (R Q : Family (total T))
  (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
theorem seed_pi : Term.map (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).hom (mapSeed a T R Q f) =
    lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f) :=
  Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm _
theorem encoded_map :
    Term.map (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T (pair (𝟙 Γ) a))).hom
      (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f) = encodeMap f :=
  Term.map_iso_roundtrip (piReindexIso R (reindex Q (projection R)) (liftSub T (pair (𝟙 Γ) a))).symm _
theorem seed_normalized :
    Term.map (RecoveryPiMapsSubstitution.comparison T R Q (pair (𝟙 Γ) a)).hom (mapSeed a T R Q f) =
      lam (encodeMap f) := by
  have h := congrArg (Term.map (piSecondIso (reindex T (pair (𝟙 Γ) a))
    (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T (pair (𝟙 Γ) a)))).hom)
    (seed_pi a T R Q f)
  exact h.trans (congrArg lam (encoded_map a T R Q f))
end SquareKit.Cubical.Cartesian.RecoverySeedEncoding
end

/- SeedChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedChart
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u+1}} (T : Family Γ) (R Q : Family (total T)) (σ : Δ ⟶ Γ)
noncomputable def chart (m : Term (reindex (pi T (maps R Q)) σ)) :=
  EquivalenceFamilies.decodeMap (app (Term.map (RecoveryPiMapsSubstitution.comparison T R Q σ).hom m))
theorem map_split {Ξ : Context.{u+1}} {A B C : Family Ξ} (f : A ⟶ B) (g : B ⟶ C) (m : Term A) :
    Term.map (f ≫ g) m = Term.map g (Term.map f m) := rfl
theorem injective : Function.Injective (chart T R Q σ) := by
  intro m n h
  unfold chart at h
  have hm := congrArg EquivalenceFamilies.encodeMap h
  simp only [encode_decodeMap] at hm
  have hl := congrArg lam hm
  simp only [lam_app] at hl
  exact Term.map_injective_of_iso (RecoveryPiMapsSubstitution.comparison T R Q σ) hl
theorem conjugation {R' Q' : Family (total T)} (i : R ≅ R') (j : Q ≅ Q')
    (m : Term (reindex (pi T (maps R Q)) σ)) :
    chart T R' Q' σ (Term.map (Functor.whiskerLeft σ.mapElements (piSecondIso T (functionCongr i j)).hom) m) =
      (Functor.isoWhiskerLeft (liftSub T σ).mapElements i).inv ≫ chart T R Q σ m ≫
        (Functor.isoWhiskerLeft (liftSub T σ).mapElements j).hom := rfl
theorem composition {Ξ : Context.{u+1}} (ρ : Ξ ⟶ Δ)
    (m : Term (reindex (pi T (maps R Q)) (ρ ≫ σ))) :
    chart (reindex T σ) (reindex R (liftSub T σ)) (reindex Q (liftSub T σ)) ρ
      (Term.map (Functor.whiskerLeft ρ.mapElements (RecoveryPiMapsSubstitution.comparison T R Q σ).hom) m) =
    chart T R Q (ρ ≫ σ) m := rfl
theorem inverse_composition {Ξ : Context.{u+1}} (ρ : Ξ ⟶ Δ)
    (m : Term (reindex (pi (reindex T σ) (maps (reindex R (liftSub T σ)) (reindex Q (liftSub T σ)))) ρ)) :
    chart T R Q (ρ ≫ σ)
      (Term.map (Functor.whiskerLeft ρ.mapElements (RecoveryPiMapsSubstitution.comparison T R Q σ).inv) m) =
    chart (reindex T σ) (reindex R (liftSub T σ)) (reindex Q (liftSub T σ)) ρ m := by
  rw [← composition]
  exact congrArg (chart (reindex T σ) (reindex R (liftSub T σ)) (reindex Q (liftSub T σ)) ρ)
    (Term.map_iso_roundtrip (Functor.isoWhiskerLeft ρ.mapElements
      (RecoveryPiMapsSubstitution.comparison T R Q σ)).symm m)
theorem sandwich {Ξ : Context.{u+1}} (ρ : Ξ ⟶ Δ) {A B : Family Δ}
    (i : A ≅ B)
    (j : B ≅ pi (reindex T σ) (maps (reindex R (liftSub T σ)) (reindex Q (liftSub T σ))))
    (m : Term (reindex A ρ)) :
    chart T R Q (ρ ≫ σ)
      (Term.map (Functor.whiskerLeft ρ.mapElements (i ≪≫ j ≪≫ (RecoveryPiMapsSubstitution.comparison T R Q σ).symm).hom) m) =
    chart (reindex T σ) (reindex R (liftSub T σ)) (reindex Q (liftSub T σ)) ρ
      (Term.map (Functor.whiskerLeft ρ.mapElements j.hom)
        (Term.map (Functor.whiskerLeft ρ.mapElements i.hom) m)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.whiskerLeft_comp, map_split]
  exact inverse_composition T R Q σ ρ _
theorem reindex_chart {Ξ : Context.{u+1}} (ρ : Ξ ⟶ Δ)
    (m : Term (reindex (pi T (maps R Q)) σ)) :
    chart T R Q (ρ ≫ σ) (Term.reindex m ρ) =
      Functor.whiskerLeft (liftSub (reindex T σ) ρ).mapElements (chart T R Q σ m) := rfl
theorem seed_chart {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a))) :
    chart T R Q (pair (𝟙 Γ) a) (RecoveryEquivalenceMapPart.mapSeed a T R Q f) = f := by
  unfold chart
  rw [RecoverySeedEncoding.seed_normalized]
  simp only [app_lam, EquivalenceFamilies.decode_encodeMap]
theorem cast {τ : Δ ⟶ Γ} (h : σ = τ)
    (m : Term (reindex (pi T (maps R Q)) σ)) :
    HEq (chart T R Q τ (Term.map (eqToHom (congrArg (reindex (pi T (maps R Q))) h)) m))
      (chart T R Q σ m) := by
  cases h
  rfl
theorem map_cast {R Q : Family Γ} {τ : Δ ⟶ Γ} (h : σ = τ)
    (f : reindex R σ ⟶ reindex Q σ) :
    HEq ((eqToIso (congrArg (reindex R) h)).inv ≫ f ≫ (eqToIso (congrArg (reindex Q) h)).hom) f := by
  cases h
  simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl
end SquareKit.Cubical.Cartesian.RecoverySeedChart
end

/- ActualSeedChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoverySourceSeed RecoverySeedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def beforePoint :=
  RecoveryMotiveTransport.point (reindex (carrierBase a) σ) ((Term.reindex (carrierPoint a)) σ)
    (mapMotiveIso a σ s) (oldSeed a s σ)
noncomputable def conjugated := (preservationAtPoint a s σ).inv ≫
  Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (seedMap a s) ≫
  (RecoveryIdentityFields.fieldsAtPoint a s σ).hom
noncomputable def pointSub := pair (A := reindex (carrierBase a) σ) (𝟙 Δ) ((Term.reindex (carrierPoint a)) σ)
theorem before_chart :
  RecoverySeedChart.chart (targetData .carrier (σ ≫ a)) (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
    (pointSub a σ ≫ RecoverySIPData.newSub a σ) (beforePoint a s σ) =
  (Functor.isoWhiskerLeft (pointFields a σ).mapElements (preservationIso a σ s)).inv ≫
    RecoverySeedChart.chart (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
      (pointSub a σ ≫ RecoverySIPData.oldSub a σ) (oldSeed a s σ) ≫
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (uaFieldsIso a σ s)).hom := by
  have h := sandwich (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ) (pointSub a σ)
    (RecoveryPiMapsSubstitution.comparison (targetData .carrier a)
      (preservationWitnesses .carrier a s) (uaFields .carrier a s) (RecoverySIPData.oldSub a σ))
    (piSecondIso (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
      (functionCongr (preservationIso a σ s) (uaFieldsIso a σ s))) (oldSeed a s σ)
  exact h.trans ((conjugation (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
    _ _ (pointSub a σ) (preservationIso a σ s) (uaFieldsIso a σ s) _).trans
      (congrArg (fun f => (Functor.isoWhiskerLeft (pointFields a σ).mapElements (preservationIso a σ s)).inv ≫ f ≫
        (Functor.isoWhiskerLeft (pointFields a σ).mapElements (uaFieldsIso a σ s)).hom)
        (composition (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
          (RecoverySIPData.oldSub a σ) (pointSub a σ) (oldSeed a s σ))))
end SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
end

/- OldSeedChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoverySourceSeed RecoverySeedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem old_chart :
    RecoverySeedChart.chart (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
      (pointSub a σ ≫ RecoverySIPData.oldSub a σ) (oldSeed a s σ) =
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (seedMap a s) :=
  (reindex_chart (targetData .carrier a) (preservationWitnesses .carrier a s) (uaFields .carrier a s)
    (pair (A := carrierBase a) (𝟙 Γ) (carrierPoint a)) σ (seed a s)).trans
      (congrArg (Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements)
        (seed_chart (carrierPoint a) (targetData .carrier a)
          (preservationWitnesses .carrier a s) (uaFields .carrier a s) (seedMap a s)))
end SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
end

/- SeedPointCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoverySourceSeed RecoverySeedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem point_base : pointSub a σ ≫ RecoverySIPData.newSub a σ =
    pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)) :=
  congrArg (fun z : Term (carrierBase (σ ≫ a)) => pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) z)
    (RecoveryCarrierBase.point_reindex a σ)
theorem mapped_chart_cast :
    HEq (RecoverySeedChart.chart (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a))) (mappedSeed a s σ))
    (RecoverySeedChart.chart (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (pointSub a σ ≫ RecoverySIPData.newSub a σ) (beforePoint a s σ)) :=
  RecoverySeedChart.cast (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
    (pointSub a σ ≫ RecoverySIPData.newSub a σ) (point_base a σ) (beforePoint a s σ)
end SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
end

/- SeedMapCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedChart
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} {R Q : Family Γ} {σ τ : Δ ⟶ Γ}
theorem composite_cast (h : σ = τ) {A B : Family Δ}
    (i : A ≅ reindex R σ) (j : B ≅ reindex Q σ) (f : A ⟶ B) :
    HEq ((i ≪≫ eqToIso (congrArg (reindex R) h)).inv ≫ f ≫
      (j ≪≫ eqToIso (congrArg (reindex Q) h)).hom) (i.inv ≫ f ≫ j.hom) := by
  cases h
  simp only [eqToIso_refl, Iso.trans_refl]
  rfl
end SquareKit.Cubical.Cartesian.RecoverySeedChart
end

/- SeedNormalized -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoverySourceSeed RecoverySeedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def rawConjugated :=
  (Functor.isoWhiskerLeft (pointFields a σ).mapElements (preservationIso a σ s)).inv ≫
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (seedMap a s) ≫
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (uaFieldsIso a σ s)).hom
theorem before_chart_raw :
    RecoverySeedChart.chart (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (pointSub a σ ≫ RecoverySIPData.newSub a σ) (beforePoint a s σ) = rawConjugated a s σ :=
  (before_chart a s σ).trans (congrArg (fun f =>
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (preservationIso a σ s)).inv ≫ f ≫
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (uaFieldsIso a σ s)).hom) (old_chart a s σ))
theorem conjugated_raw : HEq (conjugated a s σ) (rawConjugated a s σ) :=
  composite_cast
    (R := preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (Q := uaFields .carrier (σ ≫ a) (Term.reindex s σ))
    (σ := pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (τ := identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ)
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (preservationIso a σ s))
    (Functor.isoWhiskerLeft (pointFields a σ).mapElements (uaFieldsIso a σ s))
    (Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (seedMap a s))
theorem mapped_chart :
    RecoverySeedChart.chart (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a))) (mappedSeed a s σ) =
    conjugated a s σ :=
  eq_of_heq ((mapped_chart_cast a s σ).trans ((heq_of_eq (before_chart_raw a s σ)).trans
    (conjugated_raw a s σ).symm))
theorem mapped_seed : mappedSeed a s σ =
    RecoveryEquivalenceMapPart.mapSeed (carrierPoint (σ ≫ a)) (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (conjugated a s σ) :=
  RecoverySeedChart.injective _ _ _ _ ((mapped_chart a s σ).trans
    (seed_chart (carrierPoint (σ ≫ a)) (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (conjugated a s σ)).symm)
end SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
end

/- ProposedActualSeed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryCanonicalInputs
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem actualSeed_map (h : loop a s = RecoveryIdentityLoop.proposedLoop a s) :
    RecoveryActualPreservation.seedMap a s =
      (RecoveryActualPreservation.seedIso a s).hom ≫ proposedMap a s ≫ (identityChart a s).inv := by
  unfold RecoveryActualPreservation.seedMap
  rw [actualIdentity_map a s h]
theorem actualConjugated_map (h : loop a s = RecoveryIdentityLoop.proposedLoop a s) :
    RecoveryActualSeedChart.conjugated a s σ =
      (RecoverySourceSeed.preservationAtPoint a s σ).inv ≫
      Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s) ≫
      Functor.whiskerLeft (delta a σ).mapElements (identityChart a s).inv ≫
      (fieldsAtPoint a s σ).hom := by
  unfold RecoveryActualSeedChart.conjugated
  rw [actualSeed_map a s h]
  simp only [Functor.whiskerLeft_comp, Category.assoc, delta]
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- EncodedSeedBridge -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mappedSeedH
    (H : Term (homogeneousPath _
      (EquivalenceFamilies.encodeMap
        (A := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (B := reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (conjugated a s σ))
      (EquivalenceFamilies.encodeMap
        (A := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (B := reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (seedMap (σ ≫ a) (Term.reindex s σ))))) :
    Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))) :=
  Term.map (PathMapCoherence.endpointIso (mapped_seed a s σ).symm rfl).hom
    (RecoverySeedEncoding.fromMaps (carrierPoint (σ ≫ a)) (targetData .carrier (σ ≫ a))
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
      (conjugated a s σ) (seedMap (σ ≫ a) (Term.reindex s σ)) H)
noncomputable def fullRecords
    (H : Term (homogeneousPath _
      (EquivalenceFamilies.encodeMap
        (A := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (B := reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (conjugated a s σ))
      (EquivalenceFamilies.encodeMap
        (A := reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (B := reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
          (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (seedMap (σ ≫ a) (Term.reindex s σ))))) :=
  seedContract a s σ (mappedSeedH a s σ H)
end SquareKit.Cubical.Cartesian.RecoveryActualSeedChart
end

/- NativeActualSeedMaps -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def actualMaps
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (Term.reindex s σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (Term.reindex s σ)) :=
  mapPathEndpoints _ _ (seedAssembly a s σ hs)
    (RecoveryActualSeedChart.conjugated a s σ)
    (RecoveryActualPreservation.seedMap (σ ≫ a) (Term.reindex s σ))
    (actualConjugated_map a s σ h).symm (actualSeed_map (σ ≫ a) (Term.reindex s σ) h').symm
end SquareKit.Cubical.Cartesian.RecoverySeedAssembled
end

/- MapPathContext -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies
universe u
noncomputable def mapPathContext {Γ : Context.{u+1}} {A B : Family Γ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (Δ : Context.{u+1}) (A' B' : Family Δ) (f' g' : A' ⟶ B')
    (e : Γ = Δ) (eA : HEq A A') (eB : HEq B B') (hf : HEq f f') (hg : HEq g g') :
    Term (homogeneousPath (maps A' B') (encodeMap f') (encodeMap g')) := by
  cases e
  cases eq_of_heq eA
  cases eq_of_heq eB
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact H
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeSeedEncodingContext -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable
    (hs : Functor.whiskerLeft (delta a σ).mapElements (RecoveryActualPreservation.seedIso a s).hom ≫
      (RecoverySourceSeed.fieldPathComparison a s σ).hom =
      (RecoverySourceSeed.preservationAtPoint a s σ).hom ≫
        (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom)
    (h : loop a s = RecoveryIdentityLoop.proposedLoop a s)
    (h' : loop (σ ≫ a) (Term.reindex s σ) = RecoveryIdentityLoop.proposedLoop (σ ≫ a) (Term.reindex s σ))
noncomputable def encodingPathCore := mapPathContext _ _ (actualMaps a s σ hs h h')
noncomputable def encodingContextCore := encodingPathCore a s σ hs h h'
  (total (reindex (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
noncomputable def encodingFamilyCore := encodingContextCore a s σ hs h h'
  (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
    (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
  (reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
    (liftSub (targetData .carrier (σ ≫ a)) (pair (A := carrierBase (σ ≫ a)) (𝟙 Δ) (carrierPoint (σ ≫ a)))))
noncomputable def encodingMapsCore := encodingFamilyCore a s σ hs h h'
  (RecoveryActualSeedChart.conjugated a s σ) (RecoveryActualPreservation.seedMap (σ ≫ a) (Term.reindex s σ))
noncomputable def encodingContextEq := encodingMapsCore a s σ hs h h' rfl
noncomputable def encodingFamiliesEq := encodingContextEq a s σ hs h h' HEq.rfl HEq.rfl
noncomputable def encodingMaps := encodingFamiliesEq a s σ hs h h' HEq.rfl HEq.rfl
noncomputable def mappedSeedComparison := RecoveryActualSeedChart.mappedSeedH a s σ (encodingMaps a s σ hs h h')
end SquareKit.Cubical.Cartesian.RecoverySeedAssembled
end
