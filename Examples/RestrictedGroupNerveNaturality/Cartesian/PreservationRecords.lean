import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationExtension
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityLoop
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeFields

/- SeedExtension -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySeedExtension
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A) (Q : Family (total A))
abbrev seeds := reindex Q (pair (𝟙 Γ) a)
abbrev pulledSeeds := reindex (seeds A a Q) (projection A)
def swap : total (pulledSeeds A a Q) ⟶ total (reindex A (projection (seeds A a Q))) :=
  pair (pair (projection (pulledSeeds A a Q) ≫ projection A) (generic (pulledSeeds A a Q)))
    ((Term.reindex (generic A) (projection (pulledSeeds A a Q))))
variable (c : Contractible A) (FA : Filling A) (hFA : FA.Lawful) (FQ : Filling Q)
noncomputable def genericExtension : Term (reindex Q (liftSub A (projection (seeds A a Q)))) :=
  extendSection (c.reindex (projection (seeds A a Q))) ((Term.reindex a (projection (seeds A a Q))))
    (reindex Q (liftSub A (projection (seeds A a Q)))) (generic (seeds A a Q))
    (FA.reindex (projection (seeds A a Q))) (hFA.reindex _) (FQ.reindex (liftSub A (projection (seeds A a Q))))
noncomputable def extensionMap : pulledSeeds A a Q ⟶ Q :=
  IntervalTransport.mapOfSection ((Term.reindex (genericExtension A a Q c FA hFA FQ) (swap A a Q)))
variable (hFQ : FQ.Lawful) (q : Term (seeds A a Q))
include hFQ in
theorem extensionMap_apply :
    Term.map (extensionMap A a Q c FA hFA FQ) ((Term.reindex q (projection A))) =
      extendSection c a Q q FA hFA FQ := by
  have h := RecoverySectionSubstitution.extendSection_reindex
    (c.reindex (projection (seeds A a Q))) ((Term.reindex a (projection (seeds A a Q))))
    (reindex Q (liftSub A (projection (seeds A a Q)))) (generic (seeds A a Q))
    (FA.reindex (projection (seeds A a Q))) (hFA.reindex _) (FQ.reindex (liftSub A (projection (seeds A a Q))))
    (hFQ.reindex _) (pair (𝟙 Γ) q)
  exact h
noncomputable def seedPath (r : Term (seeds A a Q))
    (H : Term (homogeneousPath (seeds A a Q) q r)) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA FQ)
      (extendSection c a Q r FA hFA FQ)) := by
  let h := homogeneousPathMap (extensionMap A a Q c FA hFA FQ)
    (homogeneousReindex H (projection A))
  exact pathLam (pathApp h)
    ((pathApp_zero h).trans (extensionMap_apply A a Q c FA hFA FQ hFQ q))
    ((pathApp_one h).trans (extensionMap_apply A a Q c FA hFA FQ hFQ r))
end SquareKit.Cubical.Cartesian.RecoverySeedExtension

namespace SquareKit.Cubical.Cartesian.RecoverySeedEquivalence
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceMapPart RecoveryMapExtensionSubstitution
universe u
variable {Γ : Context.{u}} {D : Family Γ}
variable (c : Contractible D) (a : Term D)
  (T : Family (total D)) (R Q : Family (total T))
  (f g : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
  (E : HomotopyEquivalence f) (J : HomotopyEquivalence g)
  (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
  (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def mapsPath
    (h : Term (homogeneousPath (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a))
      (mapSeed a T R Q f) (mapSeed a T R Q g))) :
    Term (homogeneousPath (maps R Q)
      (app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ))
      (app (sectionOf c a T R Q g FD hFD FT hFT FR hFR FQ))) :=
  app (Term.map (FunctionPaths.decomposition _ _).hom
    (RecoverySeedExtension.seedPath D a (pi T (maps R Q)) c FD hFD
      (piFilling FT hFT (mapsFilling FR hFR FQ))
      (piFilling_lawful FT hFT _ (mapsFilling_lawful FR hFR FQ hFQ))
      (mapSeed a T R Q f) (mapSeed a T R Q g) h))
include hFQ in
theorem recordMap :
    sigmaFst (equivSections R Q (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ)) =
    app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ) := by
  change encodeMap (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 = _
  rw [actual_map]
  exact encode_decodeMap _
noncomputable def wholePath
    (h : Term (homogeneousPath (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a))
      (mapSeed a T R Q f) (mapSeed a T R Q g))) :
    Term (homogeneousPath (equiv R Q)
      (equivSections R Q (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ))
      (equivSections R Q (equivalenceFromPoint c a T R Q g J FD hFD FT hFT FR hFR FQ hFQ))) := by
  apply RecoveryEquivalenceWitness.liftPath _ _ _ FR hFR FQ hFQ
  let p := mapsPath c a T R Q f g FD hFD FT hFT FR hFR FQ hFQ h
  exact pathLam (pathApp p)
    ((pathApp_zero p).trans (recordMap c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).symm)
    ((pathApp_one p).trans (recordMap c a T R Q g J FD hFD FT hFT FR hFR FQ hFQ).symm)
end SquareKit.Cubical.Cartesian.RecoverySeedEquivalence
end

/- ExtensionBaseProbe -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A)
  (c : Contractible A) (d : Contractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (Q : Family (total B)) (q : Term (reindex Q (pair (𝟙 Γ) (Term.map f a))))
  (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def basePath :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (extendSection c a (reindex Q (PiDomain.baseMap f)) q FA hFA (FQ.reindex (PiDomain.baseMap f)))
      ((Term.reindex (extendSection d (Term.map f a) Q q FB hFB FQ) (PiDomain.baseMap f)))) :=
  RecoveryIdentityBaseMap.extensionPath A B f a Q q FQ hFQ c d FA hFA FB hFB
variable (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparison
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) (Term.map f a)))
      (RecoveryMotiveTransport.point A a i r) q)) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom (extendSection c a R r FA hFA FR))
      ((Term.reindex (extendSection d (Term.map f a) Q q FB hFB FQ) (PiDomain.baseMap f)))) := by
  let F := FQ.reindex (PiDomain.baseMap f)
  let hF := hFQ.reindex (PiDomain.baseMap f)
  let r' := RecoveryMotiveTransport.point A a i r
  let h₀ := RecoveryExtensionChoices.motiveFillers c a _ r' FA hFA (FR.transport i) F
    (Filling.transport_lawful i FR hFR) hF
  let h₁ := RecoverySeedExtension.seedPath A a _ c FA hFA F hF r' q H
  let h₂ := basePath f a c d FA hFA FB hFB Q q FQ hFQ
  let p := homogeneousConcat F hF h₀ (homogeneousConcat F hF h₁ h₂)
  exact pathLam (pathApp p)
    ((pathApp_zero p).trans (RecoveryMotiveTransport.extendSection_transport A a i r FR c FA hFA).symm)
    (pathApp_one p)
end SquareKit.Cubical.Cartesian.RecoveryExtensionBase
end

/- ExtensionBaseAt -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A) (b : Term B)
  (hb : Term.map f a = b) (Q : Family (total B))
def pointIso : reindex Q (pair (𝟙 Γ) (Term.map f a)) ≅ reindex Q (pair (𝟙 Γ) b) :=
  eqToIso (congrArg (fun z => reindex Q (pair (𝟙 Γ) z)) hb)
variable (c : Contractible A) (d : Contractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (q : Term (reindex Q (pair (𝟙 Γ) b))) (FQ : Filling Q) (hFQ : FQ.Lawful)
  (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparisonAt
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) b))
      (Term.map (pointIso f a b hb Q).hom (RecoveryMotiveTransport.point A a i r)) q)) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom (extendSection c a R r FA hFA FR))
      ((Term.reindex (extendSection d b Q q FB hFB FQ) (PiDomain.baseMap f)))) := by
  cases hb
  exact comparison f a c d FA hFA FB hFB Q q FQ hFQ R i r FR hFR H
end SquareKit.Cubical.Cartesian.RecoveryExtensionBase
end

/- ExtensionSections -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A) (b : Term B)
  (hb : Term.map f a = b) (Q : Family (total B))
variable (c : Contractible A) (d : Contractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (q : Term (reindex Q (pair (𝟙 Γ) b))) (FQ : Filling Q) (hFQ : FQ.Lawful)
  (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparisonSections
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) b))
      (Term.map (pointIso f a b hb Q).hom (RecoveryMotiveTransport.point A a i r)) q))
    (x : Term R) (y : Term Q)
    (hx : x = extendSection c a R r FA hFA FR)
    (hy : y = extendSection d b Q q FB hFB FQ) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom x) (Term.reindex y (PiDomain.baseMap f))) := by
  let P := comparisonAt f a b hb Q c d FA hFA FB hFB q FQ hFQ R i r FR hFR H
  exact pathLam (pathApp P)
    ((pathApp_zero P).trans (congrArg (Term.map i.hom) hx).symm)
    ((pathApp_one P).trans (congrArg (fun t => (Term.reindex t (PiDomain.baseMap f))) hy).symm)
end SquareKit.Cubical.Cartesian.RecoveryExtensionBase
end

/- ActualExtensionData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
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
    ((Term.reindex (carrierPoint a) σ)) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
    (mapMotive (σ ≫ a) ((Term.reindex s σ)))).hom
    (RecoveryMotiveTransport.point (reindex (carrierBase a) σ) ((Term.reindex (carrierPoint a) σ))
      (mapMotiveIso a σ s) (oldSeed a s σ))
theorem mapSection_reindex : (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ)) =
    extendSection ((equivalenceTotal a).reindex σ) ((Term.reindex (carrierPoint a) σ))
      (reindex (mapMotive a s) (RecoverySIPData.oldSub a σ)) (oldSeed a s σ)
      ((carrierBaseFilling a).reindex σ) ((carrierBaseFilling_lawful a).reindex σ)
      ((motiveFilling a s).reindex (RecoverySIPData.oldSub a σ)) :=
  (congrArg (fun t => (Term.reindex t (RecoverySIPData.oldSub a σ))) (mapSection_eq a s)).trans
    (RecoverySectionSubstitution.extendSection_reindex (equivalenceTotal a) (carrierPoint a)
      (mapMotive a s) (seed a s) (carrierBaseFilling a) (carrierBaseFilling_lawful a)
      (motiveFilling a s) (motiveFilling_lawful a s) σ)
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- ActualExtensionComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def sectionCore :=
  RecoveryExtensionBase.comparisonSections (RecoveryCarrierBase.comparison a σ).hom
    ((Term.reindex (carrierPoint a) σ)) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
    (mapMotive (σ ≫ a) ((Term.reindex s σ)))
    ((equivalenceTotal a).reindex σ) (equivalenceTotal (σ ≫ a))
    ((carrierBaseFilling a).reindex σ) ((carrierBaseFilling_lawful a).reindex σ)
    (carrierBaseFilling (σ ≫ a)) (carrierBaseFilling_lawful (σ ≫ a))
    (seed (σ ≫ a) ((Term.reindex s σ))) (motiveFilling (σ ≫ a) ((Term.reindex s σ)))
    (motiveFilling_lawful (σ ≫ a) ((Term.reindex s σ)))
    (reindex (mapMotive a s) (RecoverySIPData.oldSub a σ)) (mapMotiveIso a σ s)
    (oldSeed a s σ) ((motiveFilling a s).reindex (RecoverySIPData.oldSub a σ))
    ((motiveFilling_lawful a s).reindex (RecoverySIPData.oldSub a σ))
noncomputable def mapSectionComparison := fun H =>
  sectionCore a s σ H
    ((Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ)))
    (mapSection (σ ≫ a) ((Term.reindex s σ)))
    (mapSection_reindex a s σ) (mapSection_eq (σ ≫ a) ((Term.reindex s σ)))
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- PiMapEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPiMapEvaluation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u}} (T : Family Γ) (R Q : Family (total T)) (σ : Δ ⟶ Γ)
theorem app_comparison (m : Term (pi T (maps R Q))) :
    app (Term.map (RecoveryPiMapsSubstitution.comparison T R Q σ).hom (Term.reindex m σ)) =
    Term.map (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T σ)).hom
      (Term.reindex (app m) (liftSub T σ)) := rfl
theorem decode_app_comparison (m : Term (pi T (maps R Q))) :
    EquivalenceFamilies.decodeMap (app (Term.map (RecoveryPiMapsSubstitution.comparison T R Q σ).hom (Term.reindex m σ))) =
      Functor.whiskerLeft (liftSub T σ).mapElements (EquivalenceFamilies.decodeMap (app m)) := rfl
variable {Ξ : Context.{u+1}} {A B C D : Family Ξ}
theorem decode_conjugate (i : A ≅ C) (j : B ≅ D) (m : Term (maps A B)) :
    EquivalenceFamilies.decodeMap (Term.map (functionCongr i j).hom m) = i.inv ≫ EquivalenceFamilies.decodeMap m ≫ j.hom := rfl
end SquareKit.Cubical.Cartesian.RecoveryPiMapEvaluation
end

/- PiMapConjugation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPiMapEvaluation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} (T : Family Γ) {R Q R' Q' : Family (total T)}
theorem app_conjugation (i : R ≅ R') (j : Q ≅ Q') (m : Term (pi T (maps R Q))) :
    app (Term.map (piSecondIso T (functionCongr i j)).hom m) =
      Term.map (functionCongr i j).hom (app m) := rfl
theorem decode_app_conjugation (i : R ≅ R') (j : Q ≅ Q') (m : Term (pi T (maps R Q))) :
    EquivalenceFamilies.decodeMap (app (Term.map (piSecondIso T (functionCongr i j)).hom m)) =
      i.inv ≫ EquivalenceFamilies.decodeMap (app m) ≫ j.hom := rfl
variable {Ξ : Context.{u}} {A B C D : Family Ξ}
theorem cancel_composite (i : A ≅ B) (j : B ≅ C) (k : D ≅ C) (m : Term A) :
    Term.map k.hom (Term.map (i ≪≫ j ≪≫ k.symm).hom m) =
      Term.map j.hom (Term.map i.hom m) := by
  exact Term.map_iso_roundtrip k.symm (Term.map j.hom (Term.map i.hom m))
end SquareKit.Cubical.Cartesian.RecoveryPiMapEvaluation
end

/- ActualMapEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryPiMapEvaluation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldNormalization := RecoveryPiMapsSubstitution.comparison (targetData .carrier a)
  (preservationWitnesses .carrier a s) (uaFields .carrier a s) (RecoverySIPData.oldSub a σ)
noncomputable def newNormalization := RecoveryPiMapsSubstitution.comparison (targetData .carrier (σ ≫ a))
  (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
  (RecoverySIPData.newSub a σ)
noncomputable def midNormalization := piSecondIso (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
  (functionCongr (preservationIso a σ s) (uaFieldsIso a σ s))
noncomputable def oldNormalizedSection := Term.map (newNormalization a s σ).hom
  (Term.map (mapMotiveIso a σ s).hom (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ)))
noncomputable def newNormalizedSection := Term.map (newNormalization a s σ).hom
  (Term.reindex (mapSection (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ))
theorem old_normalized : oldNormalizedSection a s σ =
    Term.map (midNormalization a s σ).hom
      (Term.map (oldNormalization a s σ).hom (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ))) :=
  cancel_composite (oldNormalization a s σ) (midNormalization a s σ) (newNormalization a s σ)
    (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ))
theorem old_decoded : EquivalenceFamilies.decodeMap (app (oldNormalizedSection a s σ)) =
    (preservationIso a σ s).inv ≫
      Functor.whiskerLeft (oldFields a σ).mapElements (preservationFieldsEquivalence .carrier a s).1 ≫
      (uaFieldsIso a σ s).hom := by
  have h := congrArg (fun t => EquivalenceFamilies.decodeMap (app t)) (old_normalized a s σ)
  have e := decode_app_conjugation _ (preservationIso a σ s) (uaFieldsIso a σ s)
    (Term.map (oldNormalization a s σ).hom (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ)))
  have d := (decode_app_comparison (targetData .carrier a) (preservationWitnesses .carrier a s)
    (uaFields .carrier a s) (RecoverySIPData.oldSub a σ) (mapSection a s)).trans
      (congrArg (Functor.whiskerLeft (oldFields a σ).mapElements) (map_eq a s).symm)
  exact h.trans (e.trans (congrArg (fun f => (preservationIso a σ s).inv ≫ f ≫ (uaFieldsIso a σ s).hom) d))
theorem new_decoded : EquivalenceFamilies.decodeMap (app (newNormalizedSection a s σ)) =
    Functor.whiskerLeft (newFields a σ).mapElements
      (preservationFieldsEquivalence .carrier (σ ≫ a) (Term.reindex s σ)).1 :=
  (decode_app_comparison (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (uaFields .carrier (σ ≫ a) (Term.reindex s σ))
    (RecoverySIPData.newSub a σ) (mapSection (σ ≫ a) (Term.reindex s σ))).trans
      (congrArg (Functor.whiskerLeft (newFields a σ).mapElements) (map_eq (σ ≫ a) (Term.reindex s σ)).symm)
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- ActualRecordComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldPreservationRecord :
    Σ f : reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ) ⟶
      reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ), HomotopyEquivalence f :=
  ⟨_, ((preservationFieldsEquivalence .carrier a s).2.reindex (oldFields a σ)).conjugateIso
    (preservationIso a σ s).symm (uaFieldsIso a σ s)⟩
noncomputable def newPreservationRecord := RecoveryEquivalenceWitness.reindexRecord
  (preservationFieldsEquivalence .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)
theorem old_map_encoded : app (oldNormalizedSection a s σ) = encodeMap (oldPreservationRecord a s σ).1 :=
  (encode_decodeMap (app (oldNormalizedSection a s σ))).symm.trans
    (congrArg encodeMap (old_decoded a s σ))
theorem new_map_encoded : app (newNormalizedSection a s σ) = encodeMap (newPreservationRecord a s σ).1 :=
  (encode_decodeMap (app (newNormalizedSection a s σ))).symm.trans
    (congrArg encodeMap (new_decoded a s σ))
noncomputable def recordsFromSections
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ))
      (Term.map (mapMotiveIso a σ s).hom (Term.reindex (mapSection a s) (RecoverySIPData.oldSub a σ)))
      (Term.reindex (mapSection (σ ≫ a) (Term.reindex s σ)) (RecoverySIPData.newSub a σ)))) :
    Term (homogeneousPath _ (equivSections _ _ (oldPreservationRecord a s σ))
      (equivSections _ _ (newPreservationRecord a s σ))) := by
  let h := RecoveryRightInput.appPath (homogeneousPathMap (newNormalization a s σ).hom H)
  let p := pathLam (pathApp h) ((pathApp_zero h).trans (old_map_encoded a s σ))
    ((pathApp_one h).trans (new_map_encoded a s σ))
  exact RecoveryEquivalenceWitness.liftPath _ _ p
    ((preservationWitnessesFilling .carrier (σ ≫ a) (Term.reindex s σ)).1.reindex (newFields a σ))
    ((preservationWitnessesFilling .carrier (σ ≫ a) (Term.reindex s σ)).2.reindex (newFields a σ))
    ((uaFieldsFilling .carrier (σ ≫ a) (Term.reindex s σ)).1.reindex (newFields a σ))
    ((uaFieldsFilling .carrier (σ ≫ a) (Term.reindex s σ)).2.reindex (newFields a σ))
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- ActualPreservationFromSeed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def recordsFromSeed := fun H =>
  recordsFromSections a s σ (mapSectionComparison a s σ H)
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- SeedContractBridge -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualPreservation
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native.SIP RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)

theorem mappedSeed_body_eq : mappedSeed a s σ =
    Term.map (RecoveryExtensionBase.pointIso (RecoveryCarrierBase.comparison a σ).hom
      ((Term.reindex (carrierPoint a)) σ) (carrierPoint (σ ≫ a)) (RecoveryCarrierBase.point_reindex a σ)
      (mapMotive (σ ≫ a) (Term.reindex s σ))).hom
      (RecoveryMotiveTransport.point (reindex (carrierBase a) σ) ((Term.reindex (carrierPoint a)) σ)
        (mapMotiveIso a σ s) (oldSeed a s σ)) := rfl

noncomputable def recordsFromMappedSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  recordsFromSeed a s σ
    (SeedActualPrefix.retag H (mappedSeed_body_eq a s σ) rfl)

noncomputable def seedContract
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :
    Term (homogeneousPath _ (equivSections _ _ (oldPreservationRecord a s σ))
      (equivSections _ _ (newPreservationRecord a s σ))) := recordsFromMappedSeed a s σ H
end SquareKit.Cubical.Cartesian.RecoveryActualPreservation
end

/- WholeRecordEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeRecord
open CategoryTheory EquivalenceFamilies
universe u v
section Generic
variable {C : Type u} [Category.{v} C] {A B C₀ D E F : C}
  (i : A ⟶ B) (f : B ⟶ C₀) (j : C₀ ⟶ D) (g : D ⟶ E) (h : C₀ ⟶ F) (k : F ⟶ E)
theorem compose_square (H : h ≫ k = j ≫ g) : (i ≫ f ≫ j) ≫ g = (i ≫ f ≫ h) ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => i ≫ f ≫ m) H.symm
end Generic
variable {Γ : Context.{u}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
noncomputable def applyWhole
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) := homogeneousPathMap g (RecoveryEquivalencePathEvaluation.applyAt e d H x)
end SquareKit.Cubical.Cartesian.RecoveryWholeRecord
end

/- ActualWholeEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def newReconstruction := Functor.whiskerLeft (newFields a σ).mapElements
  (fieldsToWhole (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (Term.reindex s σ)))
noncomputable def oldWholeMap := (preservationIso a σ s).inv ≫
  Functor.whiskerLeft (oldFields a σ).mapElements (preservationToWhole .carrier a s) ≫ (wholeIso a σ s).hom
noncomputable def newWholeMap := Functor.whiskerLeft (newFields a σ).mapElements
  (preservationToWhole .carrier (σ ≫ a) (Term.reindex s σ))
theorem old_whole_map : (oldPreservationRecord a s σ).1 ≫ newReconstruction a σ s = oldWholeMap a σ s := by
  exact RecoveryWholeRecord.compose_square (preservationIso a σ s).inv
    (Functor.whiskerLeft (oldFields a σ).mapElements (preservationFieldsEquivalence .carrier a s).1)
    (uaFieldsIso a σ s).hom (newReconstruction a σ s)
    (Functor.whiskerLeft (oldFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s)))
    (wholeIso a σ s).hom (reconstruction_square a σ s)
theorem new_whole_map : (newPreservationRecord a s σ).1 ≫ newReconstruction a σ s = newWholeMap a σ s := rfl
end SquareKit.Cubical.Cartesian.RecoveryActualWhole
end
