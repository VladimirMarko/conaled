import SquareKit.Internal.Cubical.StructureMapNaturality.Recovery
import SquareKit.Internal.Cubical.SelectedInverseSubstitution

/-! Rebuilt pointed-field substitution retains the complete chosen carrier equivalence.
The comparisons below connect the actual preservation family and native ua path. -/

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u v
theorem record_comp {Ξ Ω Θ : Context.{v}} {A B : Family Ξ}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Ω ⟶ Ξ) (τ : Θ ⟶ Ω) :
    RecoveryEquivalenceWitness.reindexRecord (RecoveryEquivalenceWitness.reindexRecord e σ) τ =
      RecoveryEquivalenceWitness.reindexRecord e (τ ≫ σ) :=
  Sigma.ext rfl (heq_of_eq (e.2.reindex_comp σ τ))
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def oldFields := liftSub (targetData .carrier a) (RecoverySIPData.oldSub a σ)
noncomputable def newFields : total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) ⟶
    total (targetData .carrier (σ ≫ a)) :=
  liftSub (targetData .carrier (σ ≫ a)) (RecoverySIPData.newSub a σ)
variable (s : Term (liftedDecode a))
theorem source_eq : (sourceStructure .carrier a s).reindex (oldFields a σ) =
    (sourceStructure .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ) := rfl
theorem target_eq : (targetStructure .carrier a).reindex (oldFields a σ) =
    (targetStructure .carrier (σ ≫ a)).reindex (newFields a σ) := rfl
theorem map_eq :
    Functor.whiskerLeft (oldFields a σ ≫ projection (targetData .carrier a)).mapElements (carrierEquivalence a).1 =
    Functor.whiskerLeft (newFields a σ ≫ projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1 :=
  congrArg (fun f => Functor.whiskerLeft
    (projection (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))).mapElements f)
    (congrArg Sigma.fst (RecoverySIPData.records a σ))
theorem mappedSource_eq :
    Term.map (Functor.whiskerLeft (oldFields a σ ≫ projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) ((sourceStructure .carrier a s).reindex (oldFields a σ)) =
    Term.map (Functor.whiskerLeft (newFields a σ ≫ projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1)
      ((sourceStructure .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ)) :=
  congrArg₂ (fun f z => Term.map f z) (map_eq a σ) (source_eq a σ s)
noncomputable def preservationIso :
    reindex (preservationWitnesses .carrier a s) (oldFields a σ) ≅
    reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ) := by
  let π := projection (targetData .carrier a)
  let π' := projection (targetData .carrier (σ ≫ a))
  let j₀ := preservesReindexIso .carrier
    (Functor.whiskerLeft π.mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft π.mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (oldFields a σ)
  let j₁ := preservesReindexIso .carrier
    (Functor.whiskerLeft π'.mapElements (carrierEquivalence (σ ≫ a)).1)
    (Functor.whiskerLeft π'.mapElements (carrierEquivalence (σ ≫ a)).2.selectedInverse)
    (sourceStructure .carrier (σ ≫ a) (s.reindex σ)) (targetStructure .carrier (σ ≫ a)) (newFields a σ)
  exact j₀ ≪≫ eqToIso (congrArg₂ (fun l r => homogeneousPath _ l r)
    (mappedSource_eq a σ s) (target_eq a σ)) ≪≫ j₁.symm
theorem fieldRecords :
    RecoveryEquivalenceWitness.reindexRecord
      (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence a) (projection (targetData .carrier a)))
      (oldFields a σ) =
    RecoveryEquivalenceWitness.reindexRecord
      (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
      (newFields a σ) := by
  let π := projection (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
  have h := congrArg (fun e => RecoveryEquivalenceWitness.reindexRecord e π) (RecoverySIPData.records a σ)
  have h₀ := (record_comp (carrierEquivalence a) (projection (targetData .carrier a)) (oldFields a σ)).trans
    (record_comp (carrierEquivalence a) (RecoverySIPData.oldSub a σ) π).symm
  have h₁ := (record_comp (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))) (newFields a σ)).trans
    (record_comp (carrierEquivalence (σ ≫ a)) (RecoverySIPData.newSub a σ) π).symm
  exact h₀.trans (h.trans h₁.symm)
noncomputable def oldUa := SmallUniverse.NativeUnivalence.reindexPath (uaPath .carrier a s) (oldFields a σ)
noncomputable def newUa : Term (paths (oldFields a σ ≫ sourceCode .carrier a)
    (oldFields a σ ≫ targetCode .carrier a)) :=
  SmallUniverse.NativeUnivalence.reindexPath (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)
noncomputable def oldRecord :
    Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f :=
  RecoveryEquivalenceWitness.reindexRecord
    (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence a) (projection (targetData .carrier a)))
    (oldFields a σ)
noncomputable def newRecord :
    Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f :=
  RecoveryEquivalenceWitness.reindexRecord
    (RecoveryEquivalenceWitness.reindexRecord (carrierEquivalence (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (newFields a σ)
theorem records_eq : oldRecord a σ = newRecord a σ := fieldRecords a σ
noncomputable def oldRecordedUa := ua (oldFields a σ ≫ sourceCode .carrier a)
  (oldFields a σ ≫ targetCode .carrier a) (oldRecord a σ).1 (oldRecord a σ).2
noncomputable def newRecordedUa := ua (oldFields a σ ≫ sourceCode .carrier a)
  (oldFields a σ ≫ targetCode .carrier a) (newRecord a σ).1 (newRecord a σ).2
theorem recordedUa_eq : oldRecordedUa a σ = newRecordedUa a σ :=
  congrArg (fun e : Σ f : liftedDecode (oldFields a σ ≫ sourceCode .carrier a) ⟶
      liftedDecode (oldFields a σ ≫ targetCode .carrier a), HomotopyEquivalence f =>
    ua (oldFields a σ ≫ sourceCode .carrier a) (oldFields a σ ≫ targetCode .carrier a) e.1 e.2)
    (records_eq a σ)
theorem oldUa_eq : oldUa a σ s = oldRecordedUa a σ :=
  (congrArg (fun p => SmallUniverse.NativeUnivalence.reindexPath p (oldFields a σ))
    (uaPath_beta .carrier a s)).trans (ua_reindex _ _ _ _ (oldFields a σ))
theorem newUa_eq : newUa a σ s = newRecordedUa a σ :=
  (congrArg (fun p => SmallUniverse.NativeUnivalence.reindexPath p (newFields a σ))
    (uaPath_beta .carrier (σ ≫ a) (s.reindex σ))).trans (ua_reindex _ _ _ _ (newFields a σ))
theorem uaPath_eq : oldUa a σ s = newUa a σ s :=
  (oldUa_eq a σ s).trans ((recordedUa_eq a σ).trans (newUa_eq a σ s).symm)
end SquareKit.Cubical.Presheaf.RecoveryPointedFields

namespace SquareKit.Cubical.Presheaf.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u v
theorem fields_eq {Ξ : Context.{v}} {A : Family Ξ} {S : Family (total A)}
    (z₀ z₁ w₀ w₁ : Term (sigma A S))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q) :
    reindex (StructuredIdentity.StructuredPaths.fields z₀ z₁) (pair (𝟙 Ξ) p) =
    reindex (StructuredIdentity.StructuredPaths.fields w₀ w₁) (pair (𝟙 Ξ) q) := by
  subst w₀
  subst w₁
  cases eq_of_heq hp
  rfl
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
variable (s : Term (liftedDecode a))
theorem sourceObject_eq : (sourceObject .carrier a s).reindex (oldFields a σ) =
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ) := rfl
theorem targetObject_eq : (targetObject .carrier a).reindex (oldFields a σ) =
    (targetObject .carrier (σ ≫ a)).reindex (newFields a σ) := rfl
noncomputable def uaFieldsIso :
    reindex (uaFields .carrier a s) (oldFields a σ) ≅
    reindex (uaFields .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ) := by
  let j₀ := StructuredIdentity.UaComparison.fieldsReindexIso
    (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s) (oldFields a σ)
  let j₁ := StructuredIdentity.UaComparison.fieldsReindexIso
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)
  have hp : HEq (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
      (homogeneousReindex (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)) :=
    heq_of_eq (uaPath_eq a σ s)
  have h := fields_eq
    (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    ((sourceObject .carrier a s).reindex (oldFields a σ))
    ((targetObject .carrier a).reindex (oldFields a σ))
    ((sourceObject .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ))
    ((targetObject .carrier (σ ≫ a)).reindex (newFields a σ))
    (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
    (homogeneousReindex (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ))
    (sourceObject_eq a σ s) (targetObject_eq a σ) hp
  exact j₀ ≪≫ eqToIso h ≪≫ j₁.symm
end SquareKit.Cubical.Presheaf.RecoveryPointedFields

namespace SquareKit.Cubical.Presheaf.RecoveryPointedFields
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
variable (s : Term (liftedDecode a))
noncomputable def mapMotive := pi (targetData .carrier a)
  (maps (preservationWitnesses .carrier a s) (uaFields .carrier a s))
noncomputable def mapMotiveIso :
    reindex (mapMotive a s) (RecoverySIPData.oldSub a σ) ≅
    reindex (mapMotive (σ ≫ a) (s.reindex σ)) (RecoverySIPData.newSub a σ) :=
  RecoveryPiMapsSubstitution.comparison (targetData .carrier a)
    (preservationWitnesses .carrier a s) (uaFields .carrier a s) (RecoverySIPData.oldSub a σ) ≪≫
  piSecondIso (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
    (functionCongr (preservationIso a σ s) (uaFieldsIso a σ s)) ≪≫
  (RecoveryPiMapsSubstitution.comparison (targetData .carrier (σ ≫ a))
    (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (uaFields .carrier (σ ≫ a) (s.reindex σ)) (RecoverySIPData.newSub a σ)).symm
end SquareKit.Cubical.Presheaf.RecoveryPointedFields

set_option backward.isDefEq.respectTransparency false

namespace SquareKit.Cubical.Presheaf.RecoverySeedExtension
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A) (Q : Family (total A))
abbrev seeds := reindex Q (pair (𝟙 Γ) a)
abbrev pulledSeeds := reindex (seeds A a Q) (projection A)
def swap : total (pulledSeeds A a Q) ⟶ total (reindex A (projection (seeds A a Q))) :=
  pair (pair (projection (pulledSeeds A a Q) ≫ projection A) (generic (pulledSeeds A a Q)))
    ((generic A).reindex (projection (pulledSeeds A a Q)))
variable (c : HomotopyContractible A) (FA : Filling A) (hFA : FA.Lawful) (FQ : Filling Q)
noncomputable def genericExtension : Term (reindex Q (liftSub A (projection (seeds A a Q)))) :=
  extendSection (c.reindex (projection (seeds A a Q))) (a.reindex (projection (seeds A a Q)))
    (reindex Q (liftSub A (projection (seeds A a Q)))) (generic (seeds A a Q))
    (FA.reindex (projection (seeds A a Q))) (hFA.reindex _) (FQ.reindex (liftSub A (projection (seeds A a Q))))
noncomputable def extensionMap : pulledSeeds A a Q ⟶ Q :=
  IntervalTransport.mapOfSection ((genericExtension A a Q c FA hFA FQ).reindex (swap A a Q))
variable (hFQ : FQ.Lawful) (q : Term (seeds A a Q))
include hFQ in
theorem extensionMap_apply :
    Term.map (extensionMap A a Q c FA hFA FQ) (q.reindex (projection A)) =
      extendSection c a Q q FA hFA FQ := by
  have h := RecoverySectionSubstitution.extendSection_reindex
    (c.reindex (projection (seeds A a Q))) (a.reindex (projection (seeds A a Q)))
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
end SquareKit.Cubical.Presheaf.RecoverySeedExtension

namespace SquareKit.Cubical.Presheaf.RecoverySeedEquivalence
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceMapPart RecoveryMapExtensionSubstitution
universe u
variable {Γ : Context.{u}} {D : Family Γ}
variable (c : HomotopyContractible D) (a : Term D)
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
end SquareKit.Cubical.Presheaf.RecoverySeedEquivalence

namespace SquareKit.Cubical.Presheaf.RecoveryTransportPath
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (R : Family (total A)) (p q : Term A)
  (F : Filling R) (hF : F.Lawful) (x : Term (fiber R p))
abbrev P := homogeneousPath A p q
def genericPath : Term (homogeneousPath (reindex A (projection (P p q)))
    (p.reindex (projection (P p q))) (q.reindex (projection (P p q)))) :=
  Term.map (homogeneousReindexIso A p q (projection (P p q))).hom (generic (P p q))
def transportMap : P p q ⟶ fiber R q :=
  IntervalTransport.mapOfSection
    (Term.map (along (reindex R (liftSub A (projection (P p q)))) (genericPath p q)
      (F.reindex (liftSub A (projection (P p q))))) (x.reindex (projection (P p q))))
theorem generic_at (h : Term (P p q)) :
    homogeneousReindex (genericPath p q) (pair (𝟙 Γ) h) = h := by
  apply Term.ext
  intro z
  rfl
include hF in
theorem transportMap_apply (h : Term (P p q)) :
    Term.map (transportMap R p q F x) h = Term.map (along R h F) x := by
  have hr := along_reindex (reindex R (liftSub A (projection (P p q)))) (genericPath p q)
    (F.reindex (liftSub A (projection (P p q)))) (hF.reindex _) (pair (𝟙 Γ) h)
  rw [generic_at] at hr
  exact congrArg (fun k => Term.map k x) hr
noncomputable def compare (h k : Term (P p q)) (H : Term (homogeneousPath (P p q) h k)) :
    Term (homogeneousPath (fiber R q) (Term.map (along R h F) x) (Term.map (along R k F) x)) := by
  let z := homogeneousPathMap (transportMap R p q F x) H
  exact pathLam (pathApp z)
    ((pathApp_zero z).trans (transportMap_apply R p q F hF x h))
    ((pathApp_one z).trans (transportMap_apply R p q F hF x k))
noncomputable def compareFillings (G : Filling R) (hG : G.Lawful) (h : Term (P p q)) :
    Term (homogeneousPath (fiber R q) (Term.map (along R h F) x) (Term.map (along R h G) x)) := by
  let z := RecoveryIntervalSections.compareSections (F.reindex (lineMap h)) (hF.reindex _)
    (alongSection R h F x) (alongSection R h G x)
    ((alongSection_zero R h F hF x).trans (alongSection_zero R h G hG x).symm)
  let w := RecoveryIdentityFillingChoice.convertPath (line_one R h) _ _
    (homogeneousReindex z (endpointSub Γ true))
  exact pathLam (pathApp w)
    ((pathApp_zero w).trans (alongSection_one R h F hF x))
    ((pathApp_one w).trans (alongSection_one R h G hG x))
open StructuredIdentity StructuredIdentity.UaComparison
noncomputable def fieldsCompare {S : Family (total A)} (a : Term A)
    (s t : Term (reindex S (pair (𝟙 Γ) a))) (b : Term (homogeneousPath A a a))
    (h k : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) b))
    (H : Term (homogeneousPath _ h k)) (FS : Filling S) (hFS : FS.Lawful)
    (z : Term (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t)) :
    Term (homogeneousPath _
      (Term.map (fieldsFromLoop a s t b h FS hFS).1 z)
      (Term.map (fieldsFromLoop a s t b k FS hFS).1 z)) :=
  compare (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) (homogeneousRefl a) b
    (StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS)
    (StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) FS hFS)
    (Term.map (fieldsReflIso a s t).inv z) h k H
noncomputable def fieldsChoices {S : Family (total A)} (a : Term A)
    (s t : Term (reindex S (pair (𝟙 Γ) a))) (b : Term (homogeneousPath A a a))
    (h k : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) b))
    (H : Term (homogeneousPath _ h k)) (FS GS : Filling S) (hFS : FS.Lawful) (hGS : GS.Lawful)
    (z : Term (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t)) :
    Term (homogeneousPath _
      (Term.map (fieldsFromLoop a s t b h FS hFS).1 z)
      (Term.map (fieldsFromLoop a s t b k GS hGS).1 z)) := by
  let F := StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let hF := StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let G := StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) GS hGS
  let hG := StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) GS hGS
  exact homogeneousConcat (F.reindex (pair (𝟙 Γ) b)) (hF.reindex _)
    (fieldsCompare a s t b h k H FS hFS z)
    (compareFillings _ (homogeneousRefl a) b F hF (Term.map (fieldsReflIso a s t).inv z) G hG k)
end SquareKit.Cubical.Presheaf.RecoveryTransportPath


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFiberProjection
open CategoryTheory
universe u
theorem projectedPathTo {Ω : Context.{u}} {C D X : Family Ω}
    (c : HomotopyContractible C) (i : C ≅ D) (m : D ⟶ X) (z : Term D) :
    pathApp (homogeneousPathMap m ((c.transport i).pathTo z)) =
      Term.map (Functor.whiskerLeft (projection (interval Ω)).mapElements (i.hom ≫ m))
        (pathApp (c.pathTo (Term.map i.inv z))) := by
  apply Term.ext
  intro x
  rfl
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (b : Term B)
def fieldIso := pathReindexIso
      (reindex (reindex (reindex B (projection B)) (projection (reindex A (projection B))))
        (projection (interval (total (reindex A (projection B))))))
      (Term.map (Functor.whiskerLeft (projection (reindex A (projection B))).mapElements
        (Functor.whiskerLeft (projection B).mapElements f)) (generic (reindex A (projection B))))
      ((generic B).reindex (projection (reindex A (projection B))))
      (liftSub (reindex A (projection B)) (pair (𝟙 Γ) b))
def fiberIso : reindex (homotopyFiber (Functor.whiskerLeft (projection B).mapElements f) (generic B)) (pair (𝟙 Γ) b) ≅
    homotopyFiber f b := sigmaSecondIso _ (fieldIso f b)
theorem fiberAt_eq (E : HomotopyEquivalence f) : NativePathSingleton.fiberAt E b =
    (E.fibers.reindex (pair (𝟙 Γ) b)).transport (fiberIso f b) := rfl
theorem inverse_intro (a : Term A) (p : Term (homogeneousPath B (Term.map f a) b)) :
    Term.map (fiberIso f b).inv (homotopyFiberIntro f b a p) = genericFiberIntro f (pair (𝟙 Γ) b) a p := by
  let δ := pair (𝟙 Γ) a
  let j := pathReindexIso (reindex (reindex B (projection A)) (projection (interval (total A))))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (b.reindex (projection A)) δ
  let k := genericFiberPathIso f (pair (𝟙 Γ) b) a
  have hi : Functor.isoWhiskerLeft δ.mapElements (fieldIso f b) ≪≫ j = k := by
    apply Iso.ext
    rfl
  have hinv := congrArg (fun e => e.inv) hi
  apply Term.ext
  intro x
  apply congrArg (Sigma.mk (a.val x))
  exact congrArg (fun η => η.app x (p.val x)) hinv
def first : homotopyFiber f b ⟶ A := PropositionExtension.first _
def genericFirst : homotopyFiber (Functor.whiskerLeft (projection B).mapElements f) (generic B) ⟶ reindex A (projection B) :=
  PropositionExtension.first _
theorem project_fiberAt (E : HomotopyEquivalence f) (a : Term A)
    (p : Term (homogeneousPath B (Term.map f a) b)) :
    pathApp (homogeneousPathMap (first f b) ((NativePathSingleton.fiberAt E b).pathTo (homotopyFiberIntro f b a p))) =
    pathApp (homogeneousPathMap (Functor.whiskerLeft (pair (𝟙 Γ) b).mapElements (genericFirst f))
      ((E.fibers.reindex (pair (𝟙 Γ) b)).pathTo (genericFiberIntro f (pair (𝟙 Γ) b) a p))) := by
  rw [fiberAt_eq, projectedPathTo, inverse_intro]
  rfl
theorem project_generic_reindex {Δ Θ : Context.{u}} (E : HomotopyEquivalence f)
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ total (reindex B σ))
    (a : Term (reindex A (τ ≫ liftSub B σ ≫ projection B)))
    (p : Term (homogeneousPath (reindex B (τ ≫ liftSub B σ ≫ projection B))
      (Term.map (Functor.whiskerLeft (τ ≫ liftSub B σ ≫ projection B).mapElements f) a)
      ((generic B).reindex (τ ≫ liftSub B σ)))) :
    pathApp (homogeneousPathMap (Functor.whiskerLeft τ.mapElements (genericFirst (Functor.whiskerLeft σ.mapElements f)))
      (((E.reindex σ).fibers.reindex τ).pathTo (genericFiberIntro (Functor.whiskerLeft σ.mapElements f) τ a p))) =
    pathApp (homogeneousPathMap (Functor.whiskerLeft (τ ≫ liftSub B σ).mapElements (genericFirst f))
      ((E.fibers.reindex (τ ≫ liftSub B σ)).pathTo (genericFiberIntro f (τ ≫ liftSub B σ) a p))) := by
  let i := Functor.isoWhiskerLeft τ.mapElements (genericFiberReindexIso f σ)
  let z := genericFiberIntro f (τ ≫ liftSub B σ) a p
  let z' := genericFiberIntro (Functor.whiskerLeft σ.mapElements f) τ a p
  have hz : Term.map i.inv z' = z :=
    (congrArg (Term.map i.inv) (genericFiberIntro_input_reindex f σ τ a p).symm).trans
      (Term.map_iso_roundtrip i z)
  change pathApp (homogeneousPathMap _
    ((((E.fibers.reindex (liftSub B σ)).transport (genericFiberReindexIso f σ)).reindex τ).pathTo z')) = _
  rw [HomotopyContractible.transport_reindex, projectedPathTo, hz, HomotopyContractible.reindex_comp]
  rfl
theorem intro_restrict {Δ : Context.{u}} (a : Term (reindex A (projection B)))
    (p : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f) a) (generic B))) (τ : Δ ⟶ total B) :
    genericFiberIntro f τ (a.reindex τ) (homogeneousReindex p τ) =
    (genericFiberIntro f (𝟙 (total B)) a p).reindex τ := by
  have hi : pathReindex (reindex (reindex B (projection B)) (projection (interval (total B))))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f) a) (generic B) τ ≫
      (genericFiberPathIso f τ (a.reindex τ)).inv =
      Functor.whiskerLeft τ.mapElements (genericFiberPathIso f (𝟙 (total B)) a).inv :=
    (Iso.comp_inv_eq (genericFiberPathIso f τ (a.reindex τ))).mpr
      ((Iso.eq_inv_comp (Functor.isoWhiskerLeft τ.mapElements (genericFiberPathIso f (𝟙 (total B)) a))).mpr rfl)
  apply Term.ext
  intro x
  apply congrArg (Sigma.mk ((a.reindex τ).val x))
  exact congrArg (fun η => η.app x ((p.reindex τ).val x)) hi
end SquareKit.Cubical.Presheaf.RecoveryFiberProjection

namespace SquareKit.Cubical.Presheaf.RecoveryChosenInverse
open CategoryTheory
universe u
theorem concat_congr {Ω : Context.{u}} {X : Family Ω} (F : Filling X) (hF : F.Lawful)
    {a b b' c : Term X} {p : Term (homogeneousPath X a b)} {q : Term (homogeneousPath X b c)}
    {p' : Term (homogeneousPath X a b')} {q' : Term (homogeneousPath X b' c)}
    (hb : b = b') (hp : HEq p p') (hq : HEq q q') : homogeneousConcat F hF p q = homogeneousConcat F hF p' q' := by
  subst b'
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl
variable {Γ Δ : Context.{u}} {A B : Family Γ} {f : A ⟶ B}
  (E : HomotopyEquivalence f) (F : Filling A) (hF : F.Lawful) (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
  (σ : Δ ⟶ Γ)
attribute [local irreducible] homogeneousConcat HomotopyEquivalence.chosenLeftInverse HomotopyEquivalence.selectedComparison HomotopyEquivalence.selectedLeft
noncomputable def old := E.chosenLeftInverse F hF g h
noncomputable def assembled := homogeneousConcat (F.reindex (projection A)) (hF.reindex _)
  (homogeneousReindex (E.selectedComparison g h)
    (pair (projection A) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))))
  E.selectedLeft
attribute [local irreducible] old assembled
theorem decomposition : old E F hF g h = assembled E F hF g h := by
  unfold old assembled HomotopyEquivalence.chosenLeftInverse
  change homogeneousConcat (F.reindex (projection A)) (hF.reindex _) _ _ = _
  apply concat_congr
  · apply Term.ext
    intro x
    rfl
  · unfold HomotopyEquivalence.selectedComparison
    apply heq_of_pathApp_eq
    let π := projection A
    let a₀ := generic A
    let f' := Functor.whiskerLeft π.mapElements f
    let g' := Functor.whiskerLeft π.mapElements g
    let b₀ := Term.map f' a₀
    let τ := pair π b₀
    let q := homogeneousReindex h τ
    have h₀ := RecoveryFiberProjection.project_fiberAt f' b₀ (E.reindex π) (Term.map g' b₀) q
    have h₁ := RecoveryFiberProjection.project_generic_reindex f E π (pair (𝟙 _) b₀) (Term.map g' b₀) q
    let z := genericFiberIntro f (𝟙 (total B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B)) h
    have ht := RecoverySubstitution.pathTo_reindex E.fibers z τ
    have hz' : genericFiberIntro f τ (Term.map g' b₀) q = z.reindex τ := by
      exact RecoveryFiberProjection.intro_restrict f
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B)) h τ
    have hh := h₀.trans h₁
    change _ = pathApp (homogeneousPathMap (Functor.whiskerLeft τ.mapElements (RecoveryFiberProjection.genericFirst f))
      ((E.fibers.reindex τ).pathTo (genericFiberIntro f τ (Term.map g' b₀) q))) at hh
    rw [hz'] at hh
    rw [← ht] at hh
    exact congrArg (fun t => t.reindex (reverseInterval (total A))) hh
  · unfold HomotopyEquivalence.selectedLeft
    apply heq_of_pathApp_eq
    let π := projection A
    let f' := Functor.whiskerLeft π.mapElements f
    let a₀ := generic A
    let b₀ := Term.map f' a₀
    exact (RecoveryFiberProjection.project_fiberAt f' b₀ (E.reindex π) a₀ (homogeneousRefl b₀)).trans
      (RecoveryFiberProjection.project_generic_reindex f E π (pair (𝟙 _) b₀) a₀ (homogeneousRefl b₀))
theorem chosen_reindex :
    homogeneousReindex (old E F hF g h) (liftSub A σ) =
    old (E.reindex σ) (F.reindex σ) (hF.reindex σ)
      (Functor.whiskerLeft σ.mapElements g) (homogeneousReindex h (liftSub B σ)) := by
  rw [decomposition, decomposition]
  unfold assembled
  rw [homogeneousConcat_reindex]
  apply concat_congr
  · apply Term.ext
    intro x
    rfl
  · let τ := pair (projection (reindex A σ))
      (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements
        (Functor.whiskerLeft σ.mapElements f)) (generic (reindex A σ)))
    have hs := congrArg (fun z => homogeneousReindex z τ) (eq_of_heq (E.selectedComparison_reindex g h σ))
    exact heq_of_eq hs.symm
  · exact (E.selectedLeft_reindex σ).symm
end SquareKit.Cubical.Presheaf.RecoveryChosenInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedChoices
open CategoryTheory
universe u
theorem pathMap_eq {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) {x y : Term A}
    (p : Term (homogeneousPath A x y)) :
    Term.map (HomotopyLevels.pathMap f x y) p = homogeneousPathMap f p := by
  apply pathApp_injective
  exact (pathApp_lam _ _ _).symm
variable {Γ : Context.{u}} {A : Family Γ} {B : Family (total A)}
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (c d : HomotopyContractible (sigma A B)) (x y : Term (sigma A B))
noncomputable def fiberJoin (c : HomotopyContractible (sigma A B)) :=
  homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (homogeneousReverse (c.pathTo x)) (c.pathTo y)
noncomputable def projectedJoin (c : HomotopyContractible (sigma A B)) :=
  homogeneousConcat F hF
    (homogeneousReverse (homogeneousPathMap (PropositionExtension.first B) (c.pathTo x)))
    (homogeneousPathMap (PropositionExtension.first B) (c.pathTo y))
theorem fiberJoin_project :
    homogeneousPathMap (PropositionExtension.first B) (fiberJoin F hF G hG x y c) =
      projectedJoin F hF x y c :=
  StructureIdentity.Coherence.SigmaConcat.concat_first F hF G hG
    (homogeneousReverse (c.pathTo x)) (c.pathTo y)
noncomputable def projectedJoin_choices :
    Term (homogeneousPath _ (projectedJoin F hF x y c) (projectedJoin F hF x y d)) := by
  let K := sigmaFilling F hF G
  let hK := sigmaFilling_lawful F hF G hG
  let P := pathFilling (K.reindex (projection (interval Γ))) (hK.reindex _) x y
  let hP := pathFilling_lawful (K.reindex (projection (interval Γ))) (hK.reindex _) x y
  let H := HomotopyLevels.pathOfContractible (HomotopyLevels.pathContractible c K hK x y)
    P hP (fiberJoin F hF G hG x y c) (fiberJoin F hF G hG x y d)
  let M := HomotopyLevels.pathMap (PropositionExtension.first B) x y
  let Q := homogeneousPathMap M H
  exact pathLam (pathApp Q)
    ((pathApp_zero Q).trans ((pathMap_eq _ _).trans (fiberJoin_project F hF G hG c x y)))
    ((pathApp_one Q).trans ((pathMap_eq _ _).trans (fiberJoin_project F hF G hG d x y)))
end SquareKit.Cubical.Presheaf.SeedChoices
namespace SquareKit.Cubical.Presheaf.SeedChoices
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B}
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful) (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
attribute [local irreducible] homogeneousConcat NativePathSingleton.fiberAt
noncomputable def chosenLeftInverse_choices (E D : HomotopyEquivalence f) :
    Term (homogeneousPath _ (E.chosenLeftInverse F hF g h) (D.chosenLeftInverse F hF g h)) := by
  let σ := projection A
  let a := generic A
  let f' := Functor.whiskerLeft σ.mapElements f
  let g' := Functor.whiskerLeft σ.mapElements g
  let b := Term.map f' a
  let τ := pair σ b
  let q := homogeneousReindex h τ
  let z₀ := homotopyFiberIntro f' b (Term.map g' b) q
  let z₁ := homotopyFiberIntro f' b a (homogeneousRefl b)
  let K := pathFilling ((G.reindex σ).reindex (projection (interval (total (reindex A σ))) ≫ projection (reindex A σ)))
    ((hG.reindex σ).reindex _) (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements f')
      (generic (reindex A σ))) (b.reindex (projection (reindex A σ)))
  let hK := pathFilling_lawful ((G.reindex σ).reindex (projection (interval (total (reindex A σ))) ≫ projection (reindex A σ)))
    ((hG.reindex σ).reindex _) (Term.map (Functor.whiskerLeft (projection (reindex A σ)).mapElements f')
      (generic (reindex A σ))) (b.reindex (projection (reindex A σ)))
  exact projectedJoin_choices (F.reindex σ) (hF.reindex σ) K hK
    (NativePathSingleton.fiberAt (E.reindex σ) b) (NativePathSingleton.fiberAt (D.reindex σ) b) z₀ z₁
end SquareKit.Cubical.Presheaf.SeedChoices

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInput
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (g : B ⟶ A)
def rightPaths := homogeneousPath (reindex B (projection B))
  (Term.map (Functor.whiskerLeft (projection B).mapElements f)
    (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)
def leftPaths := homogeneousPath (reindex A (projection A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements g)
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))) (generic A)
def rights := pi B (rightPaths f g)
def lefts := pi A (leftPaths f g)
def rightIso {Δ : Context.{u}} (σ : Δ ⟶ Γ) : reindex (rights f g) σ ≅
    rights (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g) :=
  piReindexIso B (rightPaths f g) σ ≪≫ piSecondIso (reindex B σ)
    (homogeneousReindexIso (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B) (liftSub B σ))
def leftIso {Δ : Context.{u}} (σ : Δ ⟶ Γ) : reindex (lefts f g) σ ≅
    lefts (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g) :=
  rightIso g f σ
def genericRight := app (Term.map (rightIso f g (projection (rights f g))).hom (generic (rights f g)))
variable (E : HomotopyEquivalence f) (F : Filling A) (hF : F.Lawful)
noncomputable def genericLeft : Term (reindex (lefts f g) (projection (rights f g))) :=
  Term.map (leftIso f g (projection (rights f g))).inv
    (lam ((E.reindex (projection (rights f g))).chosenLeftInverse
      (F.reindex (projection (rights f g))) (hF.reindex _)
      (Functor.whiskerLeft (projection (rights f g)).mapElements g) (genericRight f g)))
noncomputable def chosenMap : rights f g ⟶ lefts f g := IntervalTransport.mapOfSection (genericLeft f g E F hF)
theorem rightIso_comp {Δ Θ : Context.{u}} (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    Functor.whiskerLeft τ.mapElements (rightIso f g σ).hom ≫
      (rightIso (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g) τ).hom =
      (rightIso f g (τ ≫ σ)).hom := rfl
theorem genericRight_at (h : Term (rightPaths f g)) :
    homogeneousReindex (genericRight f g)
      (liftSub (reindex B (projection (rights f g))) (pair (𝟙 Γ) (lam h))) = h := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y k r
  rfl
noncomputable def rebuiltE (h : Term (rightPaths f g)) : HomotopyEquivalence f :=
  (E.reindex (projection (rights f g))).reindex (pair (𝟙 Γ) (lam h))
attribute [local irreducible] HomotopyEquivalence.chosenLeftInverse
theorem chosenMap_at (h : Term (rightPaths f g)) :
    Term.map (chosenMap f g E F hF) (lam h) =
      lam ((rebuiltE f g E h).chosenLeftInverse F hF g h) := by
  let π := projection (rights f g)
  let σ := pair (A := rights f g) (𝟙 Γ) (lam h)
  let f' := Functor.whiskerLeft π.mapElements f
  let g' := Functor.whiskerLeft π.mapElements g
  let I := Functor.isoWhiskerLeft σ.mapElements (leftIso f g π)
  let J := leftIso f' g' σ
  have hc : I.hom ≫ J.hom = 𝟙 _ := rfl
  have hi : I.inv = J.hom := by
    calc
      I.inv = I.inv ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = I.inv ≫ (I.hom ≫ J.hom) := by rw [hc]
      _ = J.hom := by rw [← Category.assoc, I.inv_hom_id, Category.id_comp]
  let L := (E.reindex π).chosenLeftInverse (F.reindex π) (hF.reindex π) g' (genericRight f g)
  have hβ : Term.map (chosenMap f g E F hF) (lam h) =
      lam (homogeneousReindex L (liftSub (reindex A π) σ)) := by
    change Term.map I.inv ((lam L).reindex σ) = _
    rw [hi]
    rfl
  have hL := RecoveryChosenInverse.chosen_reindex (E.reindex π) (F.reindex π) (hF.reindex π)
    g' (genericRight f g) σ
  change homogeneousReindex L (liftSub (reindex A π) σ) =
    (rebuiltE f g E h).chosenLeftInverse F hF g
      (homogeneousReindex (genericRight f g) (liftSub (reindex B π) σ)) at hL
  rw [genericRight_at] at hL
  exact hβ.trans (congrArg lam hL)
end SquareKit.Cubical.Presheaf.RecoveryRightInput

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryRightInput
open CategoryTheory EquivalenceFamilies
universe u
noncomputable def lamPath {Γ : Context.{u}} {A : Family Γ} {B : Family (total A)}
    {s t : Term B} (p : Term (homogeneousPath B s t)) :
    Term (homogeneousPath (pi A B) (lam s) (lam t)) :=
  Term.map (FunctionPaths.decomposition (lam s) (lam t)).inv (lam p)
noncomputable def appPath {Γ : Context.{u}} {A : Family Γ} {B : Family (total A)}
    {s t : Term (pi A B)} (p : Term (homogeneousPath (pi A B) s t)) :
    Term (homogeneousPath B (app s) (app t)) :=
  app (Term.map (FunctionPaths.decomposition s t).hom p)
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (g : B ⟶ A)
  (E : HomotopyEquivalence f) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
attribute [local irreducible] HomotopyEquivalence.chosenLeftInverse
noncomputable def betaPath (h : Term (rightPaths f g)) :
    Term (homogeneousPath (lefts f g) (Term.map (chosenMap f g E F hF) (lam h))
      (lam (E.chosenLeftInverse F hF g h))) := by
  let p := lamPath (SeedChoices.chosenLeftInverse_choices F hF G hG g h (rebuiltE f g E h) E)
  exact pathLam (pathApp p)
    ((pathApp_zero p).trans (chosenMap_at f g E F hF h).symm) (pathApp_one p)
noncomputable def leftPathsFilling : Filling (leftPaths f g) :=
  pathFilling ((F.reindex (projection A)).reindex (projection (interval (total A))))
    ((hF.reindex (projection A)).reindex _)
    (Term.map (Functor.whiskerLeft (projection A).mapElements g)
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))) (generic A)
theorem leftPathsFilling_lawful : (leftPathsFilling f g F hF).Lawful :=
  pathFilling_lawful ((F.reindex (projection A)).reindex (projection (interval (total A))))
    ((hF.reindex (projection A)).reindex _)
    (Term.map (Functor.whiskerLeft (projection A).mapElements g)
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))) (generic A)
noncomputable def inputPath (h k : Term (rightPaths f g)) (H : Term (homogeneousPath (rightPaths f g) h k)) :
    Term (homogeneousPath (leftPaths f g) (E.chosenLeftInverse F hF g h) (E.chosenLeftInverse F hF g k)) := by
  let K := piFilling F hF (leftPathsFilling f g F hF)
  let hK := piFilling_lawful F hF _ (leftPathsFilling_lawful f g F hF)
  let q := homogeneousPathMap (chosenMap f g E F hF) (lamPath H)
  exact appPath (homogeneousConcat K hK
    (homogeneousReverse (betaPath f g E F hF G hG h))
    (homogeneousConcat K hK q (betaPath f g E F hF G hG k)))
end SquareKit.Cubical.Presheaf.RecoveryRightInput
