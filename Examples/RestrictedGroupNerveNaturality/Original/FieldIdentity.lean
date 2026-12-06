import Examples.RestrictedGroupNerveNaturality.Original.FieldTransport
import Examples.RestrictedGroupNerveNaturality.Original.HigherPaths
import Examples.RestrictedGroupNerveNaturality.Original.SourceInputCharts
import Examples.RestrictedGroupNerveNaturality.Original.TransportBaseMap

section IdentityFieldData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def base := sigmaFst (identitySource .carrier a s)
noncomputable def left := sigmaSnd (identitySource .carrier a s)
noncomputable def right := sigmaSnd (identityTarget .carrier a)
noncomputable def selectedPath := homogeneousReindex (uaPath .carrier a s) (identityFieldBase .carrier a)
noncomputable def loop :
    Term (homogeneousPath (homogeneousPath _ (base a s) (base a s))
      (homogeneousRefl (base a s)) (selectedPath a s)) := identityFieldLoop .carrier a s
noncomputable def filling :=
  (StructureIdentity.Native.filling .carrier
    (NativeDecode.filling (movingTarget (Γ := total (targetData .carrier a))))
    (NativeDecode.filling_lawful (movingTarget (Γ := total (targetData .carrier a))))).1.reindex
    (liftSub (SmallUniverse.family _) (identityFieldBase .carrier a))
theorem filling_lawful : (filling a).Lawful :=
  (StructureIdentity.Native.filling .carrier
    (NativeDecode.filling (movingTarget (Γ := total (targetData .carrier a))))
    (NativeDecode.filling_lawful (movingTarget (Γ := total (targetData .carrier a))))).2.reindex _
noncomputable def fromLoop := fieldsFromLoop (base a s) (left a s) (right a)
  (selectedPath a s) (loop a s) (filling a) (filling_lawful a)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end IdentityFieldData

section IdentityFieldLoopWrapper
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def fieldProjection := projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end IdentityFieldLoopWrapper

section LoopRefactorProposal
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Ξ : Context.{u+1}} {C : Family Ξ} {x y y' : Term C}
noncomputable def endpointCast (h : y = y') (q : Term (homogeneousPath C x y')) :
    Term (homogeneousPath C x y) := by
  rw [h]
  exact q
theorem endpointCast_body (h : y = y') (q : Term (homogeneousPath C x y')) : pathApp (endpointCast h q) = pathApp q := by
  cases h
  rfl
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def proposedLoop :
    Term (homogeneousPath (homogeneousPath _ (RecoveryIdentityFields.base a s) (RecoveryIdentityFields.base a s))
      (homogeneousRefl (RecoveryIdentityFields.base a s)) (RecoveryIdentityFields.selectedPath a s)) :=
  endpointCast (C := paths (fieldProjection a ≫ a) (fieldProjection a ≫ a))
    (x := homogeneousRefl (term (fieldProjection a ≫ a)))
    (uaPath_at .carrier a s) (identityLoopReindex a (fieldProjection a))
theorem proposedLoop_body :
    pathApp (B := reindex (paths (fieldProjection a ≫ a) (fieldProjection a ≫ a))
      (projection (interval (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))))))
      (a₀ := homogeneousRefl (term (fieldProjection a ≫ a)))
      (a₁ := reindexPath (uaPath .carrier a s) (identityFieldBase .carrier a))
      (proposedLoop a s) = pathApp (identityLoopReindex a (fieldProjection a)) :=
  endpointCast_body (C := paths (fieldProjection a ≫ a) (fieldProjection a ≫ a))
    (x := homogeneousRefl (term (fieldProjection a ≫ a)))
    (uaPath_at .carrier a s) (identityLoopReindex a (fieldProjection a))
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end LoopRefactorProposal

section IdentityFieldMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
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
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end IdentityFieldMap

section ActualLoopIdentification
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem actualLoop_eq_proposed : identityFieldLoop .carrier a s = proposedLoop a s := by
  apply pathApp_injective
  exact (identityFieldLoop_body .carrier a s).trans (proposedLoop_body a s).symm
theorem loop_eq_proposed : RecoveryIdentityFields.loop a s = proposedLoop a s :=
  actualLoop_eq_proposed a s
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end ActualLoopIdentification

section IdentityFieldPath
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaIdentity uaPath identityUa
theorem selectedPath_reindex :
    homogeneousReindex (RecoveryIdentityFields.selectedPath a s) (liftSub (liftedDecode a) σ) =
      RecoveryIdentityFields.selectedPath (σ ≫ a) (s.reindex σ) := by
  have h0 := congrArg (fun p => reindexPath p (liftSub (liftedDecode a) σ)) (uaPath_at .carrier a s)
  have h1 := congrArg (fun p => reindexPath p (projection (liftedDecode (σ ≫ a)))) (SeedProbe.identityUa_reindex a σ)
  have h2 := uaPath_at .carrier (σ ≫ a) (s.reindex σ)
  exact h0.trans (h1.trans h2.symm)
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end IdentityFieldPath

section LoopBodyMaps
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} {x y x' y' : Term A}
theorem mapped_body_eq (f : A ⟶ B)
    (p : Term (homogeneousPath A x y)) (q : Term (homogeneousPath A x' y'))
    (h : pathApp p = pathApp q) :
    pathApp (homogeneousPathMap f p) = pathApp (homogeneousPathMap f q) :=
  congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) h
theorem reindexed_body_eq
    (p : Term (homogeneousPath A x y)) (q : Term (homogeneousPath A x' y'))
    (h : pathApp p = pathApp q) (σ : Δ ⟶ Γ) :
    pathApp (homogeneousReindex p σ) = pathApp (homogeneousReindex q σ) :=
  congrArg (fun t => t.reindex (liftSub (interval Γ) σ)) h
variable {a b : Γ ⟶ smallFamilyCodes.{u}} {p q p' q' : Term (paths a b)}
theorem comparison_body_eq
    (h : Term (homogeneousPath (paths a b) p q)) (k : Term (homogeneousPath (paths a b) p' q'))
    (H : pathApp h = pathApp k) (σ : Δ ⟶ Γ) :
    pathApp (reindexComparison h σ) = pathApp (reindexComparison k σ) :=
  mapped_body_eq (nativePathReindex a b σ) _ _ (reindexed_body_eq h k H σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end LoopBodyMaps

section LoopRefactorCoherence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mappedFieldLoop := RecoveryFieldsFamily.mappedHigher
  (sigmaIntro (base a s) (left a s)) (sigmaIntro (base a s) (right a))
  (liftSub (liftedDecode a) σ) (proposedLoop a s)
noncomputable def rebuiltFieldLoop := endpointCast (selectedPath_reindex a s σ) (proposedLoop (σ ≫ a) (s.reindex σ))
attribute [local irreducible] uaIdentity proposedLoop identityLoopReindex
theorem mappedFieldLoop_body : pathApp (mappedFieldLoop a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) := by
  have h0 := comparison_body_eq (proposedLoop a s) (identityLoopReindex a (fieldProjection a))
    (proposedLoop_body a s) (liftSub (liftedDecode a) σ)
  have h1 := congrArg pathApp (SeedProbe.identityLoop_comp a (fieldProjection a) (liftSub (liftedDecode a) σ))
  have h2 := relabel_body (identityLoopReindex a (fieldProjection (σ ≫ a) ≫ σ)) rfl
    (congrArg (fun p => reindexPath p (fieldProjection (σ ≫ a))) (SeedProbe.identityUa_reindex a σ))
  exact h0.trans (h1.trans h2.symm)
theorem rebuiltFieldLoop_body : pathApp (rebuiltFieldLoop a s σ) =
    pathApp (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a))) :=
  (endpointCast_body (selectedPath_reindex a s σ) (proposedLoop (σ ≫ a) (s.reindex σ))).trans
    (proposedLoop_body (σ ≫ a) (s.reindex σ))
noncomputable def fieldLoopCoherence := RecoveryHigherBodies.comparison
  (mappedFieldLoop a s σ) (rebuiltFieldLoop a s σ)
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherence a σ (fieldProjection (σ ≫ a))) (mappedFieldLoop_body a s σ) (rebuiltFieldLoop_body a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end LoopRefactorCoherence

section FieldsEndpointWhiskerBody
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
attribute [local irreducible] comparison fieldsReindexIso fieldsAtIso fieldsAlongReindexIso
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
noncomputable def endpointChart :=
  Functor.isoWhiskerLeft τ.mapElements (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) ≪≫
    pathReindexIso (reindex (reindex S (liftSub A σ))
      (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
      (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
      (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ
theorem comparisonAt_reindex_body
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    HEq (pathApp (Term.map (endpointChart z₀ z₁ p σ τ).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (comparisonAt z₀ z₁ p σ)) t)))
      (pathApp (Term.map (endpointChart z₀ z₁ p σ τ).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t))) := by
  have hL := fieldsAt_reindex_body (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ
    (Term.map (Functor.whiskerLeft τ.mapElements (comparisonAt z₀ z₁ p σ)) t)
  have hc := comparison_body z₀ z₁ σ (τ ≫ point z₀ z₁ p σ) t
  have ho := fieldsAt_reindex_body z₀ z₁ p (τ ≫ σ) t
  let v := Term.map (Functor.whiskerLeft (τ ≫ σ).mapElements (fieldsAtIso z₀ z₁ p).hom) t
  have hA := fieldsAlong_reindex_body z₀ z₁ p σ τ v
  have e := congrArg (fun f : reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ ⟶
      FieldsAlong.family (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) =>
      Term.map (Functor.whiskerLeft τ.mapElements f) t) (fieldsReindex_square z₀ z₁ p σ)
  have hr := congrArg (fun w => pathApp (Term.map (pathReindexIso
    (reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
    (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ).hom w)) e
  exact hL.trans (hc.trans (ho.symm.trans (hA.symm.trans (heq_of_eq hr.symm))))
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsEndpointWhiskerBody

section FieldsEndpointMorphism
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
attribute [local irreducible] comparison comparisonAt fieldsReindexIso fieldsAtIso fieldsAlongReindexIso
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
theorem comparisonAt_reindex_apply (τ : Θ ⟶ Δ)
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    Term.map (Functor.whiskerLeft τ.mapElements (comparisonAt z₀ z₁ p σ)) t =
      Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t := by
  exact Term.map_injective_of_iso (endpointChart z₀ z₁ p σ τ)
    (pathApp_injective (eq_of_heq (comparisonAt_reindex_body z₀ z₁ p σ τ t)))
theorem comparisonAt_eq : comparisonAt z₀ z₁ p σ = (fieldsReindexIso z₀ z₁ p σ).hom := by
  let X := reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ
  have h := comparisonAt_reindex_apply z₀ z₁ p σ (projection X) (generic X)
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro q
  exact congrArg (fun t => t.val (extendObj X x q)) h
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsEndpointMorphism

section FieldLineHomotopy
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldLine
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def oldMap := IntervalTransport.map FR ≫ Functor.whiskerLeft (endpointSub Γ true).mapElements f
noncomputable def newMap := Functor.whiskerLeft (endpointSub Γ false).mapElements f ≫ IntervalTransport.map FQ
noncomputable def mapHomotopy :
    Term (homogeneousPath (reindex (reindex Q (endpointSub Γ true)) (projection (reindex R (endpointSub Γ false))))
      (Term.map (Functor.whiskerLeft (projection (reindex R (endpointSub Γ false))).mapElements (oldMap f FR))
        (generic (reindex R (endpointSub Γ false))))
      (Term.map (Functor.whiskerLeft (projection (reindex R (endpointSub Γ false))).mapElements (newMap f FQ))
        (generic (reindex R (endpointSub Γ false))))) := by
  let σ := projection (reindex R (endpointSub Γ false))
  let τ := liftSub (interval Γ) σ
  let H := mapComparison (Functor.whiskerLeft τ.mapElements f)
    (FR.reindex τ) (hFR.reindex τ) (FQ.reindex τ) (hFQ.reindex τ)
    (generic (reindex R (endpointSub Γ false)))
  have e₀ := congrArg (fun m => Term.map
    (Functor.whiskerLeft σ.mapElements (Functor.whiskerLeft (endpointSub Γ true).mapElements f))
    (Term.map m (generic (reindex R (endpointSub Γ false))))) (IntervalTransport.map_reindex FR hFR σ)
  have e₁ := congrArg (fun m => Term.map m
    (Term.map (Functor.whiskerLeft σ.mapElements (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (generic (reindex R (endpointSub Γ false))))) (IntervalTransport.map_reindex FQ hFQ σ)
  exact RecoveryFieldsFamily.relabelNative H e₀ e₁
end SquareKit.Cubical.Presheaf.RecoveryFieldLine

end FieldLineHomotopy

section FieldLineMapsPath
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryFieldLine
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def mapsPath : Term (homogeneousPath _ (encodeMap (oldMap f FR)) (encodeMap (newMap f FQ))) :=
  pathLam (EquivalencePaths.mapLine (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
    (EquivalencePaths.mapLine_zero (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
    (EquivalencePaths.mapLine_one (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
end SquareKit.Cubical.Presheaf.RecoveryFieldLine

end FieldLineMapsPath

section FieldAlongMapsPath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldLine
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
noncomputable def mapToMapsPath {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
    (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
    (X₀ X₁ Y₀ Y₁ : Family Γ)
    (hR₀ : reindex R (endpointSub Γ false) = X₀) (hR₁ : reindex R (endpointSub Γ true) = X₁)
    (hQ₀ : reindex Q (endpointSub Γ false) = Y₀) (hQ₁ : reindex Q (endpointSub Γ true) = Y₁) :
    Term (homogeneousPath (maps X₀ Y₁)
      (encodeMap (IntervalTransport.mapTo FR X₀ X₁ hR₀ hR₁ ≫ endpointMap f true X₁ Y₁ hR₁ hQ₁))
      (encodeMap (endpointMap f false X₀ Y₀ hR₀ hQ₀ ≫ IntervalTransport.mapTo FQ Y₀ Y₁ hQ₀ hQ₁))) := by
  cases hR₀
  cases hR₁
  cases hQ₀
  cases hQ₁
  exact mapsPath f FR hFR FQ hFQ
variable {Γ : Context.{u}} {A : Family Γ} {R Q : Family (total A)}
  (f : R ⟶ Q) {a b : Term A} (p : Term (homogeneousPath A a b))
noncomputable def alongMapsPath
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    Term (homogeneousPath (maps (fiber R a) (fiber Q b))
      (encodeMap (along R p FR ≫ Functor.whiskerLeft (pair (𝟙 Γ) b).mapElements f))
      (encodeMap (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements f ≫ along Q p FQ))) := by
  let H := mapToMapsPath (Functor.whiskerLeft (lineMap p).mapElements f)
    (FR.reindex (lineMap p)) (hFR.reindex _) (FQ.reindex (lineMap p)) (hFQ.reindex _)
    (fiber R a) (fiber R b) (fiber Q a) (fiber Q b)
    (line_zero R p) (line_one R p) (line_zero Q p) (line_one Q p)
  exact RecoveryFieldsFamily.relabelNative H
    (congrArg (fun k => encodeMap (along R p FR ≫ k)) (endpointMap_one f p))
    (congrArg (fun k => encodeMap (k ≫ along Q p FQ)) (endpointMap_zero f p))
end SquareKit.Cubical.Presheaf.RecoveryFieldLine

end FieldAlongMapsPath

section FieldsTransportMapsPath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition RecoveryFieldsPresentation
universe u
attribute [local irreducible] comparison fieldsReindexIso
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (σ : Δ ⟶ Γ)
  {p q : Term (SigmaPaths.base z₀ z₁)} (h : Term (homogeneousPath (SigmaPaths.base z₀ z₁) p q))
noncomputable def transportMapsPath
    (F : Filling (StructuredPaths.fields z₀ z₁)) (hF : F.Lawful)
    (G : Filling (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁))) (hG : G.Lawful) :
    Term (homogeneousPath _
      (encodeMap (Functor.whiskerLeft σ.mapElements (along (StructuredPaths.fields z₀ z₁) h F) ≫
        (fieldsReindexIso z₀ z₁ q σ).hom))
      (encodeMap ((fieldsReindexIso z₀ z₁ p σ).hom ≫
        along (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (mappedHigher z₀ z₁ σ h) G))) := by
  let H := RecoveryFieldLine.alongMapsPath (comparison z₀ z₁ σ).hom (homogeneousReindex h σ)
    (F.reindex (oldSub z₀ z₁ σ)) (hF.reindex _)
    (G.reindex (newSub z₀ z₁ σ)) (hG.reindex _)
  have eold := along_reindex (StructuredPaths.fields z₀ z₁) h F hF σ
  have enew := RecoveryAlongBaseMap.along_base (baseIso z₀ z₁ σ).hom
    (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (homogeneousReindex h σ) G
  have e₀ := congrArg₂ (fun f g => f ≫ g) eold.symm (comparisonAt_eq z₀ z₁ q σ)
  have e₁ := congrArg₂ (fun f g => f ≫ g) (comparisonAt_eq z₀ z₁ p σ) enew
  exact relabelNative H (congrArg encodeMap e₀) (congrArg encodeMap e₁)
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsTransportMapsPath

section PathIsoElement
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {F G : Family (total (interval Γ))}
    {a : Term (reindex F (endpointSub Γ false))} {b : Term (reindex F (endpointSub Γ true))}
    {a' : Term (reindex G (endpointSub Γ false))} {b' : Term (reindex G (endpointSub Γ true))}
    (h : F = G) (ha : ∀ x, HEq (a.val x) (a'.val x)) (hb : ∀ x, HEq (b.val x) (b'.val x))
theorem pathIso_element {x y : Γ.Elements} (q : (path F a b).obj x) (f : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (((pathIsoOfEq h ha hb).hom.app x q).val.val f r) (q.val.val f r) := by
  cases h
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  cases h₀
  cases h₁
  rfl
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end PathIsoElement

section FieldsAlongElement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
 theorem fieldsAlong_element {x y : Δ.Elements}
    (t : (reindex (FieldsAlong.family z₀ z₁ p) σ).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((fieldsAlongReindexIso z₀ z₁ p σ).hom.app x t).val.val f r)
      (((pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
        (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom.app x t).val.val f r) := by
  let i := pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
    (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ
  have he : FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁)
      (homogeneousReindex p σ) ≫ liftSub A σ =
      liftSub (interval Γ) σ ≫ FieldsAlong.evaluation z₀ z₁ p := by
    ext I z
    rfl
  let j := pathIsoOfEq
    (a := (FieldsAlong.zero z₀ z₁ p).reindex σ) (b := (FieldsAlong.one z₀ z₁ p).reindex σ)
    (a' := FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (b' := FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm)
  have hj : fieldsAlongReindexIso z₀ z₁ p σ = i ≪≫ j := rfl
  rw [hj]
  unfold j
  exact pathIso_element (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm) (i.hom.app x t) f r
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsAlongElement

section FieldsReflMorphism
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a))) (σ : Δ ⟶ Γ)
theorem fieldsAlong_refl_hom :
    (fieldsAlongReindexIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).hom =
      (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro q
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  exact eq_of_heq (fieldsAlong_element (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ q f r)
attribute [local irreducible] fieldsReindexIso fieldsReflIso fieldsAtIso fieldsAlongReindexIso
theorem fieldsRefl_square :
    (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).hom ≫
      (fieldsReflIso (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)).hom =
    Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).hom ≫
      (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom := by
  unfold fieldsReflIso
  exact (fieldsReindex_square (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).trans
    (congrArg (fun f => Functor.whiskerLeft σ.mapElements (fieldsAtIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a)).hom ≫ f)
      (fieldsAlong_refl_hom a s t σ))
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsReflMorphism

section FieldsReflInverseMorphism
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
theorem square_inv {Γ : Context.{u}} {A B C D : Family Γ} (i : A ≅ B) (j : C ≅ D)
    (f : A ⟶ C) (g : B ⟶ D) (h : f ≫ j.hom = i.hom ≫ g) : i.inv ≫ f = g ≫ j.inv := by
  have k := congrArg (fun m => i.inv ≫ m ≫ j.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using k
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a))) (σ : Δ ⟶ Γ)
theorem fieldsRefl_inverse_square :
    Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv ≫
      (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).hom =
    (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
      (fieldsReflIso (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)).inv :=
  square_inv (Functor.isoWhiskerLeft σ.mapElements (fieldsReflIso a s t))
    (fieldsReflIso (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ))
    _ _ (fieldsRefl_square a s t σ)
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsReflInverseMorphism

section MapsPathConjugate
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryMapPath
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A B C D : Family Γ}
theorem functionMap_encode (i : C ⟶ A) (j : B ⟶ D) (f : A ⟶ B) :
    Term.map (functionMap i j) (encodeMap f) = encodeMap (i ≫ f ≫ j) := rfl
noncomputable def conjugate (i : C ⟶ A) (j : B ⟶ D) {f g : A ⟶ B}
    (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g))) :
    Term (homogeneousPath (maps C D) (encodeMap (i ≫ f ≫ j)) (encodeMap (i ≫ g ≫ j))) :=
  RecoveryFieldsFamily.relabelNative (homogeneousPathMap (functionMap i j) H)
    (functionMap_encode i j f) (functionMap_encode i j g)
end SquareKit.Cubical.Presheaf.RecoveryMapPath

end MapsPathConjugate

section FieldsFromLoopMapsPath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso fieldsReflIso StructuredPaths.fieldsFilling
variable {Γ Δ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p)) (σ : Δ ⟶ Γ)
noncomputable def oldLoopMap (FS : Filling S) (hFS : FS.Lawful) :=
  Functor.whiskerLeft σ.mapElements (fieldsFromLoop a s t p h FS hFS).1 ≫
    (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) p σ).hom
noncomputable def newLoopMap (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful) :=
  (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
    (fieldsFromLoop (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)
      (homogeneousReindex p σ) (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) GS hGS).1
theorem oldLoopMap_form (FS : Filling S) (hFS : FS.Lawful) :
    oldLoopMap a s t p h σ FS hFS =
      Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv ≫
        Functor.whiskerLeft σ.mapElements (along (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) h
          (StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS)) ≫
        (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) p σ).hom := by
  unfold oldLoopMap
  rw [fromLoop_map]
  rfl
theorem newLoopMap_form (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful) :
    newLoopMap a s t p h σ GS hGS =
      (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
        (fieldsReflIso (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)).inv ≫
        along (StructuredPaths.fields
          (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
          (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)))
          (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h)
          (StructuredPaths.fieldsFilling
            (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
            (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)) GS hGS) := by
  unfold newLoopMap
  rw [fromLoop_map]
noncomputable def fromLoopMapsPath
    (FS : Filling S) (hFS : FS.Lawful)
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful) :
    Term (homogeneousPath _ (encodeMap (oldLoopMap a s t p h σ FS hFS))
      (encodeMap (newLoopMap a s t p h σ GS hGS))) := by
  let F := StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let hF := StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let G := StructuredPaths.fieldsFilling
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)) GS hGS
  let hG := StructuredPaths.fieldsFilling_lawful
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)) GS hGS
  let H := RecoveryMapPath.conjugate (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) (𝟙 _)
    (transportMapsPath (sigmaIntro a s) (sigmaIntro a t) σ h F hF G hG)
  refine relabelNative H ?_ ?_
  · apply congrArg encodeMap
    simp only [Category.comp_id]
    exact (oldLoopMap_form a s t p h σ FS hFS).symm
  · apply congrArg encodeMap
    simp only [Category.comp_id, ← Category.assoc]
    rw [fieldsRefl_inverse_square]
    simpa only [Category.assoc, G, reindexed, sigmaIntro_reindex] using (newLoopMap_form a s t p h σ GS hGS).symm
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsFromLoopMapsPath

section AlongMapsCompare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryMapPath
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (R : Family (total A)) (a b : Term A)
  (F : Filling R) (hF : F.Lawful)
  (h k : Term (homogeneousPath A a b)) (H : Term (homogeneousPath _ h k))
noncomputable def alongHomotopy :
    Term (homogeneousPath (reindex (fiber R b) (projection (fiber R a)))
      (Term.map (Functor.whiskerLeft (projection (fiber R a)).mapElements (along R h F)) (generic (fiber R a)))
      (Term.map (Functor.whiskerLeft (projection (fiber R a)).mapElements (along R k F)) (generic (fiber R a)))) := by
  let σ := projection (fiber R a)
  let τ := liftSub A σ
  let K := homogeneousPathMap (homogeneousReindexIso A a b σ).hom (homogeneousReindex H σ)
  let P := RecoveryTransportPath.compare (reindex R τ) (a.reindex σ) (b.reindex σ)
    (F.reindex τ) (hF.reindex τ) (generic (fiber R a))
    (homogeneousReindex h σ) (homogeneousReindex k σ) K
  exact RecoveryFieldsFamily.relabelNative P
    (congrArg (fun m => Term.map m (generic (fiber R a))) (along_reindex R h F hF σ).symm)
    (congrArg (fun m => Term.map m (generic (fiber R a))) (along_reindex R k F hF σ).symm)
noncomputable def alongMapsCompare :
    Term (homogeneousPath _ (encodeMap (along R h F)) (encodeMap (along R k F))) :=
  pathLam (EquivalencePaths.mapLine (along R h F) (along R k F) (alongHomotopy R a b F hF h k H))
    (EquivalencePaths.mapLine_zero (along R h F) (along R k F) (alongHomotopy R a b F hF h k H))
    (EquivalencePaths.mapLine_one (along R h F) (along R k F) (alongHomotopy R a b F hF h k H))
end SquareKit.Cubical.Presheaf.RecoveryMapPath

end AlongMapsCompare

section FieldsMapsCompare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsFromLoop fieldsReflIso StructuredPaths.fieldsFilling
variable {Γ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h k : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p))
  (K : Term (homogeneousPath _ h k))
noncomputable def fieldsMapsCompare (FS : Filling S) (hFS : FS.Lawful) :
    Term (homogeneousPath _ (encodeMap (fieldsFromLoop a s t p h FS hFS).1)
      (encodeMap (fieldsFromLoop a s t p k FS hFS).1)) := by
  let F := StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let hF := StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let H := RecoveryMapPath.conjugate (fieldsReflIso a s t).inv (𝟙 _)
    (RecoveryMapPath.alongMapsCompare (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t))
      (homogeneousRefl a) p F hF h k K)
  refine relabelNative H ?_ ?_
  · apply congrArg encodeMap
    simp only [Category.comp_id]
    exact (fromLoop_map a s t p h FS hFS).symm
  · apply congrArg encodeMap
    simp only [Category.comp_id]
    exact (fromLoop_map a s t p k FS hFS).symm
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsMapsCompare

section FieldsMapsRetag
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p q : Term (homogeneousPath A a a)) (e : p = q)
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p))
noncomputable def loopRetag : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) q) :=
  relabelNative h rfl e
theorem loopRetag_body : HEq (pathApp (loopRetag a p q e h)) (pathApp h) := by
  cases e
  rfl
include e in
theorem loopRetag_field_eq :
    reindex (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) (pair (𝟙 Γ) p) =
    reindex (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) (pair (𝟙 Γ) q) :=
  congrArg (fun v => reindex (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) (pair (𝟙 Γ) v)) e
attribute [local irreducible] fieldsFromLoop
theorem fromLoop_retag (FS : Filling S) (hFS : FS.Lawful) :
    (fieldsFromLoop a s t p h FS hFS).1 ≫ eqToHom (loopRetag_field_eq a s t p q e) =
      (fieldsFromLoop a s t q (loopRetag a p q e h) FS hFS).1 := by
  cases e
  exact Category.comp_id _
noncomputable def fieldsMapsRetagCompare (FS : Filling S) (hFS : FS.Lawful)
    (k : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) q))
    (K : Term (homogeneousPath _ (loopRetag a p q e h) k)) :
    Term (homogeneousPath _
      (encodeMap ((fieldsFromLoop a s t p h FS hFS).1 ≫ eqToHom (loopRetag_field_eq a s t p q e)))
      (encodeMap (fieldsFromLoop a s t q k FS hFS).1)) :=
  relabelNative (fieldsMapsCompare a s t q (loopRetag a p q e h) k K FS hFS)
    (congrArg encodeMap (fromLoop_retag a s t p q e h FS hFS).symm) rfl
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsMapsRetag

section LoopRetagCoherence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def retaggedMappedLoop := RecoveryFieldsFamily.loopRetag
  ((base a s).reindex (liftSub (liftedDecode a) σ))
  (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ))
  (selectedPath (σ ≫ a) (s.reindex σ)) (selectedPath_reindex a s σ) (mappedFieldLoop a s σ)
theorem retaggedMappedLoop_body : pathApp (retaggedMappedLoop a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) :=
  (eq_of_heq (RecoveryFieldsFamily.loopRetag_body _ _ _ (selectedPath_reindex a s σ)
    (mappedFieldLoop a s σ))).trans (mappedFieldLoop_body a s σ)
noncomputable def retaggedFieldLoopCoherence := RecoveryHigherBodies.comparison
  (retaggedMappedLoop a s σ) (proposedLoop (σ ≫ a) (s.reindex σ))
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherence a σ (fieldProjection (σ ≫ a))) (retaggedMappedLoop_body a s σ)
  (proposedLoop_body (σ ≫ a) (s.reindex σ))
end SquareKit.Cubical.Presheaf.RecoveryIdentityLoop

end LoopRetagCoherence

section CanonicalLoopAligned
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalLoopAligned
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mapped := mappedHigher (A := SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))))
  (sigmaIntro (A := SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))) (base a s) (left a s))
  (sigmaIntro (A := SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))) (base a s) (right a))
  (liftSub (liftedDecode a) σ) (proposedLoop a s)
attribute [local irreducible] uaIdentity proposedLoop identityLoopReindex
 theorem mapped_body : pathApp (mapped a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) := by
  have h0 := comparison_body_eq (proposedLoop a s) (identityLoopReindex a (fieldProjection a))
    (proposedLoop_body a s) (liftSub (liftedDecode a) σ)
  have h1 := congrArg pathApp (SeedProbe.identityLoop_comp a (fieldProjection a) (liftSub (liftedDecode a) σ))
  have h2 := relabel_body (identityLoopReindex a (fieldProjection (σ ≫ a) ≫ σ)) rfl
    (congrArg (fun p => reindexPath p (fieldProjection (σ ≫ a))) (SeedProbe.identityUa_reindex a σ))
  exact h0.trans (h1.trans h2.symm)
noncomputable def retagged := loopRetag
  (A := reindex (SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))) (liftSub (liftedDecode a) σ))
  ((base a s).reindex (liftSub (liftedDecode a) σ))
  (homogeneousReindex (a := base a s) (b := base a s) (A := SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))) (selectedPath a s) (liftSub (liftedDecode a) σ))
  (selectedPath (σ ≫ a) (s.reindex σ)) (selectedPath_reindex a s σ) (mapped a s σ)
theorem retagged_body : pathApp (retagged a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) :=
  (eq_of_heq (loopRetag_body _ _ _ (selectedPath_reindex a s σ) (mapped a s σ))).trans (mapped_body a s σ)
noncomputable def coherence := RecoveryHigherBodies.comparison
  (retagged a s σ) (proposedLoop (σ ≫ a) (s.reindex σ))
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherence a σ (fieldProjection (σ ≫ a))) (retagged_body a s σ)
  (proposedLoop_body (σ ≫ a) (s.reindex σ))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalLoopAligned

end CanonicalLoopAligned
