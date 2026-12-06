import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldTransport
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityLoop
import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationExtension
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeFields

/- FieldsFromLoopMap -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p))
theorem fromLoop_map (FS : Filling S) (hFS : FS.Lawful) :
    (fieldsFromLoop a s t p h FS hFS).1 = (fieldsReflIso a s t).inv ≫
      along (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) h
        (StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS) := rfl
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsFromLoopReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition
universe u
attribute [local irreducible] fieldsFromLoop
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p)) (σ : Δ ⟶ Γ)
noncomputable def oldLoopOutput (FS : Filling S) (hFS : FS.Lawful)
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :=
  Term.map (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) p σ).hom
    (Term.map (Functor.whiskerLeft σ.mapElements (fieldsFromLoop a s t p h FS hFS).1) q)
noncomputable def newLoopOutput
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :=
  Term.map (fieldsFromLoop (S := reindex S (liftSub A σ))
    (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex p σ)
    (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) GS hGS).1
    (Term.map (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom q)
theorem oldLoopOutput_eq (FS : Filling S) (hFS : FS.Lawful)
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :
    oldLoopOutput a s t p h σ FS hFS q =
    Term.map (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) p σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements
        (along (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t)) h
          (StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS)))
        (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) q)) := by
  unfold oldLoopOutput
  rw [fromLoop_map]
  rfl
theorem newLoopOutput_eq (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :
    newLoopOutput a s t p h σ GS hGS q =
    Term.map (along (StructuredPaths.fields
        (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
        (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)))
      (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h)
      (StructuredPaths.fieldsFilling
        (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
        (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS))
      (Term.map (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).inv
        (Term.map (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom q)) := by
  unfold newLoopOutput
  rw [fromLoop_map]
  rfl
attribute [local irreducible] oldLoopOutput newLoopOutput StructuredPaths.fieldsFilling
noncomputable def relabelNative {Ξ : Context.{u}} {C : Family Ξ} {a₀ a₁ b₀ b₁ : Term C}
    (H : Term (homogeneousPath C a₀ a₁)) (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) :
    Term (homogeneousPath C b₀ b₁) := by
  cases h₀
  cases h₁
  exact H
noncomputable def fromLoop_reindex
    (FS : Filling S) (hFS : FS.Lawful)
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :
    Term (homogeneousPath _ (oldLoopOutput a s t p h σ FS hFS q) (newLoopOutput a s t p h σ GS hGS q)) := by
  let F := StructuredPaths.fieldsFilling (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let hF := StructuredPaths.fieldsFilling_lawful (sigmaIntro a s) (sigmaIntro a t) FS hFS
  let G := StructuredPaths.fieldsFilling
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ)) (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS
  let hG := StructuredPaths.fieldsFilling_lawful
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ)) (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS
  let H := transport_reindex (sigmaIntro a s) (sigmaIntro a t) σ h F hF G hG
    (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) q)
  exact relabelNative H (oldLoopOutput_eq a s t p h σ FS hFS q).symm
    ((congrArg (fun x => Term.map
      (along (StructuredPaths.fields (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
        (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)))
        (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) G) x)
      (fieldsRefl_inv_reindex a s t σ q)).trans (newLoopOutput_eq a s t p h σ GS hGS q).symm)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldLineHomotopy -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def oldMap := IntervalTransport.map FR (endpoint Γ false) (endpoint Γ true) ≫ Functor.whiskerLeft (endpointSub Γ true).mapElements f
noncomputable def newMap := Functor.whiskerLeft (endpointSub Γ false).mapElements f ≫ IntervalTransport.map FQ (endpoint Γ false) (endpoint Γ true)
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
    (Term.map m (generic (reindex R (endpointSub Γ false))))) (IntervalTransport.map_reindex FR hFR (endpoint Γ false) (endpoint Γ true) σ)
  have e₁ := congrArg (fun m => Term.map m
    (Term.map (Functor.whiskerLeft σ.mapElements (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (generic (reindex R (endpointSub Γ false))))) (IntervalTransport.map_reindex FQ hFQ (endpoint Γ false) (endpoint Γ true) σ)
  exact RecoveryFieldsFamily.relabelNative H e₀ e₁
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- FieldLineMapsPath -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def mapsPath : Term (homogeneousPath _ (encodeMap (oldMap f FR)) (encodeMap (newMap f FQ))) :=
  pathLam (EquivalencePaths.mapLine (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
    (EquivalencePaths.mapLine_zero (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
    (EquivalencePaths.mapLine_one (oldMap f FR) (newMap f FQ) (mapHomotopy f FR hFR FQ hFQ))
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- MapsPathConjugate -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryMapPath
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
end SquareKit.Cubical.Cartesian.RecoveryMapPath
end

/- IdentityFieldData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def base := sigmaFst (identitySource .carrier a s)
noncomputable def left := sigmaSnd (identitySource .carrier a s)
noncomputable def right := sigmaSnd (identityTarget .carrier a)
noncomputable def selectedPath := homogeneousReindex (uaPath .carrier a s) (identityFieldBase .carrier a)
noncomputable def filling :=
  (StructureIdentity.Native.filling .carrier
    (NativeDecode.filling (movingTarget (Γ := total (targetData .carrier a))))
    (NativeDecode.filling_lawful (movingTarget (Γ := total (targetData .carrier a))))).1.reindex
    (liftSub (SmallUniverse.family _) (identityFieldBase .carrier a))
theorem filling_lawful : (filling a).Lawful :=
  (StructureIdentity.Native.filling .carrier
    (NativeDecode.filling (movingTarget (Γ := total (targetData .carrier a))))
    (NativeDecode.filling_lawful (movingTarget (Γ := total (targetData .carrier a))))).2.reindex _
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- IdentityFieldPath -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
attribute [local irreducible] uaIdentity uaPath identityUa
theorem selectedPath_reindex :
    homogeneousReindex (RecoveryIdentityFields.selectedPath a s) (liftSub (liftedDecode a) σ) =
      RecoveryIdentityFields.selectedPath (σ ≫ a) (Term.reindex s σ) := by
  have h0 := congrArg (fun p => reindexPath p (liftSub (liftedDecode a) σ)) (uaPath_at .carrier a s)
  have h1 := congrArg (fun p => reindexPath p (projection (liftedDecode (σ ≫ a)))) (SeedProbe.identityUa_reindex a σ)
  have h2 := uaPath_at .carrier (σ ≫ a) (Term.reindex s σ)
  exact h0.trans (h1.trans h2.symm)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- FieldLoopProposal -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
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
noncomputable def fieldProjection := projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- FieldsEndpointWhiskerBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsEndpointMorphism -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldAlongMapsPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
noncomputable def mapToMapsPath {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
    (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
    (X₀ X₁ Y₀ Y₁ : Family Γ)
    (hR₀ : reindex R (endpointSub Γ false) = X₀) (hR₁ : reindex R (endpointSub Γ true) = X₁)
    (hQ₀ : reindex Q (endpointSub Γ false) = Y₀) (hQ₁ : reindex Q (endpointSub Γ true) = Y₁) :
    Term (homogeneousPath (maps X₀ Y₁)
      (encodeMap (IntervalTransport.mapTo FR (endpoint Γ false) (endpoint Γ true) X₀ X₁ hR₀ hR₁ ≫ endpointMap f true X₁ Y₁ hR₁ hQ₁))
      (encodeMap (endpointMap f false X₀ Y₀ hR₀ hQ₀ ≫ IntervalTransport.mapTo FQ (endpoint Γ false) (endpoint Γ true) Y₀ Y₁ hQ₀ hQ₁))) := by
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
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- FieldsTransportMapsPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsReflMorphism -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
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
      (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).hom =
    Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).hom ≫
      (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom := by
  unfold fieldsReflIso
  exact (fieldsReindex_square (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).trans
    (congrArg (fun f => Functor.whiskerLeft σ.mapElements (fieldsAtIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a)).hom ≫ f)
      (fieldsAlong_refl_hom a s t σ))
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsReflInverseMorphism -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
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
      (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).inv :=
  square_inv (Functor.isoWhiskerLeft σ.mapElements (fieldsReflIso a s t))
    (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ))
    _ _ (fieldsRefl_square a s t σ)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsFromLoopMapsPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition
universe u
theorem sigmaIntro_reindex {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (a : Term A) (s : Term (reindex S (pair (𝟙 Γ) a))) (σ : Δ ⟶ Γ) :
    Term.reindex (sigmaIntro a s) σ =
      sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) := rfl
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
    (fieldsFromLoop (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)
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
        (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).inv ≫
        along (StructuredPaths.fields
          (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
          (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)))
          (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h)
          (StructuredPaths.fieldsFilling
            (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
            (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS) := by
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
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS
  let hG := StructuredPaths.fieldsFilling_lawful
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end
