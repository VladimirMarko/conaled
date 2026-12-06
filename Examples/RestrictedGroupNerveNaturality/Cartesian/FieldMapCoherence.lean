import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityLoop
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMaps
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison

/- FieldTransportPath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryTransportPath
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (R : Family (total A)) (p q : Term A)
  (F : Filling R) (hF : F.Lawful) (x : Term (fiber R p))
abbrev P := homogeneousPath A p q
def genericPath : Term (homogeneousPath (reindex A (projection (P p q)))
    (Term.reindex p (projection (P p q))) (Term.reindex q (projection (P p q)))) :=
  Term.map (homogeneousReindexIso A p q (projection (P p q))).hom (generic (P p q))
def transportMap : P p q ⟶ fiber R q :=
  IntervalTransport.mapOfSection
    (Term.map (along (reindex R (liftSub A (projection (P p q)))) (genericPath p q)
      (F.reindex (liftSub A (projection (P p q))))) (Term.reindex x (projection (P p q))))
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
end SquareKit.Cubical.Cartesian.RecoveryTransportPath
end

/- AlongMapsCompare -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryMapPath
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
  let P := RecoveryTransportPath.compare (reindex R τ) (Term.reindex a σ) (Term.reindex b σ)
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
end SquareKit.Cubical.Cartesian.RecoveryMapPath
end

/- FieldsMapsCompare -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsMapsRetag -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsInputFilling -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
noncomputable def inputPathFilling (FS : Filling S) (hFS : FS.Lawful) :
    Filling (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) :=
  pathFilling (FS.reindex (projection (interval Γ) ≫ pair (𝟙 Γ) a)) (hFS.reindex _) s t
theorem inputPathFilling_lawful (FS : Filling S) (hFS : FS.Lawful) :
    (inputPathFilling a s t FS hFS).Lawful :=
  pathFilling_lawful (FS.reindex (projection (interval Γ) ≫ pair (𝟙 Γ) a)) (hFS.reindex (projection (interval Γ) ≫ pair (𝟙 Γ) a)) s t
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsFromLoopCompleteMaps -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso fieldsReflIso StructuredPaths.fieldsFilling
variable {Γ Δ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p)) (σ : Δ ⟶ Γ)
noncomputable def fromLoopCompleteMaps
    (FS : Filling S) (hFS : FS.Lawful)
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ)))
    (e : homogeneousReindex p σ = q)
    (k : Term (homogeneousPath (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ))
      (homogeneousRefl (Term.reindex a σ)) q))
    (K : Term (homogeneousPath _
      (loopRetag (Term.reindex a σ) (homogeneousReindex p σ) q e
        (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h)) k)) :
    Term (homogeneousPath _
      (encodeMap (oldLoopMap a s t p h σ FS hFS ≫ eqToHom
        (loopRetag_field_eq (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)
          (homogeneousReindex p σ) q e)))
      (encodeMap ((homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
        (fieldsFromLoop (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ) q k GS hGS).1))) := by
  cases e
  let I := homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ
  let H₀ := fromLoopMapsPath a s t p h σ FS hFS GS hGS
  let H₁ := RecoveryMapPath.conjugate I.hom (𝟙 _)
    (fieldsMapsCompare (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)
      (homogeneousReindex p σ) (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) k K GS hGS)
  let P₁ : Term (homogeneousPath _ (encodeMap (newLoopMap a s t p h σ GS hGS))
      (encodeMap (I.hom ≫ (fieldsFromLoop (S := reindex S (liftSub A σ))
        (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex p σ) k GS hGS).1))) := by
    refine relabelNative H₁ ?_ ?_
    · apply congrArg encodeMap
      simp only [Category.comp_id, newLoopMap, I]
    · apply congrArg encodeMap
      simp only [Category.comp_id]
  let FD := (inputPathFilling a s t FS hFS).reindex σ
  let hFD := (inputPathFilling_lawful a s t FS hFS).reindex σ
  let FT := (StructuredPaths.fieldsFilling
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS).reindex
    (pair (𝟙 Δ) (homogeneousReindex p σ))
  let hFT := (StructuredPaths.fieldsFilling_lawful
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex t σ)) GS hGS).reindex
    (pair (𝟙 Δ) (homogeneousReindex p σ))
  let H := homogeneousConcat (mapsFilling FD hFD FT) (mapsFilling_lawful FD hFD FT hFT) H₀ P₁
  refine relabelNative H ?_ rfl
  apply congrArg encodeMap
  simp only [eqToHom_refl, Category.comp_id]
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsFromLoopCompleteNamed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso fieldsReflIso StructuredPaths.fieldsFilling
variable {Γ Δ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p)) (σ : Δ ⟶ Γ)
noncomputable def fromLoopCompleteNamed
    (FS : Filling S) (hFS : FS.Lawful)
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ)))
    (e : homogeneousReindex p σ = q)
    (k : Term (homogeneousPath (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ))
      (homogeneousRefl (Term.reindex a σ)) q))
    (L : Term (homogeneousPath (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ))
      (homogeneousRefl (Term.reindex a σ)) q))
    (eL : L = loopRetag (Term.reindex a σ) (homogeneousReindex p σ) q e
      (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h))
    (K : Term (homogeneousPath _ L k)) :
    Term (homogeneousPath _
      (encodeMap (oldLoopMap a s t p h σ FS hFS ≫ eqToHom
        (loopRetag_field_eq (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)
          (homogeneousReindex p σ) q e)))
      (encodeMap ((homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
        (fieldsFromLoop (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ) q k GS hGS).1))) :=
  fromLoopCompleteMaps a s t p h σ FS hFS GS hGS q e k (relabelNative K eL rfl)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- LoopBodyMaps -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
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
  congrArg (fun t => Term.reindex t (liftSub (interval Γ) σ)) h
variable {a b : Γ ⟶ smallFamilyCodes.{u}} {p q p' q' : Term (paths a b)}
theorem comparison_body_eq
    (h : Term (homogeneousPath (paths a b) p q)) (k : Term (homogeneousPath (paths a b) p' q'))
    (H : pathApp h = pathApp k) (σ : Δ ⟶ Γ) :
    pathApp (reindexComparison h σ) = pathApp (reindexComparison k σ) :=
  mapped_body_eq (nativePathReindex a b σ) _ _ (reindexed_body_eq h k H σ)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- IdentityReindexedFilling -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def rebuiltFilling : Filling
  (reindex (reindex (objectFields .carrier)
    (liftSub (SmallUniverse.family (total (targetData .carrier a))) (identityFieldBase .carrier a)))
    (liftSub (SmallUniverse.family (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))))
      (liftSub (liftedDecode a) σ))) := filling (σ ≫ a)
theorem rebuiltFilling_lawful : (rebuiltFilling a σ).Lawful := filling_lawful (σ ≫ a)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- CanonicalFieldInputs -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable abbrev pointContext := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))
noncomputable abbrev ambient : Family (pointContext a) := SmallUniverse.family (pointContext a)
noncomputable abbrev fieldFamily : Family (total (ambient a)) := reindex (objectFields .carrier)
  (liftSub (SmallUniverse.family (total (targetData .carrier a))) (identityFieldBase .carrier a))
noncomputable def sourceLeft : Term (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) := left a s
noncomputable def sourceRight : Term (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) := right a
noncomputable def oldPath : Term (homogeneousPath (ambient a) (base a s) (base a s)) := selectedPath a s
noncomputable def oldLoop : Term (homogeneousPath (homogeneousPath (ambient a) (base a s) (base a s))
  (homogeneousRefl (base a s)) (oldPath a s)) := proposedLoop a s
noncomputable def delta : total (reindex (liftedDecode a) σ) ⟶ pointContext a := liftSub (liftedDecode a) σ
noncomputable def oldFilling : Filling (fieldFamily a) := filling a
theorem oldFilling_lawful : (oldFilling a).Lawful := filling_lawful a
noncomputable def newFilling : Filling (reindex (fieldFamily a) (liftSub (ambient a) (delta a σ))) := rebuiltFilling a σ
theorem newFilling_lawful : (newFilling a σ).Lawful := rebuiltFilling_lawful a σ
noncomputable def newPath : Term (homogeneousPath (reindex (ambient a) (delta a σ))
  (Term.reindex (base a s) (delta a σ)) (Term.reindex (base a s) (delta a σ))) := selectedPath (σ ≫ a) (Term.reindex s σ)
theorem path_eq : homogeneousReindex (oldPath a s) (delta a σ) = newPath a s σ := selectedPath_reindex a s σ
noncomputable def newLoop : Term (homogeneousPath (homogeneousPath (reindex (ambient a) (delta a σ))
  (Term.reindex (base a s) (delta a σ)) (Term.reindex (base a s) (delta a σ)))
  (homogeneousRefl (Term.reindex (base a s) (delta a σ))) (newPath a s σ)) := proposedLoop (σ ≫ a) (Term.reindex s σ)
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
end

/- CanonicalInputBodies -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mappedInput := mappedHigher (A := ambient a) (S := fieldFamily a)
  (sigmaIntro (base a s) (sourceLeft a s)) (sigmaIntro (base a s) (sourceRight a s)) (delta a σ) (oldLoop a s)
attribute [local irreducible] uaIdentity proposedLoop identityLoopReindex
 theorem mappedInput_body : pathApp (mappedInput a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) := by
  have h0 := comparison_body_eq (oldLoop a s) (identityLoopReindex a (fieldProjection a))
    (proposedLoop_body a s) (delta a σ)
  have h1 := congrArg pathApp (SeedProbe.identityLoop_comp a (fieldProjection a) (delta a σ))
  have h2 := relabel_body (identityLoopReindex a (fieldProjection (σ ≫ a) ≫ σ)) rfl
    (congrArg (fun p => reindexPath p (fieldProjection (σ ≫ a))) (SeedProbe.identityUa_reindex a σ))
  exact h0.trans (h1.trans h2.symm)
noncomputable def retaggedInput := loopRetag (Term.reindex (base a s) (delta a σ))
  (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ) (mappedInput a s σ)
theorem retaggedInput_body : pathApp (retaggedInput a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) :=
  (eq_of_heq (loopRetag_body _ _ _ (path_eq a s σ) (mappedInput a s σ))).trans (mappedInput_body a s σ)
noncomputable def inputCoherence := RecoveryHigherBodies.comparison
  (retaggedInput a s σ) (newLoop a s σ)
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherenceComplete a σ (fieldProjection (σ ≫ a))) (retaggedInput_body a s σ)
  (proposedLoop_body (σ ≫ a) (Term.reindex s σ))
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
end

/- CanonicalExactInputBodies2 -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def retaggedExact2 := loopRetag
  (Γ := total (reindex (liftedDecode a) σ)) (A := reindex (ambient a) (delta a σ))
  (Term.reindex (A := ambient a) (base a s) (delta a σ))
  (homogeneousReindex (Γ := pointContext a) (Δ := total (reindex (liftedDecode a) σ))
    (A := ambient a) (a := base a s) (b := base a s) (oldPath a s) (delta a σ))
  (newPath a s σ) (path_eq a s σ)
  (mappedHigher (Γ := pointContext a) (Δ := total (reindex (liftedDecode a) σ)) (A := ambient a) (S := fieldFamily a) (p := homogeneousRefl (Γ := pointContext a) (A := ambient a) (base a s)) (q := oldPath a s)
    (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceLeft a s))
    (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceRight a s)) (delta a σ) (oldLoop a s))
theorem retaggedExact2_body : pathApp (retaggedExact2 a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) :=
  (eq_of_heq (loopRetag_body _ _ _ (path_eq a s σ) (mappedInput a s σ))).trans (mappedInput_body a s σ)
noncomputable def inputCoherenceExact2 := RecoveryHigherBodies.comparison
  (Γ := total (reindex (liftedDecode a) σ))
  (A := homogeneousPath (reindex (ambient a) (delta a σ))
    (Term.reindex (A := ambient a) (base a s) (delta a σ))
    (Term.reindex (A := ambient a) (base a s) (delta a σ)))
  (x := homogeneousRefl (Term.reindex (A := ambient a) (base a s) (delta a σ))) (y := newPath a s σ)
  (retaggedExact2 a s σ) (newLoop a s σ)
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherenceComplete a σ (fieldProjection (σ ≫ a))) (retaggedExact2_body a s σ)
  (proposedLoop_body (σ ≫ a) (Term.reindex s σ))
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
end

/- CanonicalExactEndpoint -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem retaggedExact2_eq : retaggedExact2 a s σ = (loopRetag
  (Γ := total (reindex (liftedDecode a) σ)) (A := reindex (ambient a) (delta a σ))
  (Term.reindex (A := ambient a) (base a s) (delta a σ))
  (homogeneousReindex (Γ := pointContext a) (Δ := total (reindex (liftedDecode a) σ))
    (A := ambient a) (a := base a s) (b := base a s) (oldPath a s) (delta a σ))
  (newPath a s σ) (path_eq a s σ)
  (mappedHigher (Γ := pointContext a) (Δ := total (reindex (liftedDecode a) σ)) (A := ambient a) (S := fieldFamily a) (p := homogeneousRefl (Γ := pointContext a) (A := ambient a) (base a s)) (q := oldPath a s)
    (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceLeft a s))
    (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceRight a s)) (delta a σ) (oldLoop a s))) := rfl
end SquareKit.Cubical.Cartesian.RecoveryCanonicalInputs
end

/- NativeNamedStages -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryCanonicalNamed
open CategoryTheory EquivalenceFamilies SmallUniverse
open RecoveryIdentityFields RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] loopRetag mappedHigher oldPath newPath oldLoop newLoop
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def familyCore := @fromLoopCompleteNamed (pointContext a)
  (total (reindex (liftedDecode a) σ)) (ambient a) (fieldFamily a)
noncomputable def pointCore := familyCore a σ (base a s)
noncomputable def sourceCore := pointCore a s σ (sourceLeft a s) (sourceRight a s)
noncomputable def pathCore := sourceCore a s σ (oldPath a s) (oldLoop a s) (delta a σ)
noncomputable def fillingCore := pathCore a s σ (oldFilling a) (oldFilling_lawful a) (newFilling a σ) (newFilling_lawful a σ)
noncomputable def newPathCore := fillingCore a s σ (newPath a s σ) (path_eq a s σ) (newLoop a s σ)
noncomputable def endpointCore := newPathCore a s σ (retaggedExact2 a s σ) (retaggedExact2_eq a s σ)
noncomputable def nativeMaps := endpointCore a s σ (inputCoherenceExact2 a s σ)
end SquareKit.Cubical.Cartesian.RecoveryCanonicalNamed
end
