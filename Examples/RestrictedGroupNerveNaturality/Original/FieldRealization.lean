import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity

section IdentityReindexedFilling
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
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
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end IdentityReindexedFilling

section CanonicalFieldInputs
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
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
  ((base a s).reindex (delta a σ)) ((base a s).reindex (delta a σ))) := selectedPath (σ ≫ a) (s.reindex σ)
theorem path_eq : homogeneousReindex (oldPath a s) (delta a σ) = newPath a s σ := selectedPath_reindex a s σ
noncomputable def newLoop : Term (homogeneousPath (homogeneousPath (reindex (ambient a) (delta a σ))
  ((base a s).reindex (delta a σ)) ((base a s).reindex (delta a σ)))
  (homogeneousRefl ((base a s).reindex (delta a σ))) (newPath a s σ)) := proposedLoop (σ ≫ a) (s.reindex σ)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end CanonicalFieldInputs

section FieldsInputFilling
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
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
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsInputFilling

section FieldsFromLoopCompleteMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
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
    (q : Term (homogeneousPath (reindex A σ) (a.reindex σ) (a.reindex σ)))
    (e : homogeneousReindex p σ = q)
    (k : Term (homogeneousPath (homogeneousPath (reindex A σ) (a.reindex σ) (a.reindex σ))
      (homogeneousRefl (a.reindex σ)) q))
    (K : Term (homogeneousPath _
      (loopRetag (a.reindex σ) (homogeneousReindex p σ) q e
        (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h)) k)) :
    Term (homogeneousPath _
      (encodeMap (oldLoopMap a s t p h σ FS hFS ≫ eqToHom
        (loopRetag_field_eq (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)
          (homogeneousReindex p σ) q e)))
      (encodeMap ((homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
        (fieldsFromLoop (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ) q k GS hGS).1))) := by
  let j := eqToHom (loopRetag_field_eq (S := reindex S (liftSub A σ))
    (a.reindex σ) (s.reindex σ) (t.reindex σ) (homogeneousReindex p σ) q e)
  let I := homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ
  let H₀ := RecoveryMapPath.conjugate (𝟙 _) j (fromLoopMapsPath a s t p h σ FS hFS GS hGS)
  let P₀ := relabelNative H₀ (congrArg encodeMap (Category.id_comp _))
    (congrArg encodeMap (Category.id_comp _))
  let H₁ := RecoveryMapPath.conjugate I.hom (𝟙 _)
    (fieldsMapsRetagCompare (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)
      (homogeneousReindex p σ) q e (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) GS hGS k K)
  have h₁ : I.hom ≫ ((fieldsFromLoop (S := reindex S (liftSub A σ))
      (a.reindex σ) (s.reindex σ) (t.reindex σ) (homogeneousReindex p σ)
      (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h) GS hGS).1 ≫ j) ≫ 𝟙 _ =
      newLoopMap a s t p h σ GS hGS ≫ j := by
    simp only [Category.comp_id, newLoopMap, Category.assoc, I]
  have h₂ : I.hom ≫ (fieldsFromLoop (S := reindex S (liftSub A σ))
      (a.reindex σ) (s.reindex σ) (t.reindex σ) q k GS hGS).1 ≫ 𝟙 _ =
      I.hom ≫ (fieldsFromLoop (S := reindex S (liftSub A σ))
      (a.reindex σ) (s.reindex σ) (t.reindex σ) q k GS hGS).1 := by
    simp only [Category.comp_id]
  let P₁ := relabelNative H₁ (congrArg encodeMap h₁) (congrArg encodeMap h₂)
  let FD := (inputPathFilling a s t FS hFS).reindex σ
  let hFD := (inputPathFilling_lawful a s t FS hFS).reindex σ
  let FT := (StructuredPaths.fieldsFilling
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)) GS hGS).reindex (pair (𝟙 Δ) q)
  let hFT := (StructuredPaths.fieldsFilling_lawful
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ))
    (sigmaIntro (B := reindex S (liftSub A σ)) (a.reindex σ) (t.reindex σ)) GS hGS).reindex (pair (𝟙 Δ) q)
  exact homogeneousConcat (mapsFilling FD hFD FT) (mapsFilling_lawful FD hFD FT hFT) P₀ P₁
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsFromLoopCompleteMaps

section NativeFamilyMapsCore
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def familyCore := @fromLoopCompleteMaps (pointContext a)
  (total (reindex (liftedDecode a) σ)) (ambient a) (fieldFamily a)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end NativeFamilyMapsCore

section NativeFamilyPointCore
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryIdentityLoop RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def actualPointCore := familyCore a σ (base a s)
noncomputable def simplePointCore := familyCore a σ (term (fieldProjection a ≫ a))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end NativeFamilyPointCore

section NativeFamilySourceCore
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def sourceCore := actualPointCore a s σ (sourceLeft a s) (sourceRight a s)
noncomputable def pathCore := sourceCore a s σ (oldPath a s) (oldLoop a s) (delta a σ)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end NativeFamilySourceCore

section NativeFamilyFillingCore
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def fillingCore := pathCore a s σ (oldFilling a) (oldFilling_lawful a) (newFilling a σ) (newFilling_lawful a σ)
noncomputable def newPathCore := fillingCore a s σ (newPath a s σ) (path_eq a s σ) (newLoop a s σ)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end NativeFamilyFillingCore

section CanonicalInputBodies
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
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
noncomputable def retaggedInput := loopRetag ((base a s).reindex (delta a σ))
  (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ) (mappedInput a s σ)
theorem retaggedInput_body : pathApp (retaggedInput a s σ) =
    pathApp (alignedActual a σ (fieldProjection (σ ≫ a))) :=
  (eq_of_heq (loopRetag_body _ _ _ (path_eq a s σ) (mappedInput a s σ))).trans (mappedInput_body a s σ)
noncomputable def inputCoherence := RecoveryHigherBodies.comparison
  (retaggedInput a s σ) (newLoop a s σ)
  (alignedActual a σ (fieldProjection (σ ≫ a))) (identityLoopReindex (σ ≫ a) (fieldProjection (σ ≫ a)))
  (actualCoherence a σ (fieldProjection (σ ≫ a))) (retaggedInput_body a s σ)
  (proposedLoop_body (σ ≫ a) (s.reindex σ))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end CanonicalInputBodies

section CanonicalExactInputBodies2
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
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
  (actualCoherence a σ (fieldProjection (σ ≫ a))) (retaggedExact2_body a s σ)
  (proposedLoop_body (σ ≫ a) (s.reindex σ))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end CanonicalExactInputBodies2

section CanonicalExactEndpoint
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs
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
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInputs

end CanonicalExactEndpoint

section FieldsFromLoopCompleteNamed
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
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
    (q : Term (homogeneousPath (reindex A σ) (a.reindex σ) (a.reindex σ)))
    (e : homogeneousReindex p σ = q)
    (k : Term (homogeneousPath (homogeneousPath (reindex A σ) (a.reindex σ) (a.reindex σ))
      (homogeneousRefl (a.reindex σ)) q))
    (L : Term (homogeneousPath (homogeneousPath (reindex A σ) (a.reindex σ) (a.reindex σ))
      (homogeneousRefl (a.reindex σ)) q))
    (eL : L = loopRetag (a.reindex σ) (homogeneousReindex p σ) q e
      (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h))
    (K : Term (homogeneousPath _ L k)) :
    Term (homogeneousPath _
      (encodeMap (oldLoopMap a s t p h σ FS hFS ≫ eqToHom
        (loopRetag_field_eq (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ)
          (homogeneousReindex p σ) q e)))
      (encodeMap ((homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom ≫
        (fieldsFromLoop (S := reindex S (liftSub A σ)) (a.reindex σ) (s.reindex σ) (t.reindex σ) q k GS hGS).1))) :=
  fromLoopCompleteMaps a s t p h σ FS hFS GS hGS q e k (relabelNative K eL rfl)
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsFromLoopCompleteNamed

section NativeNamedStages
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalNamed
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
end SquareKit.Cubical.Presheaf.RecoveryCanonicalNamed

end NativeNamedStages
