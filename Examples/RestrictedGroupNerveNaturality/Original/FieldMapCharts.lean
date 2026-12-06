import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity
import Examples.RestrictedGroupNerveNaturality.Original.FieldRealization
import Examples.RestrictedGroupNerveNaturality.Original.FieldReconstruction

section IdentityFieldCharts
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def nativeFields :=
  reindex (StructuredPaths.fields (identitySource .carrier a s) (identityTarget .carrier a))
    (pair (𝟙 _) (selectedPath a s))
noncomputable def identityChart : reindex (uaFields .carrier a s) (identityFieldBase .carrier a) ≅ nativeFields a s :=
  fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
    (uaPath .carrier a s) (identityFieldBase .carrier a)
noncomputable def fieldAlignment := eqToIso (RecoveryPointedFields.fields_eq
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identitySource .carrier a s))
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identityTarget .carrier a))
  (identitySource .carrier (σ ≫ a) (s.reindex σ)) (identityTarget .carrier (σ ≫ a))
  (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ)) (selectedPath (σ ≫ a) (s.reindex σ))
  (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)
  (heq_of_eq (RecoveryIdentityLoop.selectedPath_reindex a s σ)))
noncomputable def nativeComparison : reindex (nativeFields a s) (liftSub (liftedDecode a) σ) ≅ nativeFields (σ ≫ a) (s.reindex σ) :=
  fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ) ≪≫ fieldAlignment a s σ
noncomputable def outputChartMap : reindex (nativeFields a s) (liftSub (liftedDecode a) σ) ⟶ nativeFields (σ ≫ a) (s.reindex σ) :=
  Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityChart a s).inv ≫
    (fieldsAtPoint a s σ).hom ≫ (identityChart (σ ≫ a) (s.reindex σ)).hom
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end IdentityFieldCharts

section ProposedIdentityMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def proposedMap : identityFieldPath .carrier a s ⟶ nativeFields a s :=
  (fieldsFromLoop (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (oldFilling a) (oldFilling_lawful a)).1
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end ProposedIdentityMap

section NativeMapEndpoints
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def rawOldMap : reindex (identityFieldPath .carrier a s) (delta a σ) ⟶ nativeFields (σ ≫ a) (s.reindex σ) :=
  oldLoopMap (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (delta a σ) (oldFilling a) (oldFilling_lawful a) ≫
  eqToHom (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((base a s).reindex (delta a σ)) ((sourceLeft a s).reindex (delta a σ)) ((sourceRight a s).reindex (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
noncomputable def rawNewMap : reindex (identityFieldPath .carrier a s) (delta a σ) ⟶ nativeFields (σ ≫ a) (s.reindex σ) :=
  (homogeneousReindexIso (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) (sourceLeft a s) (sourceRight a s) (delta a σ)).hom ≫
  (fieldsFromLoop (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((base a s).reindex (delta a σ)) ((sourceLeft a s).reindex (delta a σ)) ((sourceRight a s).reindex (delta a σ))
    (newPath a s σ) (newLoop a s σ) (newFilling a σ) (newFilling_lawful a σ)).1
noncomputable def oldMap := Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s) ≫ (nativeComparison a s σ).hom
noncomputable def newMap := (RecoverySourceSeed.fieldPathComparison a s σ).hom ≫ proposedMap (σ ≫ a) (s.reindex σ)
theorem rawNewMap_eq : rawNewMap a s σ = newMap a s σ := rfl
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeMapEndpoints

section NativeOutputCastData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def rawFieldsIso := fieldsReindexIso
  (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceLeft a s))
  (sigmaIntro (A := ambient a) (B := fieldFamily a) (base a s) (sourceRight a s)) (oldPath a s) (delta a σ)
theorem rawFieldsIso_eq : rawFieldsIso a s σ = fieldsReindexIso
    (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s) (delta a σ) := rfl
noncomputable def rawOutputCast := eqToHom
  (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((base a s).reindex (delta a σ)) ((sourceLeft a s).reindex (delta a σ)) ((sourceRight a s).reindex (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOutputCastData

section NativeOldMapComponents
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
 theorem cast_component {Ξ : Context.{u}} {A B : Family Ξ} (e : A = B)
    (x : Ξ.Elements) (p : A.obj x) : HEq ((eqToHom e).app x p) p := by
  cases e
  rfl
 theorem comp_cast_component {Ξ : Context.{u}} {A B C : Family Ξ}
    (f : A ⟶ B) (e : B = C) (x : Ξ.Elements) (p : A.obj x) :
    HEq ((f ≫ eqToHom e).app x p) (f.app x p) :=
  cast_component e x (f.app x p)
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def preMap := Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s) ≫ (rawFieldsIso a s σ).hom
theorem raw_component (x : (total (reindex (liftedDecode a) σ)).Elements)
    (p : (reindex (identityFieldPath .carrier a s) (delta a σ)).obj x) :
    HEq ((rawOldMap a s σ).app x p) ((preMap a s σ).app x p) := by
  exact comp_cast_component _ _ x p
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldMapComponents

section NativeOldPreMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldPreMap := Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s) ≫
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s) (delta a σ)).hom
theorem oldPreMap_eq : oldPreMap a s σ = preMap a s σ := by
  unfold oldPreMap preMap
  rw [rawFieldsIso_eq]
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldPreMap

section NativeAlignmentObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def alignmentProof := (RecoveryPointedFields.fields_eq
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identitySource .carrier a s))
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identityTarget .carrier a))
  (identitySource .carrier (σ ≫ a) (s.reindex σ)) (identityTarget .carrier (σ ≫ a))
  (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ)) (selectedPath (σ ≫ a) (s.reindex σ))
  (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)
  (heq_of_eq (RecoveryIdentityLoop.selectedPath_reindex a s σ)))
set_option linter.defProp false in
noncomputable def alignmentObservation := cast_component (alignmentProof a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeAlignmentObservation

section NativeAlignmentFamilyCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
def familyCast {Ξ : Context.{u}} {A B : Family Ξ} (e : A = B) : A ⟶ B := eqToHom e
def familyCastIso {Ξ : Context.{u}} {A B : Family Ξ} (e : A = B) : A ≅ B := eqToIso e
theorem familyCastIso_hom {Ξ : Context.{u}} {A B : Family Ξ} (e : A = B) :
    (familyCastIso e).hom = familyCast e := rfl
noncomputable def alignmentCast := familyCast (alignmentProof a s σ)
noncomputable def alignmentCastIso := familyCastIso (alignmentProof a s σ)
theorem alignment_iso : fieldAlignment a s σ = alignmentCastIso a s σ := rfl
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeAlignmentFamilyCast

section NativeAlignmentTarget
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
def familyRight {Ξ : Context.{u}} {A B : Family Ξ} (_e : A = B) : Family Ξ := B
def familyLeft {Ξ : Context.{u}} {A B : Family Ξ} (_e : A = B) : Family Ξ := A
noncomputable def alignmentTarget := familyRight (alignmentProof a s σ)
noncomputable def alignmentSource := familyLeft (alignmentProof a s σ)
theorem alignmentTarget_eq : alignmentTarget a s σ = nativeFields (σ ≫ a) (s.reindex σ) := rfl
noncomputable def alignmentTyped : alignmentSource a s σ ≅ nativeFields (σ ≫ a) (s.reindex σ) := fieldAlignment a s σ
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeAlignmentTarget

section NativeComparisonExactObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
def IdentityObservation {Ξ : Context.{u}} {A B : Family Ξ} (f : A ⟶ B) : Prop :=
  ∀ (x : Ξ.Elements) (p : A.obj x), HEq (f.app x p) p
theorem familyCast_observation {Ξ : Context.{u}} {A B : Family Ξ} (e : A = B) :
    IdentityObservation (familyCastIso e).hom := cast_component e
 theorem alignment_observation : IdentityObservation (fieldAlignment a s σ).hom := by
  rw [alignment_iso]
  exact familyCast_observation (alignmentProof a s σ)
theorem pre_observation {Ξ : Context.{u}} {A B C : Family Ξ}
    (g : B ⟶ C) (h : IdentityObservation g) (f : A ⟶ B)
    (x : Ξ.Elements) (p : A.obj x) : HEq ((f ≫ g).app x p) (f.app x p) :=
  h x (f.app x p)
attribute [local irreducible] IdentityObservation
set_option linter.defProp false in
noncomputable def comparisonObservation := pre_observation
  (fieldAlignment a s σ).hom (alignment_observation a s σ)
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ)).hom
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeComparisonExactObservation

section NativeOldObservationFamily
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem precompose_observation {Ξ : Context.{u}} {A B C D : Family Ξ}
    (g : B ⟶ C) (j : B ⟶ D)
    (h : ∀ (x : Ξ.Elements) (q : B.obj x), HEq (g.app x q) (j.app x q)) (f : A ⟶ B)
    (x : Ξ.Elements) (p : A.obj x) : HEq ((f ≫ g).app x p) ((f ≫ j).app x p) :=
  h x (f.app x p)
set_option linter.defProp false in
noncomputable def oldObservation := precompose_observation _ _ (comparisonObservation a s σ)
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldObservationFamily

section NativeOldPostObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem post_observation_exact {Ξ : Context.{u}} {A B C : Family Ξ}
    (f : A ⟶ B) (g : B ⟶ C) (h : IdentityObservation g)
    (x : Ξ.Elements) (p : A.obj x) : HEq ((f ≫ g).app x p) (f.app x p) := h x (f.app x p)
attribute [local irreducible] IdentityObservation
set_option linter.defProp false in
noncomputable def postComparisonObservation := post_observation_exact
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ)).hom
  (fieldAlignment a s σ).hom (alignment_observation a s σ)
set_option linter.defProp false in
noncomputable def oldPostObservation := precompose_observation _ _ (postComparisonObservation a s σ)
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldPostObservation

section NativeTypedAlignmentObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem alignmentTypedProof : alignmentSource a s σ = nativeFields (σ ≫ a) (s.reindex σ) :=
  (alignmentProof a s σ).trans (alignmentTarget_eq a s σ)
noncomputable def alignmentTypedCastIso := familyCastIso (alignmentTypedProof a s σ)
theorem alignmentTyped_eq : alignmentTyped a s σ = alignmentTypedCastIso a s σ := rfl
theorem alignmentTypedObservation : IdentityObservation (alignmentTyped a s σ).hom := by
  rw [alignmentTyped_eq]
  exact familyCast_observation (alignmentTypedProof a s σ)
attribute [local irreducible] IdentityObservation
set_option linter.defProp false in
noncomputable def typedComparisonObservation := post_observation_exact
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ)).hom
  (alignmentTyped a s σ).hom (alignmentTypedObservation a s σ)
set_option linter.defProp false in
noncomputable def typedOldObservation := precompose_observation _ _ (typedComparisonObservation a s σ)
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeTypedAlignmentObservation

section NativeAlignmentBothEndpoints
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
def familyIsoTarget {Ξ : Context.{u}} {A B : Family Ξ} (_i : A ≅ B) : Family Ξ := B
noncomputable def comparisonMiddle := familyIsoTarget
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ))
theorem alignmentSource_eq : comparisonMiddle a s σ = alignmentSource a s σ := rfl
noncomputable def alignmentFullyTyped : comparisonMiddle a s σ ≅ nativeFields (σ ≫ a) (s.reindex σ) := fieldAlignment a s σ
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeAlignmentBothEndpoints

section NativeFullAlignmentObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem alignmentFullProof : comparisonMiddle a s σ = nativeFields (σ ≫ a) (s.reindex σ) :=
  (alignmentSource_eq a s σ).trans (alignmentTypedProof a s σ)
noncomputable def alignmentFullCastIso := familyCastIso (alignmentFullProof a s σ)
theorem alignmentFull_eq : alignmentFullyTyped a s σ = alignmentFullCastIso a s σ := rfl
theorem alignmentFullObservation : IdentityObservation (alignmentFullyTyped a s σ).hom := by
  rw [alignmentFull_eq]
  exact familyCast_observation (alignmentFullProof a s σ)
attribute [local irreducible] IdentityObservation
set_option linter.defProp false in
noncomputable def fullComparisonObservation := post_observation_exact
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ)).hom
  (alignmentFullyTyped a s σ).hom (alignmentFullObservation a s σ)
set_option linter.defProp false in
noncomputable def fullOldObservation := precompose_observation _ _ (fullComparisonObservation a s σ)
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeFullAlignmentObservation

section NativeExpandedMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
def composeFamily {Ξ : Context.{u}} {A B C : Family Ξ} (f : A ⟶ B) (g : B ⟶ C) : A ⟶ C := f ≫ g
noncomputable def expandedMap := composeFamily
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
  (composeFamily (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a)
    (selectedPath a s) (liftSub (liftedDecode a) σ)).hom (alignmentFullyTyped a s σ).hom)
noncomputable def expandedPreMap := composeFamily
  (Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s))
  (fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a)
    (selectedPath a s) (liftSub (liftedDecode a) σ)).hom
theorem oldMap_expanded : oldMap a s σ = expandedMap a s σ := rfl
theorem oldPreMap_expanded : oldPreMap a s σ = expandedPreMap a s σ := rfl
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeExpandedMaps

section NativeObservationTransport
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem observationCongr {Ξ : Context.{u}} {A B C A' B' C' : Family Ξ}
    (f : A ⟶ B) (g : A ⟶ C)
    (H : ∀ (x : Ξ.Elements) (p : A.obj x), HEq (f.app x p) (g.app x p))
    (f' : A' ⟶ B') (g' : A' ⟶ C')
    (eA : A = A') (eB : B = B') (eC : C = C')
    (hf : HEq f f') (hg : HEq g g') :
    ∀ (x : Ξ.Elements) (p : A'.obj x), HEq (f'.app x p) (g'.app x p) := by
  cases eA
  cases eB
  cases eC
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact H
theorem maps_eq_of_observations {Ξ : Context.{u}} {A B C : Family Ξ}
    (f g : A ⟶ B) (k : A ⟶ C)
    (H : ∀ (x : Ξ.Elements) (p : A.obj x), HEq (f.app x p) (k.app x p))
    (K : ∀ (x : Ξ.Elements) (p : A.obj x), HEq (g.app x p) (k.app x p)) : f = g := by
  ext x p
  exact eq_of_heq ((H x p).trans (K x p).symm)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeObservationTransport

section NativeOldMapEquality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def rawAlignedObservation := observationCongr
  (A' := reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  _ _ (raw_component a s σ) (rawOldMap a s σ) (preMap a s σ)
  rfl rfl rfl (HEq.rfl) (HEq.rfl)
set_option linter.defProp false in
noncomputable def oldAlignedObservation := observationCongr
  (A' := reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  _ _ (fullOldObservation a s σ) (oldMap a s σ) (preMap a s σ)
  rfl rfl rfl (heq_of_eq (oldMap_expanded a s σ).symm)
  (heq_of_eq ((oldPreMap_expanded a s σ).symm.trans (oldPreMap_eq a s σ)))
set_option linter.defProp false in
noncomputable def rawOldMap_eq := maps_eq_of_observations
  (A := reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  (rawOldMap a s σ) (oldMap a s σ) (preMap a s σ)
  (rawAlignedObservation a s σ) (oldAlignedObservation a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldMapEquality

section MapPathFamilyCongruence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mapPathCongr {Ξ : Context.{u+1}} {A B A' B' : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (f' g' : A' ⟶ B') (eA : A = A') (eB : B = B')
    (hf : HEq f f') (hg : HEq g g') :
    Term (homogeneousPath (maps A' B') (encodeMap f') (encodeMap g')) := by
  cases eA
  cases eB
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact H
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end MapPathFamilyCongruence

section MapPathChange
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def mapPathChange {Ξ : Context.{u+1}} {A B : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (A' B' : Family Ξ) (f' g' : A' ⟶ B') (eA : A = A') (eB : B = B')
    (hf : HEq f f') (hg : HEq g g') := mapPathCongr f g H f' g' eA eB hf hg
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end MapPathChange

section FieldsFromLoopChartNamed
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
noncomputable def fromLoopChartNamed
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
    (K : Term (homogeneousPath _ L k)) :=
  RecoveryIdentityFields.mapPathChange _ _
    (fromLoopCompleteNamed a s t p h σ FS hFS GS hGS q e k L eL K)
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsFromLoopChartNamed

section NativeChartNamedStages
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryChartNamed
open CategoryTheory EquivalenceFamilies SmallUniverse
open RecoveryIdentityFields RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] loopRetag mappedHigher oldPath newPath oldLoop newLoop
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def familyCore := @fromLoopChartNamed (pointContext a)
  (total (reindex (liftedDecode a) σ)) (ambient a) (fieldFamily a)
noncomputable def pointCore := familyCore a σ (base a s)
noncomputable def sourceCore := pointCore a s σ (sourceLeft a s) (sourceRight a s)
noncomputable def pathCore := sourceCore a s σ (oldPath a s) (oldLoop a s) (delta a σ)
noncomputable def fillingCore := pathCore a s σ (oldFilling a) (oldFilling_lawful a) (newFilling a σ) (newFilling_lawful a σ)
noncomputable def newPathCore := fillingCore a s σ (newPath a s σ) (path_eq a s σ) (newLoop a s σ)
noncomputable def endpointCore := newPathCore a s σ (retaggedExact2 a s σ) (retaggedExact2_eq a s σ)
noncomputable def nativeMaps := endpointCore a s σ (inputCoherenceExact2 a s σ)
end SquareKit.Cubical.Presheaf.RecoveryChartNamed

end NativeChartNamedStages

section NativeOldMapBoundary
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def genericOldMap :=
  oldLoopMap (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (delta a σ) (oldFilling a) (oldFilling_lawful a) ≫
  eqToHom (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((base a s).reindex (delta a σ)) ((sourceLeft a s).reindex (delta a σ)) ((sourceRight a s).reindex (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
theorem genericOldMap_raw : HEq (genericOldMap a s σ) (rawOldMap a s σ) := HEq.rfl
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeOldMapBoundary

section NativeNewMapBoundary
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def genericNewMap :=
  (homogeneousReindexIso (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) (sourceLeft a s) (sourceRight a s) (delta a σ)).hom ≫
  (fieldsFromLoop (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((base a s).reindex (delta a σ)) ((sourceLeft a s).reindex (delta a σ)) ((sourceRight a s).reindex (delta a σ))
    (newPath a s σ) (newLoop a s σ) (newFilling a σ) (newFilling_lawful a σ)).1
theorem genericNewMap_raw : HEq (genericNewMap a s σ) (rawNewMap a s σ) := HEq.rfl
set_option linter.defProp false in
noncomputable def genericNewMap_new := (genericNewMap_raw a s σ).trans (heq_of_eq (rawNewMap_eq a s σ))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeNewMapBoundary

section NativeChartStaged
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def pathCore := RecoveryChartNamed.nativeMaps a s σ
noncomputable def familyCore := pathCore a s σ
  (reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  (nativeFields (σ ≫ a) (s.reindex σ))
noncomputable def mapsCore := familyCore a s σ (rawOldMap a s σ) (rawNewMap a s σ)
noncomputable def domainCore := mapsCore a s σ rfl
noncomputable def codomainCore := domainCore a s σ rfl
noncomputable def oldCore := codomainCore a s σ (genericOldMap_raw a s σ)
noncomputable def rawChartMaps := oldCore a s σ (genericNewMap_raw a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end NativeChartStaged

section MapPathEndpoints
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
noncomputable def mapPathEndpoints {Ξ : Context.{u+1}} {A B : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (f' g' : A ⟶ B) (hf : f = f') (hg : g = g') :=
  relabelNative H (congrArg encodeMap hf) (congrArg encodeMap hg)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end MapPathEndpoints
