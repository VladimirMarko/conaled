import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldEndpoints

/- NativeMapEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def rawOldMap : reindex (identityFieldPath .carrier a s) (delta a σ) ⟶ nativeFields (σ ≫ a) (Term.reindex s σ) :=
  oldLoopMap (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (delta a σ) (oldFilling a) (oldFilling_lawful a) ≫
  eqToHom (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((Term.reindex (base a s)) (delta a σ)) ((Term.reindex (sourceLeft a s)) (delta a σ)) ((Term.reindex (sourceRight a s)) (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
noncomputable def rawNewMap : reindex (identityFieldPath .carrier a s) (delta a σ) ⟶ nativeFields (σ ≫ a) (Term.reindex s σ) :=
  (homogeneousReindexIso (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) (sourceLeft a s) (sourceRight a s) (delta a σ)).hom ≫
  (fieldsFromLoop (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((Term.reindex (base a s)) (delta a σ)) ((Term.reindex (sourceLeft a s)) (delta a σ)) ((Term.reindex (sourceRight a s)) (delta a σ))
    (newPath a s σ) (newLoop a s σ) (newFilling a σ) (newFilling_lawful a σ)).1
noncomputable def oldMap := Functor.whiskerLeft (delta a σ).mapElements (proposedMap a s) ≫ (nativeComparison a s σ).hom
noncomputable def newMap := (RecoverySourceSeed.fieldPathComparison a s σ).hom ≫ proposedMap (σ ≫ a) (Term.reindex s σ)
theorem rawNewMap_eq : rawNewMap a s σ = newMap a s σ := rfl
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOutputCastData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
    ((Term.reindex (base a s)) (delta a σ)) ((Term.reindex (sourceLeft a s)) (delta a σ)) ((Term.reindex (sourceRight a s)) (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOldMapComponents -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
theorem preMap_raw : preMap a s σ = oldLoopMap (A := ambient a) (S := fieldFamily a)
    (base a s) (sourceLeft a s) (sourceRight a s) (oldPath a s) (oldLoop a s)
    (delta a σ) (oldFilling a) (oldFilling_lawful a) := rfl
set_option linter.defProp false in
noncomputable def raw_component := comp_cast_component
  (oldLoopMap (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (delta a σ) (oldFilling a) (oldFilling_lawful a))
  (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    (Term.reindex (base a s) (delta a σ)) (Term.reindex (sourceLeft a s) (delta a σ))
    (Term.reindex (sourceRight a s) (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOldPreMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeAlignmentObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
  (identitySource .carrier (σ ≫ a) (Term.reindex s σ)) (identityTarget .carrier (σ ≫ a))
  (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ)) (selectedPath (σ ≫ a) (Term.reindex s σ))
  (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)
  (heq_of_eq (RecoveryIdentityLoop.selectedPath_reindex a s σ)))
set_option linter.defProp false in
noncomputable def alignmentObservation := cast_component (alignmentProof a s σ)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeAlignmentFamilyCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeAlignmentTarget -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
theorem alignmentTarget_eq : alignmentTarget a s σ = nativeFields (σ ≫ a) (Term.reindex s σ) := rfl
noncomputable def alignmentTyped : alignmentSource a s σ ≅ nativeFields (σ ≫ a) (Term.reindex s σ) := fieldAlignment a s σ
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeComparisonExactObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOldObservationFamily -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOldPostObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem post_observation_exact {Ξ : Context.{u}} {A B C : Family Ξ}
    (f : A ⟶ B) (g : B ⟶ C) (h : IdentityObservation g)
    (x : Ξ.Elements) (p : A.obj x) : HEq ((f ≫ g).app x p) (f.app x p) := h x (f.app x p)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeTypedAlignmentObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem alignmentTypedProof : alignmentSource a s σ = nativeFields (σ ≫ a) (Term.reindex s σ) :=
  (alignmentProof a s σ).trans (alignmentTarget_eq a s σ)
noncomputable def alignmentTypedCastIso := familyCastIso (alignmentTypedProof a s σ)
theorem alignmentTyped_eq : alignmentTyped a s σ = alignmentTypedCastIso a s σ := rfl
theorem alignmentTypedObservation : IdentityObservation (alignmentTyped a s σ).hom := by
  rw [alignmentTyped_eq]
  exact familyCast_observation (alignmentTypedProof a s σ)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeAlignmentBothEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
noncomputable def alignmentFullyTyped : comparisonMiddle a s σ ≅ nativeFields (σ ≫ a) (Term.reindex s σ) := fieldAlignment a s σ
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeFullAlignmentObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem alignmentFullProof : comparisonMiddle a s σ = nativeFields (σ ≫ a) (Term.reindex s σ) :=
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeExpandedMaps -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeObservationTransport -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeOldMapEquality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end
