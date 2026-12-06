import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMapCoherence
import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationRecords
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMaps

/- MapPathFamilyCongruence -/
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
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- MapPathChange -/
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
noncomputable def mapPathChange {Ξ : Context.{u+1}} {A B : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (A' B' : Family Ξ) (f' g' : A' ⟶ B') (eA : A = A') (eB : B = B')
    (hf : HEq f f') (hg : HEq g g') := mapPathCongr f g H f' g' eA eB hf hg
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- MapPathEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
noncomputable def mapPathEndpoints {Ξ : Context.{u+1}} {A B : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (f' g' : A ⟶ B) (hf : f = f') (hg : g = g') :=
  relabelNative H (congrArg encodeMap hf) (congrArg encodeMap hg)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- WholeRecordRetag -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeRecord
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
  (f₀ f₁ : A ⟶ C) (h₀ : e.1 ≫ g = f₀) (h₁ : d.1 ≫ g = f₁)
noncomputable def fromRecords
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) : Term (homogeneousPath C (Term.map f₀ x) (Term.map f₁ x)) := by
  let h := applyWhole e d g H x
  exact pathLam (pathApp h)
    ((pathApp_zero h).trans (congrArg (fun m => Term.map m x) h₀))
    ((pathApp_one h).trans (congrArg (fun m => Term.map m x) h₁))
end SquareKit.Cubical.Cartesian.RecoveryWholeRecord
end

/- ActualWholeComparison -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def fromRecords := RecoveryWholeRecord.fromRecords
  (oldPreservationRecord a s σ) (newPreservationRecord a s σ) (newReconstruction a σ s)
  (oldWholeMap a σ s) (newWholeMap a σ s) (old_whole_map a σ s) (new_whole_map a σ s)
noncomputable def fromSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  fromRecords a σ s (seedContract a s σ H)
end SquareKit.Cubical.Cartesian.RecoveryActualWhole
end

/- WholeMapsFromRecords -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeMaps
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
variable {Γ : Context.{u+1}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
  (f₀ f₁ : A ⟶ C) (h₀ : e.1 ≫ g = f₀) (h₁ : d.1 ≫ g = f₁)
noncomputable def fromRecords
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d))) :=
  RecoveryIdentityFields.mapPathEndpoints _ _
    (RecoveryMapPath.conjugate (𝟙 A) g
      (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) H))
    f₀ f₁ ((Category.id_comp _).trans h₀) ((Category.id_comp _).trans h₁)
end SquareKit.Cubical.Cartesian.RecoveryWholeMaps
end

/- ActualWholeMaps -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryActualWholeMaps
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def fromRecords := RecoveryWholeMaps.fromRecords
  (oldPreservationRecord a s σ) (newPreservationRecord a s σ) (newReconstruction a σ s)
  (oldWholeMap a σ s) (newWholeMap a σ s) (old_whole_map a σ s) (new_whole_map a σ s)
noncomputable def fromSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  fromRecords a σ s (seedContract a s σ H)
end SquareKit.Cubical.Cartesian.RecoveryActualWholeMaps
end

/- SuppliedWholeIndex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (t : Term (liftedDecode a))
noncomputable def dataIndex : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (carrierPointOf a ⟨f,E⟩)) t
variable (σ : Δ ⟶ Γ)
noncomputable def oldIndex : Δ ⟶ total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) :=
  pair (pair (𝟙 Δ) (Term.reindex (carrierPointOf a ⟨f,E⟩) σ)) (Term.reindex t σ)
theorem old_index : oldIndex a f E t σ ≫ RecoveryPointedFields.oldFields a σ =
    σ ≫ dataIndex a f E t := rfl
theorem new_index : oldIndex a f E t σ ≫ RecoveryPointedFields.newFields a σ =
    dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ) := by
  ext x z
  apply Sigma.ext
  · exact congrArg (fun q : Term (carrierBase (σ ≫ a)) =>
      (⟨z, q.val (Δ.elementsMk x z)⟩ : (total (carrierBase (σ ≫ a))).obj x))
      (RecoveryCarrierBase.pointOf_reindex a σ f E)
  · rfl
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedWholeWitness -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
theorem map_at :
    Functor.whiskerLeft (dataIndex a f E t).mapElements
      (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1) = f :=
  congrArg Sigma.fst (carrierEquivalence_at a ⟨f,E⟩)
theorem source_at : Term.reindex (sourceStructure .carrier a s) (dataIndex a f E t) = s := rfl
theorem target_at : Term.reindex (targetStructure .carrier a) (dataIndex a f E t) = t := rfl
noncomputable def witnessIso : reindex (preservationWitnesses .carrier a s) (dataIndex a f E t) ≅
    homogeneousPath (liftedDecode a) (Term.map f s) t :=
  preservesReindexIso .carrier
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (dataIndex a f E t) ≪≫
  eqToIso (congrArg₂ (homogeneousPath (liftedDecode a))
    (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t)) (target_at a f E t))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedWholePath -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
theorem source_object_at :
    Term.map (objectsReindexIso .carrier (dataIndex a f E t)).hom
      ((Term.reindex (sourceObject .carrier a s)) (dataIndex a f E t)) = objectOf .carrier a s := by
  apply Term.ext
  intro x
  rfl
theorem target_object_at :
    Term.map (objectsReindexIso .carrier (dataIndex a f E t)).hom
      ((Term.reindex (targetObject .carrier a)) (dataIndex a f E t)) = objectOf .carrier a t := by
  apply Term.ext
  intro x
  rfl
noncomputable def suppliedPath (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t)) :=
  Term.map (PathMapCoherence.endpointIso (source_object_at a f E s t) (target_object_at a f E t)).hom
    (homogeneousPathMap (objectsReindexIso .carrier (dataIndex a f E t)).hom
      (Term.map (homogeneousReindexIso (objects .carrier _)
        (sourceObject .carrier a s) (targetObject .carrier a) (dataIndex a f E t)).hom
        (Term.map (Functor.whiskerLeft (dataIndex a f E t).mapElements (preservationToWhole .carrier a s))
          (Term.map (witnessIso a f E s t).inv P))))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedReindexPath -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b)) (σ : Δ ⟶ Γ)
noncomputable def reindexPath
    (p : Term (homogeneousPath (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier b t))) :=
  Term.map (PathMapCoherence.endpointIso
    (objectOf_reindex .carrier a s σ) (objectOf_reindex .carrier b t σ)).hom
    (homogeneousPathMap (objectsReindexIso .carrier σ).hom (homogeneousReindex p σ))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- ReindexedWholeValues -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} (A : Family Γ) (a b : Term A) (σ : Δ ⟶ Γ)
theorem reindex_value {x y : Δ.Elements}
    (q : (reindex (homogeneousPath A a b) σ).obj x) (h : x ⟶ y) (r : (interval Δ).obj y) :
    (((homogeneousReindexIso A a b σ).hom.app x q).val.val h r) =
      q.val.val (σ.mapElements.map h) r := rfl
theorem endpoint_value {C : Family Γ} {a b c d : Term C}
    (ha : a = c) (hb : b = d) {x y : Γ.Elements}
    (q : (homogeneousPath C a b).obj x) (h : x ⟶ y) (r : (interval Γ).obj y) :
    (((PathMapCoherence.endpointIso ha hb).hom.app x q).val.val h r) = q.val.val h r := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- WholePathNormalize -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}}
theorem map_eq {A B : Family Γ} (f : A ⟶ B) {a b : Term A}
    (p : Term (homogeneousPath A a b)) :
    homogeneousPathMap f p = Term.map (HomotopyLevels.pathMap f a b) p := by
  apply pathApp_injective
  unfold homogeneousPathMap
  rw [pathApp_lam]
  rfl
variable (C : Family Γ) (a b : Term C) (σ : Δ ⟶ Γ) {D : Family Δ}
  (m : reindex C σ ⟶ D) (c d : Term D)
  (hc : Term.map m (Term.reindex a σ) = c) (hd : Term.map m (Term.reindex b σ) = d)
noncomputable def normalize (p : Term (reindex (homogeneousPath C a b) σ)) :=
  Term.map (PathMapCoherence.endpointIso hc hd).hom
    (homogeneousPathMap m (Term.map (homogeneousReindexIso C a b σ).hom p))
theorem normalize_value (p : Term (reindex (homogeneousPath C a b) σ))
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    ((normalize C a b σ m c d hc hd p).val x).val.val h r =
      m.app y ((p.val x).val.val (σ.mapElements.map h) r) := by
  unfold normalize
  rw [map_eq]
  exact (endpoint_value hc hd _ h r).trans
    (congrArg (m.app y) (reindex_value C a b σ (p.val x) h r))
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- WholeNormalizeMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} (C : Family Γ) (a b : Term C) (σ : Δ ⟶ Γ) {D : Family Δ}
  (m : reindex C σ ⟶ D) (c d : Term D)
  (hc : Term.map m (Term.reindex a σ) = c) (hd : Term.map m (Term.reindex b σ) = d)
noncomputable def normalizeMap : reindex (homogeneousPath C a b) σ ⟶ homogeneousPath D c d :=
  (homogeneousReindexIso C a b σ).hom ≫
    HomotopyLevels.pathMap m (Term.reindex a σ) (Term.reindex b σ) ≫
      (PathMapCoherence.endpointIso hc hd).hom
theorem normalizeMap_apply (p : Term (reindex (homogeneousPath C a b) σ)) :
    Term.map (normalizeMap C a b σ m c d hc hd) p = normalize C a b σ m c d hc hd p := by
  unfold normalize
  rw [map_eq]
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- WholeMapEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeMaps
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Θ : Context.{u+1}} {A B : Family Γ}
  (f g : A ⟶ B)
noncomputable def applyAtSub
    (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (τ : Θ ⟶ Γ) (x : Term (reindex A τ)) :
    Term (homogeneousPath (reindex B τ)
      (Term.map (Functor.whiskerLeft τ.mapElements f) x)
      (Term.map (Functor.whiskerLeft τ.mapElements g) x)) :=
  homogeneousReindex (RecoveryRightInput.appPath H) (pair τ x)
end SquareKit.Cubical.Cartesian.RecoveryWholeMaps
end

/- ActualWholeAtSub -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryActualWholeMaps
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation RecoveryActualWhole
universe u
variable {Γ Δ Ω : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def atSub
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
    (τ : Ω ⟶ total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)))
    (x : Term (reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) τ)) :=
  RecoveryWholeMaps.applyAtSub (oldWholeMap a σ s) (newWholeMap a σ s) (fromSeed a σ s H) τ x
end SquareKit.Cubical.Cartesian.RecoveryActualWholeMaps
end

/- SuppliedWholeComparison -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def preservationInput :=
  Term.map (Functor.whiskerLeft (oldIndex a f E t σ).mapElements (preservationIso a σ s).hom)
    ((Term.reindex (Term.map (witnessIso a f E s t).inv P)) σ)
noncomputable def comparison
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ)))) :=
  RecoveryActualWholeMaps.atSub a σ s H (oldIndex a f E t σ) (preservationInput a σ f E s t P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
