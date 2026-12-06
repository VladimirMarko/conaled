import Examples.RestrictedGroupNerveNaturality.Original.ActualWholeMaps
import Examples.RestrictedGroupNerveNaturality.Original.SeedAssembly

section SuppliedWholeIndex
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (t : Term (liftedDecode a))
noncomputable def dataIndex : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (carrierPointOf a ⟨f,E⟩)) t
variable (σ : Δ ⟶ Γ)
noncomputable def oldIndex : Δ ⟶ total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) :=
  pair (pair (𝟙 Δ) ((carrierPointOf a ⟨f,E⟩).reindex σ)) (t.reindex σ)
theorem old_index : oldIndex a f E t σ ≫ RecoveryPointedFields.oldFields a σ =
    σ ≫ dataIndex a f E t := rfl
theorem new_index : oldIndex a f E t σ ≫ RecoveryPointedFields.newFields a σ =
    dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ) := by
  ext x z
  apply Sigma.ext
  · exact congrArg (fun q : Term (carrierBase (σ ≫ a)) =>
      (⟨z, q.val (Δ.elementsMk x z)⟩ : (total (carrierBase (σ ≫ a))).obj x))
      (RecoveryCarrierBase.pointOf_reindex a σ f E)
  · rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholeIndex

section SuppliedWholeWitness
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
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
theorem source_at : (sourceStructure .carrier a s).reindex (dataIndex a f E t) = s := rfl
theorem target_at : (targetStructure .carrier a).reindex (dataIndex a f E t) = t := rfl
noncomputable def witnessIso : reindex (preservationWitnesses .carrier a s) (dataIndex a f E t) ≅
    homogeneousPath (liftedDecode a) (Term.map f s) t :=
  preservesReindexIso .carrier
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (dataIndex a f E t) ≪≫
  eqToIso (congrArg₂ (homogeneousPath (liftedDecode a))
    (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t)) (target_at a f E t))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholeWitness

section SuppliedWholePath
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
theorem source_object_at :
    Term.map (objectsReindexIso .carrier (dataIndex a f E t)).hom
      ((sourceObject .carrier a s).reindex (dataIndex a f E t)) = objectOf .carrier a s := by
  apply Term.ext
  intro x
  rfl
theorem target_object_at :
    Term.map (objectsReindexIso .carrier (dataIndex a f E t)).hom
      ((targetObject .carrier a).reindex (dataIndex a f E t)) = objectOf .carrier a t := by
  apply Term.ext
  intro x
  rfl
noncomputable def suppliedPath (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t)) :=
  Term.map (OriginalSquareRectification.endpointIso (source_object_at a f E s t) (target_object_at a f E t)).hom
    (homogeneousPathMap (objectsReindexIso .carrier (dataIndex a f E t)).hom
      (Term.map (homogeneousReindexIso (objects .carrier _)
        (sourceObject .carrier a s) (targetObject .carrier a) (dataIndex a f E t)).hom
        (Term.map (Functor.whiskerLeft (dataIndex a f E t).mapElements (preservationToWhole .carrier a s))
          (Term.map (witnessIso a f E s t).inv P))))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholePath

section ReindexedWholeValues
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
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
    (((OriginalSquareRectification.endpointIso ha hb).hom.app x q).val.val h r) = q.val.val h r := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end ReindexedWholeValues

section WholePathNormalize
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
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
  (hc : Term.map m (a.reindex σ) = c) (hd : Term.map m (b.reindex σ) = d)
noncomputable def normalize (p : Term (reindex (homogeneousPath C a b) σ)) :=
  Term.map (OriginalSquareRectification.endpointIso hc hd).hom
    (homogeneousPathMap m (Term.map (homogeneousReindexIso C a b σ).hom p))
theorem normalize_value (p : Term (reindex (homogeneousPath C a b) σ))
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    ((normalize C a b σ m c d hc hd p).val x).val.val h r =
      m.app y ((p.val x).val.val (σ.mapElements.map h) r) := by
  unfold normalize
  rw [map_eq]
  exact (endpoint_value hc hd _ h r).trans
    (congrArg (m.app y) (reindex_value C a b σ (p.val x) h r))
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholePathNormalize

section WholeNormalizeMap
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} (C : Family Γ) (a b : Term C) (σ : Δ ⟶ Γ) {D : Family Δ}
  (m : reindex C σ ⟶ D) (c d : Term D)
  (hc : Term.map m (a.reindex σ) = c) (hd : Term.map m (b.reindex σ) = d)
noncomputable def normalizeMap : reindex (homogeneousPath C a b) σ ⟶ homogeneousPath D c d :=
  (homogeneousReindexIso C a b σ).hom ≫
    HomotopyLevels.pathMap m (a.reindex σ) (b.reindex σ) ≫
      (OriginalSquareRectification.endpointIso hc hd).hom
theorem normalizeMap_apply (p : Term (reindex (homogeneousPath C a b) σ)) :
    Term.map (normalizeMap C a b σ m c d hc hd) p = normalize C a b σ m c d hc hd p := by
  unfold normalize
  rw [map_eq]
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeNormalizeMap

section EndpointPathBody
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b c d : Term A}
theorem endpoint_pathApp (ha : a = c) (hb : b = d) (p : Term (homogeneousPath A a b)) :
    pathApp (Term.map (OriginalSquareRectification.endpointIso ha hb).hom p) = pathApp p := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end EndpointPathBody

section SuppliedWholeComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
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
    ((Term.map (witnessIso a f E s t).inv P).reindex σ)
noncomputable def comparison
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ)))) :=
  RecoveryActualWholeMaps.atSub a σ s H (oldIndex a f E t σ) (preservationInput a σ f E s t P)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholeComparison

section SuppliedWholeChart
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
noncomputable def wholeChart := RecoveryWholeValues.normalizeMap
  (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
  (dataIndex a f E t) (objectsReindexIso .carrier (dataIndex a f E t)).hom
  (objectOf .carrier a s) (objectOf .carrier a t) (source_object_at a f E s t) (target_object_at a f E t)
theorem wholeChart_apply (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t)) :
    Term.map (wholeChart a f E s t)
      (Term.map (Functor.whiskerLeft (dataIndex a f E t).mapElements (preservationToWhole .carrier a s))
        (Term.map (witnessIso a f E s t).inv P)) = suppliedPath a f E s t P :=
  RecoveryWholeValues.normalizeMap_apply _ _ _ _ _ _ _ _ _ _
variable (σ : Δ ⟶ Γ)
noncomputable def comparisonChart :=
  (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom ≫
    wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholeChart

section SuppliedReorderedData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def structured := sigmaIntro (equivSections _ _ ⟨f,E⟩)
  (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
noncomputable def relationWitness := Term.map (relationAtIso .carrier a a s t).inv (structured a f E s t P)
noncomputable def relationIndex := pair (A := relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)) (relationWitness a f E s t P)
noncomputable def rawPoint : Term (carrierBase a) := sigmaIntro (SmallUniverse.term a)
  (Term.map (equivReindexIso
    (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
    (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
    (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv
    (equivSections _ _ ⟨f,E⟩))
noncomputable def rawDataIndex : Γ ⟶ total (targetData .carrier a) := pair (pair (𝟙 Γ) (rawPoint a f E)) t
theorem rawPoint_eq : rawPoint a f E = carrierPointOf a ⟨f,E⟩ :=
  congrArg (sigmaIntro (SmallUniverse.term a))
    (equivReindexIso_inv_encode
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)) f E)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedReorderedData

section SuppliedReorderedBase
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
variable (q : Term (reindex (relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t))))
noncomputable def relationPoint : Term (carrierBase a) :=
  let F := Exchange.witnesses (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields .carrier (Γ := Γ))
  let R := reindex (exchangedWitnesses .carrier a s)
    (Exchange.swap (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields .carrier (Γ := Γ)))
  let τ := pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)
  sigmaIntro (SmallUniverse.term a) (sigmaFst (Term.map (eqToIso (sigma_reindex F R τ)).hom q))
noncomputable def relationData : Γ ⟶ total (targetData .carrier a) := pair (pair (𝟙 Γ) (relationPoint a s t q)) t
theorem generic_index :
    pair (A := relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)) q ≫
      Reordered.dataIndex .carrier a s = relationData a s t q := by
  ext x z
  rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedReorderedBase

section SuppliedRelationPoint
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] relationAtIso equivReindexIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def pointFromStructured (w : Term (equivalences .carrier s t)) : Term (carrierBase a) :=
  sigmaIntro (SmallUniverse.term a)
    (Term.map (equivReindexIso
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv (sigmaFst w))
theorem relation_point (w : Term (equivalences .carrier s t)) :
    relationPoint a s t (Term.map (relationAtIso .carrier a a s t).inv w) = pointFromStructured a s t w := by
  apply Term.ext
  intro x
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (relationAtIso_inv_equivalence_canonical .carrier a a s t x (w.val x))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedRelationPoint

section SuppliedRelationData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def dataFromStructured (w : Term (equivalences .carrier s t)) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (pointFromStructured a s t w)) t
theorem relation_data (w : Term (equivalences .carrier s t)) :
    relationData a s t (Term.map (relationAtIso .carrier a a s t).inv w) = dataFromStructured a s t w := by
  ext x z
  apply Sigma.ext
  · exact congrArg (fun p : Term (carrierBase a) =>
      (⟨z, p.val (Γ.elementsMk x z)⟩ : (total (carrierBase a)).obj x)) (relation_point a s t w)
  · rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedRelationData

section SuppliedEncodedIndex
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] equivSections equivReindexIso suppliedEquivalenceFiberIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def indexFromEncoded (q : Term (equiv (liftedDecode a) (liftedDecode a))) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (sigmaIntro (SmallUniverse.term a)
    (Term.map (equivReindexIso
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv q))) t
theorem dataFromStructured_eq (w : Term (equivalences .carrier s t)) :
    dataFromStructured a s t w = indexFromEncoded a t (sigmaFst w) := rfl
variable (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem structured_first : sigmaFst (structured a f E s t P) = equivSections _ _ ⟨f,E⟩ := by
  unfold structured
  exact sigmaFst_intro _ _
theorem rawDataIndex_eq : rawDataIndex a f E t = indexFromEncoded a t (equivSections _ _ ⟨f,E⟩) := rfl
theorem data_from_structured : dataFromStructured a s t (structured a f E s t P) = rawDataIndex a f E t :=
  (dataFromStructured_eq a s t (structured a f E s t P)).trans
    ((congrArg (indexFromEncoded a t) (structured_first a s t f E P)).trans (rawDataIndex_eq a t f E).symm)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedEncodedIndex

section SuppliedIndexEncoding
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] equivSections equivReindexSections equivReindexIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (t : Term (liftedDecode a))
noncomputable def indexFromReindexed
    (q : Term (reindex (SmallUniverse.NativeUnivalence.basedEquivalences a)
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)))) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (sigmaIntro (SmallUniverse.term a) q)) t
theorem encoded_index (q : Term (equiv (liftedDecode a) (liftedDecode a))) :
    indexFromEncoded a t q = indexFromReindexed a t
      (Term.map (equivReindexIso
        (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
        (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
        (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv q) := rfl
variable (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
theorem raw_data_index : rawDataIndex a f E t = dataIndex a f E t :=
  (rawDataIndex_eq a t f E).trans
    ((encoded_index a t (equivSections _ _ ⟨f,E⟩)).trans
      (congrArg (indexFromReindexed a t)
        (equivReindexIso_inv_encode
          (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
          (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
          (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)) f E)))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedIndexEncoding

section SuppliedDataIndexFinal
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem data_index : relationIndex a f E s t P ≫ Reordered.dataIndex .carrier a s = dataIndex a f E t :=
  (generic_index a s t (relationWitness a f E s t P)).trans
    ((relation_data a s t (structured a f E s t P)).trans
      ((data_from_structured a s t f E P).trans (raw_data_index a t f E)))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedDataIndexFinal

section SuppliedReorderedWitness
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def reorderedWitness : Term (reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) :=
  Term.map (eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) (data_index a s t f E P))).hom
    ((Reordered.witness .carrier a s).reindex (relationIndex a f E s t P))
noncomputable def witnessObservation := Term.map (witnessIso a f E s t).hom (reorderedWitness a s t f E P)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedReorderedWitness
